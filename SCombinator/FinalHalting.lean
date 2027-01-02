import SCombinator.LowerSim

namespace SCombinator.LambdaI
open SCombinator STerm

def EmitHaltCond (v : TagSBCI) (pv : STerm) : Prop :=
  (IsEmittedTagH v -> EmitsHaltAllContexts (val pv)) ∧
  (forall r d r', v = .app .EMIT0 r -> tagIter d r = some r' -> IsEmittedTagH r' -> EmitsHaltAllContexts (val pv)) ∧
  (forall r d r', v = .app .EMIT1 r -> tagIter d r = some r' -> IsEmittedTagH r' -> EmitsHaltAllContexts (val pv))

theorem EmitHaltCond.of_nonEmit {v : TagSBCI} {pv : STerm}
    (hnem : forall r, v ≠ .app .EMIT0 r ∧ v ≠ .app .EMIT1 r)
    (hhalt : IsEmittedTagH v -> EmitsHaltAllContexts (val pv)) : EmitHaltCond v pv :=
  ⟨hhalt, fun r _ _ he => False.elim ((hnem r).1 he), fun r _ _ he => False.elim ((hnem r).2 he)⟩

mutual
def RVal : Nat -> TagSBCI -> STerm -> Prop
  | 0, v, pv => And (IsHeadVal v) (EmitHaltCond v pv)
  | n + 1, v, pv =>
      And (And (IsHeadVal v) (EmitHaltCond v pv))
          (forall (j : Nat), j <= n -> forall (a : TagSBCI) (ta : STerm),
            RComp j a ta ->
            forall (k d : STerm) (extra : List STerm),
              (forall (w : TagSBCI) (pw : STerm),
                (exists m, FirstHeadValAt m (.app v a) w) ->
                RVal j w pw ->
                EmitsHalt (applySpine (val pw @@ k @@ d) extra)) ->
              let k1 := S @@ (S @@ kApply ta) @@ SINK @@ k
              EmitsHalt (applySpine (val pv @@ k1) ((k @@ k1) :: (S @@ S @@ S @@ k) :: d :: extra)))

def RComp (n : Nat) (e : TagSBCI) (t : STerm) : Prop :=
  forall (k d : STerm) (extra : List STerm),
    (forall (w : TagSBCI) (pw : STerm),
      (exists m, FirstHeadValAt m e w) ->
      RVal n w pw ->
      EmitsHalt (applySpine (val pw @@ k @@ d) extra)) ->
    EmitsHalt (applySpine (t @@ k @@ d) extra)
end

theorem RVal.isHeadVal : forall {n : Nat} {v : TagSBCI} {pv : STerm}, RVal n v pv -> IsHeadVal v
  | 0, _, _, h => by simp only [RVal] at h ⊢; exact h.1
  | _ + 1, _, _, h => by simp only [RVal] at h ⊢; exact h.1.1

theorem RVal.emitHaltCond : forall {n : Nat} {v : TagSBCI} {pv : STerm}, RVal n v pv -> EmitHaltCond v pv
  | 0, _, _, h => by simp only [RVal] at h; exact h.2
  | _ + 1, _, _, h => by simp only [RVal] at h ⊢; exact h.1.2

theorem RVal.emittedTagH {n : Nat} {v : TagSBCI} {pv : STerm} (h : RVal n v pv) :
    IsEmittedTagH v -> EmitsHaltAllContexts (val pv) :=
  (RVal.emitHaltCond h).1

theorem RComp.of_val {n : Nat} {v : TagSBCI} {pv : STerm} (hv : RVal n v pv) :
    RComp n v (val pv) := by
  simp only [RComp]
  exact fun _ _ _ hk => hk v pv ⟨0, ⟨rfl, fun _ _ hi => by omega⟩⟩ hv

theorem RComp.app {n : Nat} {f a : TagSBCI} {tf ta : STerm}
    (hf : RComp (n + 1) f tf) (ha : RComp n a ta) :
    RComp n (.app f a) (tf @~ ta) := by
  simp only [RComp] at hf ⊢
  intro k d extra hk
  let k1 := S @@ (S @@ kApply ta) @@ SINK @@ k
  refine emitsHalt_of_stepStar (appV_app_applySpine_three_steps tf ta k (d :: extra)) ?_
  refine hf k1 (k @@ k1) ((S @@ S @@ S @@ k) :: d :: extra) ?_
  intro vf pf ⟨m1, hm1⟩ hvf
  simp only [RVal] at hvf
  refine hvf.2 n (Nat.le_refl n) a ta ha k d extra ?_
  intro w pw ⟨m2, hm2⟩ hw
  exact hk w pw ⟨m1 + m2, firstHeadValAt_app_trans hm1 hm2⟩ hw

theorem rcomp_of_tagStep {j : Nat} {e e' : TagSBCI} {t : STerm}
    (hnv : ¬IsHeadVal e) (hs : tagStep e = some e') (he' : RComp j e' t) : RComp j e t := by
  simp only [RComp] at he' ⊢
  intro k d extra hk
  refine he' k d extra fun w pw ⟨m, hm⟩ hw => ?_
  refine hk w pw ⟨m + 1, ?_⟩ hw
  refine ⟨by simp only [tagIter, hs, Option.some_bind]; exact hm.1, fun i u hi hu => ?_⟩
  cases i with
  | zero => simp only [tagIter, Option.some.injEq] at hu; subst hu; exact hnv
  | succ i => simp only [tagIter, hs, Option.some_bind] at hu; exact hm.2 i u (by omega) hu

theorem RVal.of_all {v : TagSBCI} {pv : STerm}
    (hnf : IsHeadVal v) (hhalt : EmitHaltCond v pv)
    (happ : forall (n : Nat) (j : Nat), j <= n -> forall (a : TagSBCI) (ta : STerm),
      RComp j a ta ->
      forall (k d : STerm) (extra : List STerm),
        (forall (w : TagSBCI) (pw : STerm),
          (exists m, FirstHeadValAt m (.app v a) w) ->
          RVal j w pw ->
          EmitsHalt (applySpine (val pw @@ k @@ d) extra)) ->
        let k1 := S @@ (S @@ kApply ta) @@ SINK @@ k
        EmitsHalt (applySpine (val pv @@ k1) ((k @@ k1) :: (S @@ S @@ S @@ k) :: d :: extra))) :
    forall n, RVal n v pv
  | 0 => by simp only [RVal]; exact ⟨hnf, hhalt⟩
  | n + 1 => by simp only [RVal]; exact ⟨⟨hnf, hhalt⟩, happ n⟩

def s5KApply (t : SymTerm5) : SymTerm5 :=
  .app (.app .S (.app (.app .S (.app .S .SINK)) (.app (.app .S (.app .S t)) .SINK))) .SINK

def s5K1 (t : SymTerm5) : SymTerm5 :=
  .app (.app (.app .S (.app .S (s5KApply t))) .SINK) .varK

def s5AppBody (f a : SymTerm5) : SymTerm5 :=
  .app (.app (.app (.app (sym5Val f) (s5K1 a)) (.app .varK (s5K1 a))) (.app (.app (.app .S .S) .S) .varK)) .varD

abbrev emit0_32_head_is_varX_spine2 := emit0_head_is_varX_spine2
abbrev emit1_32_head_is_varX_spine2 := emit1_head_is_varX_spine2

theorem stepStar_first_step {a b : STerm} (hstar : StepStar a b)
    {a' : STerm} (ha' : LOStep a = some a') : b = a ∨ StepStar a' b := by
  induction hstar with
  | refl => exact Or.inl rfl
  | tail _ hlast ih =>
    rcases ih with rfl | hst
    · rw [ha'] at hlast; injection hlast with h; subst h; exact Or.inr (StepStar.refl _)
    · exact Or.inr (StepStar.tail hst hlast)

theorem emitsHalt_of_loStep_of_not_halt {s1 s2 : STerm} (hs : LOStep s1 = some s2)
    (hn : rawTagObs s1 ≠ .HALT) (hh : EmitsHalt s1) : EmitsHalt s2 := by
  rcases hh with ⟨nf, hstar, hobs⟩
  rcases stepStar_first_step hstar hs with rfl | hst
  · exact False.elim (hn hobs)
  · exact ⟨nf, hst, hobs⟩

def leftmostTagAtom : TagSBCI -> TagSBCI
  | .app f _ => leftmostTagAtom f
  | x => x

theorem leftmostTagAtom_applyList : forall (more : List TagSBCI) (x : TagSBCI),
    leftmostTagAtom (applyList x more) = leftmostTagAtom x
  | .nil, _ => rfl
  | m :: ms, x => by simp only [applyList]; rw [leftmostTagAtom_applyList ms (.app x m)]; rfl

theorem hasTagHLeft_leftmostTagAtom : forall (u : TagSBCI),
    hasTagHLeft u = true -> leftmostTagAtom u = .TAGH
  | .TAGH, _ => rfl
  | .app f _, hf => hasTagHLeft_leftmostTagAtom f hf

  | .S, hf | .I, hf | .B, hf | .C, hf | .TAG0, hf | .TAG1, hf | .EMIT0, hf | .EMIT1, hf | .var _, hf => by simp [hasTagHLeft] at hf

theorem leftmostTagAtom_isEmittedTagH {u : TagSBCI} (h : IsEmittedTagH u) :
    leftmostTagAtom u = .TAGH ∨ leftmostTagAtom u = .EMIT0 ∨ leftmostTagAtom u = .EMIT1 := by
  cases h with
  | tagHApp hf => exact Or.inl (hasTagHLeft_leftmostTagAtom _ hf)
  | emit0 more _ => rw [leftmostTagAtom_applyList]; exact Or.inr (Or.inl rfl)
  | emit1 more _ => rw [leftmostTagAtom_applyList]; exact Or.inr (Or.inr rfl)

theorem not_isEmittedTagH_of_tag0_app (a : TagSBCI) (h : IsEmittedTagH (.app .TAG0 a)) : False := by
  have hl := leftmostTagAtom_isEmittedTagH h
  simp [leftmostTagAtom] at hl

theorem tagStep_app2_nonredex {c x y : TagSBCI} (hc : IsHeadVal (.app (.app c x) y) ∧ ∀ a b, c ≠ .app a b) :
    tagStep (.app (.app c x) y) = match tagStep x with | some x' => some (.app (.app c x') y) | none => Option.map (.app (.app c x)) (tagStep y) := by
  cases c <;> simp [tagStep, IsHeadVal, isHeadValBool] at hc ⊢ <;> cases tagStep x <;> rfl

theorem tagIter_app2_atom_shape : forall (m : Nat) (c a b w : TagSBCI),
    (forall x y, tagStep (.app (.app c x) y) = match tagStep x with | some x' => some (.app (.app c x') y) | none => Option.map (.app (.app c x)) (tagStep y)) ->
    tagIter m (.app (.app c a) b) = some w ->
    exists a' b', w = .app (.app c a') b'
  | 0, c, a, b, w, _, hm => by simp only [tagIter, Option.some.injEq] at hm; exact ⟨a, b, hm.symm⟩
  | m + 1, c, a, b, w, hs, hm => by
    simp only [tagIter, hs] at hm
    cases hx : tagStep a with
    | some a' => rw [hx] at hm; simp only [Option.some_bind] at hm; exact tagIter_app2_atom_shape m c a' b w hs hm
    | none =>
      rw [hx] at hm
      cases hy : tagStep b with
      | some b' => rw [hy] at hm; simp only [Option.map, Option.some_bind] at hm; exact tagIter_app2_atom_shape m c a b' w hs hm
      | none => rw [hy] at hm; simp at hm

theorem hasTagHLeft_tagStep_pres {u u' : TagSBCI} (hf : hasTagHLeft u = true) (hs : tagStep u = some u') : hasTagHLeft u' = true :=
  tagStep_preserves_hasTagHLeft hf hs

theorem list_snoc_exists : forall (x : TagSBCI) (xs : List TagSBCI), exists init last, x :: xs = init ++ [last]
  | x, .nil => ⟨.nil, x, rfl⟩
  | x, y :: ys => by
    rcases list_snoc_exists y ys with ⟨init, last, h⟩
    exact ⟨x :: init, last, by simp [h]⟩

theorem isEmittedTagH_tagStep_pres {u : TagSBCI} (hu : IsEmittedTagH u) {u' : TagSBCI} (hs : tagStep u = some u') : IsEmittedTagH u' :=
  tagStep_preserves_isEmittedTagH hu hs

theorem isEmittedTagH_tagIter_pres : forall (k : Nat) {u u' : TagSBCI}, IsEmittedTagH u -> tagIter k u = some u' -> IsEmittedTagH u'
  | 0, _, _, hu, h => by simp only [tagIter, Option.some.injEq] at h; subst h; exact hu
  | k + 1, u, u', hu, h => by
    simp only [tagIter] at h
    cases hs : tagStep u with
    | none => rw [hs] at h; simp at h
    | some u1 => rw [hs] at h; simp only [Option.some_bind] at h; exact isEmittedTagH_tagIter_pres k (isEmittedTagH_tagStep_pres hu hs) h

theorem tagIter_split : forall (m k : Nat) (r w u : TagSBCI),
    tagIter m r = some w -> tagIter (m + k) r = some u -> tagIter k w = some u
  | 0, k, r, w, u, hm, hmk => by simp only [tagIter, Option.some.injEq] at hm; subst hm; simp only [Nat.zero_add] at hmk; exact hmk
  | m + 1, k, r, w, u, hm, hmk => by
    have hadd : m + 1 + k = (m + k) + 1 := by omega
    rw [hadd] at hmk; simp only [tagIter] at hm hmk
    cases hr : tagStep r with
    | none => rw [hr] at hm; simp at hm
    | some r' => rw [hr] at hm hmk; simp only [Option.some_bind] at hm hmk; exact tagIter_split m k r' w u hm hmk

theorem tagIter_emit_inv : forall (k : Nat) (c a u : TagSBCI),
    (c = .EMIT0 ∨ c = .EMIT1) -> tagIter k (.app c a) = some u -> exists a', tagIter k a = some a' ∧ u = .app c a'
  | 0, _, a, u, _, h => by simp only [tagIter, Option.some.injEq] at h; exact ⟨a, rfl, h.symm⟩
  | k + 1, c, a, u, hc, h => by
    simp only [tagIter] at h
    have hstep1 : tagStep (.app c a) = Option.map (.app c) (tagStep a) := by rcases hc with rfl | rfl <;> rfl
    rw [hstep1] at h
    cases ha : tagStep a with
    | none => rw [ha] at h; simp at h
    | some a' =>
      rw [ha] at h; simp only [Option.map, Option.some_bind] at h
      rcases tagIter_emit_inv k c a' u hc h with ⟨a1, ha1, rfl⟩
      exact ⟨a1, by simp [tagIter, ha, ha1], rfl⟩

theorem leftmostTagAtom_tagStep_of_headVal {w w' : TagSBCI} (hw : IsHeadVal w)
    (hs : tagStep w = some w') : IsHeadVal w' /\ leftmostTagAtom w' = leftmostTagAtom w := by
  cases w with

  | S | I | B | C | TAG0 | TAG1 | TAGH | EMIT0 | EMIT1 | var _ => simp [tagStep] at hs
  | app f a =>
    cases f with
    | app f1 f2 =>
      cases f1 <;> simp [IsHeadVal, isHeadValBool] at hw <;> simp [tagStep] at hs
      all_goals {
        cases hf2 : tagStep f2 with
        | some f2' => rw [hf2] at hs; simp at hs; subst hs; exact And.intro rfl rfl

        | none => rw [hf2] at hs; cases ha : tagStep a with | none => rw [ha] at hs; simp at hs | some a' => rw [ha] at hs; simp at hs; subst hs; exact And.intro rfl rfl
      }
    | I => simp [IsHeadVal, isHeadValBool] at hw
    | _ =>
      simp [IsHeadVal, isHeadValBool] at hw; simp [tagStep] at hs
      cases ha : tagStep a with | none => rw [ha] at hs; simp at hs | some a' => rw [ha] at hs; simp at hs; subst hs; exact And.intro rfl rfl

theorem leftmostTagAtom_tagIter_of_headVal : forall (k : Nat) {w u : TagSBCI},
    IsHeadVal w -> tagIter k w = some u -> leftmostTagAtom u = leftmostTagAtom w
  | 0, _, _, _, h => by simp only [tagIter, Option.some.injEq] at h; subst h; rfl
  | k + 1, w, u, hw, h => by
    simp only [tagIter] at h
    cases hs : tagStep w with
    | none => rw [hs] at h; simp at h
    | some w' =>
      rw [hs] at h; simp only [Option.some_bind] at h
      have hstep := leftmostTagAtom_tagStep_of_headVal hw hs
      rw [leftmostTagAtom_tagIter_of_headVal k hstep.1 h, hstep.2]

theorem applyList_app_ne_atom : forall (xs : List TagSBCI) (x y c : TagSBCI),
    applyList (.app x y) xs ≠ c
  | .nil, _, _, _, e => by simp [applyList] at e; cases e
  | w :: ws, x, y, c, e => applyList_app_ne_atom ws (.app x y) w c e

theorem emit_isEmittedTagH_inv : forall (more : List TagSBCI) (c rest a' : TagSBCI),
    IsEmittedTagH rest -> applyList (.app c rest) more = .app c a' -> IsEmittedTagH a'
  | .nil, _, rest, a', hr, heq => by simp only [applyList] at heq; exact (TagSBCI.app.inj heq).2 ▸ hr
  | m :: ms, c, rest, a', _, heq => by
    exfalso
    rcases list_snoc_exists m ms with ⟨init, last, hsp⟩
    rw [hsp, applyList_append] at heq; simp only [applyList] at heq
    exact applyList_app_ne_atom init c rest c (TagSBCI.app.inj heq).1

theorem emitsHaltAllContexts_of_firstHeadValAt_to_emitted {j : Nat} {r w : TagSBCI} {pw : STerm}
    (hw : RVal j w pw) {m d : Nat} {r' : TagSBCI} (hm : FirstHeadValAt m r w)
    (hiter : tagIter d r = some r') (hr' : IsEmittedTagH r') : EmitsHaltAllContexts (val pw) := by
  by_cases hmd : d <= m
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmd
    exact hw.emittedTagH (isEmittedTagH_tagIter_pres k hr' (tagIter_split d k r r' w hiter hm.1))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.not_le.mp hmd)
    have hkw := tagIter_split m (k + 1) r w r' hm.1 hiter
    by_cases he0 : exists a0, w = .app .EMIT0 a0
    · rcases he0 with ⟨a0, rfl⟩
      rcases tagIter_emit_inv (k + 1) .EMIT0 a0 r' (Or.inl rfl) hkw with ⟨a', ha', heqr'⟩
      generalize hgen : TagSBCI.app .EMIT0 a' = r'' at hr'
      rw [← heqr'] at hgen
      cases hr' with
      | @tagHApp f a hf => injection heqr' with hf0 _; subst hf0; simp [hasTagHLeft] at hf
      | emit0 more hr => exact (hw.emitHaltCond).2.1 a0 (k + 1) a' rfl ha' (emit_isEmittedTagH_inv more .EMIT0 _ a' hr heqr')
      | emit1 more _ => have hl := congrArg leftmostTagAtom heqr'; rw [leftmostTagAtom_applyList] at hl; simp [leftmostTagAtom] at hl
    · by_cases he1 : exists a0, w = .app .EMIT1 a0
      · rcases he1 with ⟨a0, rfl⟩
        rcases tagIter_emit_inv (k + 1) .EMIT1 a0 r' (Or.inr rfl) hkw with ⟨a', ha', heqr'⟩
        generalize hgen : TagSBCI.app .EMIT1 a' = r'' at hr'
        rw [← heqr'] at hgen
        cases hr' with
        | @tagHApp f a hf => injection heqr' with hf0 _; subst hf0; simp [hasTagHLeft] at hf
        | emit0 more _ => have hl := congrArg leftmostTagAtom heqr'; rw [leftmostTagAtom_applyList] at hl; simp [leftmostTagAtom] at hl
        | emit1 more hr => exact (hw.emitHaltCond).2.2 a0 (k + 1) a' rfl ha' (emit_isEmittedTagH_inv more .EMIT1 _ a' hr heqr')
      · have hl := leftmostTagAtom_isEmittedTagH hr'
        rw [leftmostTagAtom_tagIter_of_headVal hw.isHeadVal hkw] at hl
        have hwhv := hw.isHeadVal
        cases w with
        | TAGH => simp [tagIter, tagStep] at hkw
        | EMIT0 => simp [tagIter, tagStep] at hkw
        | EMIT1 => simp [tagIter, tagStep] at hkw
        | app f a =>
          cases f with
          | TAGH => exact hw.emittedTagH (IsEmittedTagH.tagHApp rfl)
          | EMIT0 => exact False.elim (he0 ⟨a, rfl⟩)
          | EMIT1 => exact False.elim (he1 ⟨a, rfl⟩)
          | app f1 f2 => cases f1 <;> simp [IsHeadVal, isHeadValBool] at hwhv <;> simp [leftmostTagAtom] at hl
          | _ => simp [IsHeadVal, isHeadValBool] at hwhv <;> simp [leftmostTagAtom] at hl
        | _ => simp [leftmostTagAtom] at hl
theorem rval_TAGH : forall n, RVal n .TAGH (unwrapVal emitHaltV) :=
  RVal.of_all rfl
    (EmitHaltCond.of_nonEmit (fun _ => And.intro (fun e => by cases e) (fun e => by cases e))
      (fun h => False.elim (IsEmittedTagH.not_atom (fun _ _ e => by cases e) h)))
    (fun _ _ _ _ ta _ k d extra _ =>
      emitsHalt_appV_three_steps emitHaltV ta k d extra (by decide) (emitsHaltAllContexts_tagh_app ta k d extra))

def sym5_Iv_appBody : SymTerm5 := s5AppBody (toSym5Pure (unwrapVal I_v)) .varX
def sym5_Bv_appBody : SymTerm5 := s5AppBody (toSym5 (unwrapVal B_v)) .varX
def sym5_Cv_appBody : SymTerm5 := s5AppBody (toSym5 (unwrapVal C_v)) .varX
def sym5_Sv_appBody : SymTerm5 := s5AppBody (toSym5 (unwrapVal S_v)) .varX
def sym5_T0_appBody : SymTerm5 := s5AppBody (toSym5Pure TAG0) .varX
def sym5_T1_appBody : SymTerm5 := s5AppBody (toSym5Pure TAG1) .varX
theorem Iv_appBody_safeIter_20_isSome : (sym5SafeIter 20 sym5_Iv_appBody).isSome = true := by decide
theorem Iv_appBody_head_is_varX_spine2 : (match sym5SafeIter 20 sym5_Iv_appBody with | some u => checkSym5VarXSpine2 u | none => false) = true := by decide

theorem RVal.to_zero : forall {j : Nat} {w : TagSBCI} {pw : STerm}, RVal j w pw -> RVal 0 w pw
  | 0, _, _, h => h
  | _ + 1, _, _, h => by simp only [RVal] at h ⊢; exact h.1

theorem emitsHaltAllContexts_of_rcomp_emitted {j : Nat} {r : TagSBCI} {tr : STerm}
    (hr : RComp j r tr) {d : Nat} {r' : TagSBCI} (hiter : tagIter d r = some r') (hr' : IsEmittedTagH r') :
    EmitsHaltAllContexts tr := by
  intro k d0 extra
  simp only [RComp] at hr
  exact hr k d0 extra fun w pw ⟨_, hmw⟩ hw => emitsHaltAllContexts_of_firstHeadValAt_to_emitted hw.to_zero hmw hiter hr' k d0 extra

theorem emitsHaltAllContexts_emit0_rcomp {j : Nat} {r : TagSBCI} {tr : STerm}
    (hr : RComp j r tr) {d : Nat} {r' : TagSBCI} (hiter : tagIter d r = some r') (hr' : IsEmittedTagH r') :
    EmitsHaltAllContexts (emitBitCombinator false @~ tr) := by
  intro k d0 extra
  rcases emit0_cps_unroll tr k d0 extra with ⟨u, he, hstep⟩
  have hc := emit0_32_head_is_varX_spine2; rw [he] at hc
  simp only [checkSym5VarXSpine2, Bool.and_eq_true, beq_iff_eq] at hc
  rcases hp : peelSym5 u with ⟨hd, args⟩; rw [hp] at hc
  have hhd : hd = .varX := hc.1; subst hhd
  cases args with | nil => simp at hc | cons ka args1 =>
  cases args1 with | nil => simp at hc | cons da restArgs =>
  rw [evalSym5_peelSym5 S S tr k d0 u, hp] at hstep
  simp only [evalSym5, List.map_cons, applySpine, ← applySpine_append_sterm] at hstep
  exact emitsHalt_of_stepStar hstep (emitsHaltAllContexts_of_rcomp_emitted hr hiter hr' _ _ _)

theorem emitsHaltAllContexts_emit1_rcomp {j : Nat} {r : TagSBCI} {tr : STerm}
    (hr : RComp j r tr) {d : Nat} {r' : TagSBCI} (hiter : tagIter d r = some r') (hr' : IsEmittedTagH r') :
    EmitsHaltAllContexts (emitBitCombinator true @~ tr) := by
  intro k d0 extra
  rcases emit1_cps_unroll tr k d0 extra with ⟨u, he, hstep⟩
  have hc := emit1_32_head_is_varX_spine2; rw [he] at hc
  simp only [checkSym5VarXSpine2, Bool.and_eq_true, beq_iff_eq] at hc
  rcases hp : peelSym5 u with ⟨hd, args⟩; rw [hp] at hc
  have hhd : hd = .varX := hc.1; subst hhd
  cases args with | nil => simp at hc | cons ka args1 =>
  cases args1 with | nil => simp at hc | cons da restArgs =>
  rw [evalSym5_peelSym5 S S tr k d0 u, hp] at hstep
  simp only [evalSym5, List.map_cons, applySpine, ← applySpine_append_sterm] at hstep
  exact emitsHalt_of_stepStar hstep (emitsHaltAllContexts_of_rcomp_emitted hr hiter hr' _ _ _)


def hasThreeSArgs : STerm -> Bool
  | .S @@ _ @@ _ @@ _ => true
  | l @@ _ => hasThreeSArgs l
  | _ => false

theorem hasThreeSArgs_app {h : STerm} (hh : hasThreeSArgs h = true) (y : STerm) : hasThreeSArgs (h @@ y) = true := by
  cases h with | S => simp [hasThreeSArgs] at hh | app l r => cases l with | S => simp [hasThreeSArgs] at hh | app l1 l2 => cases l1 with | S => simp [hasThreeSArgs] at hh | app l11 l12 => simp [hasThreeSArgs, hh]

theorem hasThreeSArgs_ne_TAGH {h : STerm} (hh : hasThreeSArgs h = true) (y : STerm) : h @@ y ≠ TAGH := by
  intro e; have hh' := hasThreeSArgs_app hh y; rw [e] at hh'; revert hh'; decide

theorem hasThreeSArgs_ne_STAGH {h : STerm} (hh : hasThreeSArgs h = true) (y : STerm) : h @@ y ≠ S @@ TAGH := by
  intro e; have hh' := hasThreeSArgs_app hh y; rw [e] at hh'; revert hh'; decide

theorem not_hasPrefix_of_hasThreeSArgs : forall (xs : List STerm) (h : STerm), hasThreeSArgs h = true -> hasPrefix h TAGH = false -> hasPrefix h (S @@ TAGH) = false -> hasPrefix (applySpine h xs) TAGH = false ∧ hasPrefix (applySpine h xs) (S @@ TAGH) = false
  | [], _, _, h1, h2 => ⟨h1, h2⟩
  | x :: xs, h, hh, h1, h2 => by
    have hne1 := hasThreeSArgs_ne_TAGH hh x
    have hne2 := hasThreeSArgs_ne_STAGH hh x
    have hx1 : hasPrefix (h @@ x) TAGH = false := by rw [hasPrefix.eq_2]; simp [hne1, h1]
    have hx2 : hasPrefix (h @@ x) (S @@ TAGH) = false := by rw [hasPrefix.eq_2]; simp [hne2, h2]
    exact not_hasPrefix_of_hasThreeSArgs xs (h @@ x) (hasThreeSArgs_app hh x) hx1 hx2

theorem rawTagObs_applySpine_S_ne_halt (a1 : STerm) (h1 : a1 ≠ S @@ (S @@ SINK)) (h2 : a1 ≠ TAGH) (rest : List STerm) :
    rawTagObs (applySpine (S @@ a1) rest) ≠ .HALT := by
  have hp : hasPrefix (applySpine (S @@ a1) rest) TAGH = false ∧ hasPrefix (applySpine (S @@ a1) rest) (S @@ TAGH) = false := by
    cases rest with
    | nil => exact ⟨by simp [applySpine, hasPrefix, TAGH, h1], by simp [applySpine, hasPrefix, h2]⟩
    | cons x xs =>
      have hne1 : S @@ a1 @@ x ≠ TAGH := by intro e; simp [TAGH] at e; exact h1 e.1
      have hne2 : S @@ a1 @@ x ≠ S @@ TAGH := by intro e; cases e
      have hne3 : S @@ a1 ≠ TAGH := by intro e; simp [TAGH] at e
      have hx1 : hasPrefix (S @@ a1 @@ x) TAGH = false := by rw [hasPrefix.eq_2]; simp [hne1, hasPrefix, TAGH, hne3, h1]
      have hx2 : hasPrefix (S @@ a1 @@ x) (S @@ TAGH) = false := by rw [hasPrefix.eq_2]; simp [hne2, hasPrefix, h2]
      cases xs with
      | nil => exact ⟨hx1, hx2⟩
      | cons y ys =>
        have hy1 : S @@ a1 @@ x @@ y ≠ TAGH := by intro e; cases e
        have hy2 : S @@ a1 @@ x @@ y ≠ S @@ TAGH := by intro e; cases e
        have hyx1 : hasPrefix (S @@ a1 @@ x @@ y) TAGH = false := by rw [hasPrefix.eq_2]; simp [hy1, hx1]
        have hyx2 : hasPrefix (S @@ a1 @@ x @@ y) (S @@ TAGH) = false := by rw [hasPrefix.eq_2]; simp [hy2, hx2]
        exact not_hasPrefix_of_hasThreeSArgs ys (S @@ a1 @@ x @@ y) rfl hyx1 hyx2
  simp [rawTagObs, hp.1, hp.2]
  split
  · intro e; cases e
  · split
    · intro e; cases e
    · intro e; cases e

theorem emitsHalt_of_appV_three_steps_inv (vf a k d : STerm) (extra : List STerm)
    (h : EmitsHalt (applySpine ((val vf @~ a) @@ k @@ d) extra)) :
    let k1 := S @@ (S @@ kApply a) @@ SINK @@ k
    EmitsHalt (applySpine (val vf @@ k1) ((k @@ k1) :: (S @@ S @@ S @@ k) :: d :: extra)) := by
  intro k1
  have s1 : LOStep (applySpine ((val vf @~ a) @@ k) (d :: extra)) = some (applySpine (S @@ (S @@ val vf) @@ (S @@ (S @@ kApply a) @@ SINK) @@ k @@ (S @@ S @@ S @@ k)) (d :: extra)) := loStep_applySpine_some (d :: extra) rfl rfl
  have s2 : LOStep (applySpine (S @@ (S @@ val vf) @@ (S @@ (S @@ kApply a) @@ SINK) @@ k @@ (S @@ S @@ S @@ k)) (d :: extra)) = some (applySpine (S @@ val vf @@ k @@ k1 @@ (S @@ S @@ S @@ k)) (d :: extra)) := loStep_applySpine_some (d :: extra) rfl rfl
  have s3 : LOStep (applySpine (S @@ val vf @@ k @@ k1 @@ (S @@ S @@ S @@ k)) (d :: extra)) = some (applySpine (val vf @@ k1) ((k @@ k1) :: (S @@ S @@ S @@ k) :: d :: extra)) := loStep_applySpine_some (d :: extra) rfl rfl
  have hn1 : rawTagObs (applySpine ((val vf @~ a) @@ k) (d :: extra)) ≠ .HALT := by
    change rawTagObs (applySpine (S @@ (S @@ (S @@ val vf) @@ (S @@ (S @@ kApply a) @@ SINK))) ((S @@ S @@ S) :: k :: d :: extra)) ≠ .HALT
    exact rawTagObs_applySpine_S_ne_halt _ (by simp [val, SINK]) (by simp [TAGH, val]) _
  have hn2 : rawTagObs (applySpine (S @@ (S @@ val vf) @@ (S @@ (S @@ kApply a) @@ SINK) @@ k @@ (S @@ S @@ S @@ k)) (d :: extra)) ≠ .HALT := by
    change rawTagObs (applySpine (S @@ (S @@ val vf)) ((S @@ (S @@ kApply a) @@ SINK) :: k :: (S @@ S @@ S @@ k) :: d :: extra)) ≠ .HALT
    exact rawTagObs_applySpine_S_ne_halt _ (by simp [val, SINK]) (by simp [TAGH, val]) _
  have hn3 : rawTagObs (applySpine (S @@ val vf @@ k @@ k1 @@ (S @@ S @@ S @@ k)) (d :: extra)) ≠ .HALT := by
    change rawTagObs (applySpine (S @@ val vf) (k :: k1 :: (S @@ S @@ S @@ k) :: d :: extra)) ≠ .HALT
    exact rawTagObs_applySpine_S_ne_halt _ (by simp [val, SINK]) (by simp [TAGH, val]) _
  exact emitsHalt_of_loStep_of_not_halt s3 hn3 (emitsHalt_of_loStep_of_not_halt s2 hn2 (emitsHalt_of_loStep_of_not_halt s1 hn1 h))


def cAppTerm (f a : STerm) : STerm :=
  S @@ (S @@ f) @@ (S @@ (S @@ kApply a) @@ SINK)

def s5CApp (f a : SymTerm5) : SymTerm5 :=
  .app (.app .S (.app .S f)) (.app (.app .S (.app .S (.app (.app .S (.app .S .SINK)) (.app (.app .S (.app .S a)) .SINK)))) .SINK)

theorem not_isHeadVal_emit0_app2 (r b w : TagSBCI) (m : Nat) (hm : FirstHeadValAt m (.app (.app .EMIT0 r) b) w) (hw : IsHeadVal w) : False := by
  have hs2 : ∀ x y, tagStep (.app (.app .EMIT0 x) y) = match tagStep x with | some x' => some (.app (.app .EMIT0 x') y) | none => Option.map (.app (.app .EMIT0 x)) (tagStep y) := fun x y => by simp only [tagStep]; cases tagStep x <;> rfl
  rcases tagIter_app2_atom_shape m .EMIT0 r b w hs2 hm.1 with ⟨r', b', hweq⟩; subst hweq
  simp [IsHeadVal, isHeadValBool] at hw

theorem not_isHeadVal_emit1_app2 (r b w : TagSBCI) (m : Nat) (hm : FirstHeadValAt m (.app (.app .EMIT1 r) b) w) (hw : IsHeadVal w) : False := by
  have hs2 : ∀ x y, tagStep (.app (.app .EMIT1 x) y) = match tagStep x with | some x' => some (.app (.app .EMIT1 x') y) | none => Option.map (.app (.app .EMIT1 x)) (tagStep y) := fun x y => by simp only [tagStep]; cases tagStep x <;> rfl
  rcases tagIter_app2_atom_shape m .EMIT1 r b w hs2 hm.1 with ⟨r', b', hweq⟩; subst hweq
  simp [IsHeadVal, isHeadValBool] at hw

def sym5_cApp_emit0 : SymTerm5 := .app (.app (sym5Val (s5CApp (toSym5Pure (emitBitCombinator false)) .varX)) .varK) .varD
def sym5_cApp_emit1 : SymTerm5 := .app (.app (sym5Val (s5CApp (toSym5Pure (emitBitCombinator true)) .varX)) .varK) .varD

theorem cApp_emit0_36_isSome : (sym5SafeIter 36 sym5_cApp_emit0).isSome = true := by decide
theorem cApp_emit0_36_head : (match sym5SafeIter 36 sym5_cApp_emit0 with | some u => checkSym5VarXSpine2 u | none => false) = true := by decide
theorem cApp_emit1_36_isSome : (sym5SafeIter 36 sym5_cApp_emit1).isSome = true := by decide
theorem cApp_emit1_36_head : (match sym5SafeIter 36 sym5_cApp_emit1 with | some u => checkSym5VarXSpine2 u | none => false) = true := by decide

theorem evalSym5_s5CApp (vf vg vx k d : STerm) (f a : SymTerm5) :
    evalSym5 vf vg vx k d (s5CApp f a) = cAppTerm (evalSym5 vf vg vx k d f) (evalSym5 vf vg vx k d a) := by
  simp only [s5CApp, cAppTerm, evalSym5, kApply]

theorem emitsHaltAllContexts_cApp_emit0 {j : Nat} {a : TagSBCI} {ta : STerm}
    (ha : RComp j a ta) {d : Nat} {r' : TagSBCI} (hiter : tagIter d a = some r') (hr' : IsEmittedTagH r') :
    EmitsHaltAllContexts (val (cAppTerm (emitBitCombinator false) ta)) := by
  intro k d0 extra
  have hs := applySpine_evalSym5_safeIter S S ta k d0 36 sym5_cApp_emit0
  cases e : sym5SafeIter 36 sym5_cApp_emit0 with
  | none => have hc := cApp_emit0_36_isSome; rw [e] at hc; cases hc
  | some u =>
    have hstep := hs u extra e
    simp only [sym5_cApp_emit0, evalSym5_sym5Val, evalSym5_s5CApp, evalSym5, evalSym5_toSym5Pure] at hstep
    have hc := cApp_emit0_36_head; rw [e] at hc
    simp only [checkSym5VarXSpine2, Bool.and_eq_true, beq_iff_eq] at hc
    rcases hp : peelSym5 u with ⟨hd, args⟩; rw [hp] at hc
    have hhd : hd = .varX := hc.1; subst hhd
    cases args with | nil => simp at hc | cons ka args1 =>
    cases args1 with | nil => simp at hc | cons da restArgs =>
    rw [evalSym5_peelSym5 S S ta k d0 u, hp] at hstep
    simp only [evalSym5, List.map_cons, applySpine, ← applySpine_append_sterm] at hstep
    exact emitsHalt_of_stepStar hstep (emitsHaltAllContexts_of_rcomp_emitted ha hiter hr' _ _ _)

theorem emitsHaltAllContexts_cApp_emit1 {j : Nat} {a : TagSBCI} {ta : STerm}
    (ha : RComp j a ta) {d : Nat} {r' : TagSBCI} (hiter : tagIter d a = some r') (hr' : IsEmittedTagH r') :
    EmitsHaltAllContexts (val (cAppTerm (emitBitCombinator true) ta)) := by
  intro k d0 extra
  have hs := applySpine_evalSym5_safeIter S S ta k d0 36 sym5_cApp_emit1
  cases e : sym5SafeIter 36 sym5_cApp_emit1 with
  | none => have hc := cApp_emit1_36_isSome; rw [e] at hc; cases hc
  | some u =>
    have hstep := hs u extra e
    simp only [sym5_cApp_emit1, evalSym5_sym5Val, evalSym5_s5CApp, evalSym5, evalSym5_toSym5Pure] at hstep
    have hc := cApp_emit1_36_head; rw [e] at hc
    simp only [checkSym5VarXSpine2, Bool.and_eq_true, beq_iff_eq] at hc
    rcases hp : peelSym5 u with ⟨hd, args⟩; rw [hp] at hc
    have hhd : hd = .varX := hc.1; subst hhd
    cases args with | nil => simp at hc | cons ka args1 =>
    cases args1 with | nil => simp at hc | cons da restArgs =>
    rw [evalSym5_peelSym5 S S ta k d0 u, hp] at hstep
    simp only [evalSym5, List.map_cons, applySpine, ← applySpine_append_sterm] at hstep
    exact emitsHalt_of_stepStar hstep (emitsHaltAllContexts_of_rcomp_emitted ha hiter hr' _ _ _)


def IsCPSRetValI (pv : STerm) : Prop :=
  forall (ta k d : STerm) (extra : List STerm) (ka20 da20 : SymTerm5) (rest20 : List SymTerm5),
    peelSym5 (sym5SafeIter 20 sym5_Iv_appBody |>.getD .S) = (.varX, ka20 :: da20 :: rest20) ->
    EmitsHalt (applySpine (val pv @@ k @@ d) extra) ->
    EmitsHalt (applySpine (val pv @@ evalSym5 S S ta k d ka20 @@ evalSym5 S S ta k d da20) (List.map (evalSym5 S S ta k d) rest20 ++ extra))

theorem rval_I_of_ret (hret : forall (v : TagSBCI) (pv : STerm), RVal 0 v pv -> IsCPSRetValI pv) :
    forall n, RVal n .I (unwrapVal I_v) := by
  refine RVal.of_all rfl ?_ ?_
  · exact EmitHaltCond.of_nonEmit (fun _ => And.intro (fun e => by cases e) (fun e => by cases e)) (fun h => False.elim (IsEmittedTagH.not_atom (fun _ _ e => by cases e) h))
  · intro n j hj a ta ha k d extra hk
    let k1 := S @@ (S @@ kApply ta) @@ SINK @@ k
    have hs20 := applySpine_evalSym5_safeIter S S ta k d 20 sym5_Iv_appBody
    cases e20 : sym5SafeIter 20 sym5_Iv_appBody with
    | none => have hc := Iv_appBody_safeIter_20_isSome; rw [e20] at hc; simp at hc
    | some u20 =>
      have hstep20 := hs20 u20 extra e20
      have heq20 : evalSym5 S S ta k d sym5_Iv_appBody = val (unwrapVal I_v) @@ k1 @@ (k @@ k1) @@ (S @@ S @@ S @@ k) @@ d := by
        simp only [sym5_Iv_appBody, s5AppBody, s5K1, s5KApply, evalSym5_sym5Val, evalSym5, I_v, unwrapVal, mkLam1, kPure, makeKInto, I_S, K_S, k1, kApply, val]
      rw [heq20] at hstep20
      have hc20 := Iv_appBody_head_is_varX_spine2; rw [e20] at hc20
      simp only [checkSym5VarXSpine2, Bool.and_eq_true, beq_iff_eq] at hc20
      rcases hp20 : peelSym5 u20 with ⟨hd20, args20⟩; rw [hp20] at hc20
      have hhd20 : hd20 = .varX := hc20.1; subst hhd20
      cases args20 with | nil => simp at hc20 | cons ka20 args20_1 =>
      cases args20_1 with | nil => simp at hc20 | cons da20 rest20 =>
      rw [evalSym5_peelSym5 S S ta k d u20, hp20] at hstep20
      simp only [evalSym5, List.map_cons, applySpine, ← applySpine_append_sterm] at hstep20
      refine emitsHalt_of_stepStar hstep20 ?_
      simp only [RComp] at ha
      refine ha _ _ _ fun va pva ⟨ma, hma⟩ hva => ?_
      refine hret va pva (RVal.to_zero hva) ta k d extra ka20 da20 rest20 (by simp [e20, hp20]) ?_
      refine hk va pva ⟨ma + 1, ?_⟩ hva
      refine ⟨by simp only [tagIter, tagStep, Option.some_bind]; exact hma.1, fun i u hi hu => ?_⟩
      cases i with
      | zero => simp only [tagIter, Option.some.injEq] at hu; subst hu; intro hhv; simp [IsHeadVal, isHeadValBool] at hhv
      | succ i => simp only [tagIter, tagStep, Option.some_bind] at hu; exact hma.2 i u (by omega) hu


theorem noVar_encodeCfgUniversal (c : CTSConfig) : noVar (encodeCfgUniversal c) = true := by
  simp [encodeCfgUniversal, noVar, noVar_ctsUniversalTag, noVar_encodeDataTag, noVar_encodeRulesTag]

theorem rcomp_lowerTagSBCI_noVar
    (hI : forall n, RVal n .I (unwrapVal I_v))
    (hB : forall n, RVal n .B (unwrapVal B_v))
    (hC : forall n, RVal n .C (unwrapVal C_v))
    (hS : forall n, RVal n .S (unwrapVal S_v))
    (hT0 : forall n, RVal n .TAG0 (S @@ TAG0 @@ SINK))
    (hT1 : forall n, RVal n .TAG1 (S @@ TAG1 @@ SINK))
    (hE0 : forall n, RVal n .EMIT0 (unwrapVal (emitBitCombinator false)))
    (hE1 : forall n, RVal n .EMIT1 (unwrapVal (emitBitCombinator true))) :
    forall (t : TagSBCI), noVar t = true -> forall (n : Nat), RComp n t (lowerTagSBCI t)
  | .S, _, n => RComp.of_val (hS n)
  | .I, _, n => RComp.of_val (hI n)
  | .B, _, n => RComp.of_val (hB n)
  | .C, _, n => RComp.of_val (hC n)
  | .TAG0, _, n => RComp.of_val (hT0 n)
  | .TAG1, _, n => RComp.of_val (hT1 n)
  | .TAGH, _, n => RComp.of_val (rval_TAGH n)
  | .EMIT0, _, n => RComp.of_val (hE0 n)
  | .EMIT1, _, n => RComp.of_val (hE1 n)
  | .var _, hnv, _ => by simp [noVar] at hnv
  | .app f a, hnv, n => by
    simp only [noVar, Bool.and_eq_true] at hnv
    exact RComp.app (rcomp_lowerTagSBCI_noVar hI hB hC hS hT0 hT1 hE0 hE1 f hnv.1 (n + 1)) (rcomp_lowerTagSBCI_noVar hI hB hC hS hT0 hT1 hE0 hE1 a hnv.2 n)


def IsUnsaturated : TagSBCI -> Prop
  | .app .EMIT0 _ | .app .EMIT1 _ => False
  | .app (.app .TAG0 _) _ | .app (.app .TAG1 _) _ => False
  | _ => True

theorem firstHeadValAt_app_atom_cong (c : TagSBCI) (hstepc : forall x, tagStep (.app c x) = Option.map (.app c) (tagStep x))
    (hheadc : forall x, IsHeadVal (.app c x) <-> IsHeadVal x) :
    forall (m : Nat) (a va : TagSBCI), FirstHeadValAt m a va -> FirstHeadValAt m (.app c a) (.app c va)
  | 0, a, va, hm => by
    simp only [FirstHeadValAt, tagIter, Option.some.injEq] at hm ⊢
    exact ⟨congrArg (TagSBCI.app c) hm.1, fun _ _ hi => by omega⟩
  | m + 1, a, va, hm => by
    simp only [FirstHeadValAt, tagIter, hstepc] at hm ⊢
    cases hr : tagStep a with
    | none => rw [hr] at hm; simp at hm
    | some a' =>
      rw [hr] at hm; simp only [Option.map, Option.some_bind] at hm ⊢
      have ih := firstHeadValAt_app_atom_cong c hstepc hheadc m a' va ⟨hm.1, fun i u hi hu => hm.2 (i + 1) u (by omega) (by simp only [tagIter, hr, Option.some_bind]; exact hu)⟩
      refine ⟨ih.1, fun i u hi hu => ?_⟩
      cases i with
      | zero => simp only [tagIter, Option.some.injEq] at hu; subst hu; rw [hheadc]; exact hm.2 0 a (by omega) rfl
      | succ i => simp only [tagIter, hstepc, hr, Option.map, Option.some_bind] at hu; exact ih.2 i u (by omega) hu

def IsCPSRetValE0 (pv : STerm) : Prop :=
  forall (ta k d : STerm) (extra : List STerm) (ka32 da32 : SymTerm5) (rest32 : List SymTerm5),
    peelSym5 (sym5SafeIter 32 sym5_emit0_term |>.getD .S) = (.varX, ka32 :: da32 :: rest32) ->
    EmitsHalt (applySpine (emitBitCombinator false @@ k @@ d) extra) ->
    EmitsHalt (applySpine (val pv @@ evalSym5 S S ta k d ka32 @@ evalSym5 S S ta k d da32) (List.map (evalSym5 S S ta k d) rest32 ++ extra))

def IsCPSRetValE1 (pv : STerm) : Prop :=
  forall (ta k d : STerm) (extra : List STerm) (ka32 da32 : SymTerm5) (rest32 : List SymTerm5),
    peelSym5 (sym5SafeIter 32 sym5_emit1_term |>.getD .S) = (.varX, ka32 :: da32 :: rest32) ->
    EmitsHalt (applySpine (emitBitCombinator true @@ k @@ d) extra) ->
    EmitsHalt (applySpine (val pv @@ evalSym5 S S ta k d ka32 @@ evalSym5 S S ta k d da32) (List.map (evalSym5 S S ta k d) rest32 ++ extra))


theorem tagIter_app_right_of_left_val (c va : TagSBCI)
    (hstepc : forall x y, tagStep (.app (.app c x) y) = match tagStep x with | some x' => some (.app (.app c x') y) | none => Option.map (.app (.app c x)) (tagStep y))
    (hva_none : tagStep va = none) :
    forall (m : Nat) (b vb : TagSBCI), tagIter m b = some vb -> tagIter m (.app (.app c va) b) = some (.app (.app c va) vb)
  | 0, b, vb, hm => by simp only [tagIter, Option.some.injEq] at hm ⊢; exact congrArg (TagSBCI.app (.app c va)) hm
  | m + 1, b, vb, hm => by
    simp only [tagIter, hstepc, hva_none] at hm ⊢
    cases hr : tagStep b with
    | none => rw [hr] at hm; simp at hm
    | some b' => rw [hr] at hm; simp [hr, Option.map] at hm ⊢; exact tagIter_app_right_of_left_val c va hstepc hva_none m b' vb hm


def IsCPSRetValT0 (pv : STerm) : Prop :=
  forall (ta k d : STerm) (extra : List STerm) (ka21 da21 : SymTerm5) (rest21 : List SymTerm5),
    peelSym5 (sym5SafeIter 21 sym5_T0_appBody |>.getD .S) = (.varX, ka21 :: da21 :: rest21) ->
    EmitsHalt (applySpine (val (S @@ TAG0 @@ SINK) @@ k @@ d) extra) ->
    EmitsHalt (applySpine (val pv @@ evalSym5 S S ta k d ka21 @@ evalSym5 S S ta k d da21) (List.map (evalSym5 S S ta k d) rest21 ++ extra))

def IsCPSRetValT1 (pv : STerm) : Prop :=
  forall (ta k d : STerm) (extra : List STerm) (ka21 da21 : SymTerm5) (rest21 : List SymTerm5),
    peelSym5 (sym5SafeIter 21 sym5_T1_appBody |>.getD .S) = (.varX, ka21 :: da21 :: rest21) ->
    EmitsHalt (applySpine (val (S @@ TAG1 @@ SINK) @@ k @@ d) extra) ->
    EmitsHalt (applySpine (val pv @@ evalSym5 S S ta k d ka21 @@ evalSym5 S S ta k d da21) (List.map (evalSym5 S S ta k d) rest21 ++ extra))

def IsCPSRetValB (pv : STerm) : Prop :=
  forall (ta k d : STerm) (extra : List STerm) (ka20 da20 : SymTerm5) (rest20 : List SymTerm5),
    peelSym5 (sym5SafeIter 20 sym5_Bv_appBody |>.getD .S) = (.varX, ka20 :: da20 :: rest20) ->
    EmitsHalt (applySpine (val (unwrapVal B_v) @@ k @@ d) extra) ->
    EmitsHalt (applySpine (val pv @@ evalSym5 S S ta k d ka20 @@ evalSym5 S S ta k d da20) (List.map (evalSym5 S S ta k d) rest20 ++ extra))

def IsCPSRetValC (pv : STerm) : Prop :=
  forall (ta k d : STerm) (extra : List STerm) (ka20 da20 : SymTerm5) (rest20 : List SymTerm5),
    peelSym5 (sym5SafeIter 20 sym5_Cv_appBody |>.getD .S) = (.varX, ka20 :: da20 :: rest20) ->
    EmitsHalt (applySpine (val (unwrapVal C_v) @@ k @@ d) extra) ->
    EmitsHalt (applySpine (val pv @@ evalSym5 S S ta k d ka20 @@ evalSym5 S S ta k d da20) (List.map (evalSym5 S S ta k d) rest20 ++ extra))

def IsCPSRetValS (pv : STerm) : Prop :=
  forall (ta k d : STerm) (extra : List STerm) (ka20 da20 : SymTerm5) (rest20 : List SymTerm5),
    peelSym5 (sym5SafeIter 20 sym5_Sv_appBody |>.getD .S) = (.varX, ka20 :: da20 :: rest20) ->
    EmitsHalt (applySpine (val (unwrapVal S_v) @@ k @@ d) extra) ->
    EmitsHalt (applySpine (val pv @@ evalSym5 S S ta k d ka20 @@ evalSym5 S S ta k d da20) (List.map (evalSym5 S S ta k d) rest20 ++ extra))

def IsCPSRetValAll (pv : STerm) : Prop :=
  IsCPSRetValI pv ∧ IsCPSRetValE0 pv ∧ IsCPSRetValE1 pv ∧ IsCPSRetValT0 pv ∧ IsCPSRetValT1 pv ∧ IsCPSRetValB pv ∧ IsCPSRetValC pv ∧ IsCPSRetValS pv


theorem firstHeadValAt_stuck_false {e : TagSBCI} (hnv : ¬IsHeadVal e) (hs : tagStep e = none) :
    forall (m : Nat) (w : TagSBCI), IsHeadVal w -> ¬FirstHeadValAt m e w
  | 0, w, hw, hm => by simp only [FirstHeadValAt, tagIter, Option.some.injEq] at hm; rcases hm with ⟨rfl, _⟩; exact hnv hw
  | m + 1, w, _, hm => by simp only [FirstHeadValAt, tagIter, hs] at hm; cases hm.1


def sym5_emitHalt_kd : SymTerm5 := .app (.app (toSym5 emitHaltV) .varK) .varD
theorem emitHalt_kd_8_isSome : (sym5SafeIter 8 sym5_emitHalt_kd).isSome = true := by decide
theorem emitHalt_kd_8_head_TAGH : (match sym5SafeIter 8 sym5_emitHalt_kd with | some u => (peelSym5 u).1 == .TAGH | none => false) = true := by decide

theorem emitHaltV_anyK_emits_halt (k d : STerm) (extra : List STerm) :
    EmitsHalt (applySpine (emitHaltV @@ k @@ d) extra) := by
  have hs := applySpine_evalSym5_safeIter S S S k d 8 sym5_emitHalt_kd
  cases e : sym5SafeIter 8 sym5_emitHalt_kd with
  | none => have hc := emitHalt_kd_8_isSome; rw [e] at hc; simp at hc
  | some u =>
    have hstep := hs u extra e
    have heq : evalSym5 S S S k d sym5_emitHalt_kd = emitHaltV @@ k @@ d := rfl
    rw [heq] at hstep
    have hc := emitHalt_kd_8_head_TAGH; rw [e] at hc; simp only [beq_iff_eq] at hc
    rcases hp : peelSym5 u with ⟨hd, args⟩; rw [hp] at hc; subst hc
    rw [evalSym5_peelSym5 S S S k d u, hp] at hstep
    simp only [evalSym5, ← applySpine_append_sterm] at hstep
    refine ⟨applySpine TAGH (List.map (evalSym5 S S S k d) args ++ extra), hstep, ?_⟩
    exact rawTagObs_HALT_of_hasPrefix_TAGH (hasPrefix_TAGH_applySpine TAGH _ rfl)

theorem isCPSRetValAll_tagH : IsCPSRetValAll (unwrapVal emitHaltV) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _ _ _ _ _ _ _ _; exact emitHaltV_anyK_emits_halt _ _ _)


def sym5_Iv_on_Iv : SymTerm5 := s5AppBody (toSym5 (unwrapVal I_v)) (sym5Val (toSym5 (unwrapVal I_v)))

theorem Iv_on_Iv_42_isSome : (sym5SafeIter 42 sym5_Iv_on_Iv).isSome = true := by decide
theorem Iv_on_Iv_42_head_varK : (match sym5SafeIter 42 sym5_Iv_on_Iv with | some u => (peelSym5 u).1 == .varK | none => false) = true := by decide

theorem eval_Iv_on_Iv_42 (k d : STerm) (extra : List STerm) :
    exists (args42 : List SymTerm5),
      StepStar (applySpine (val (unwrapVal I_v) @@ (S @@ (S @@ kApply (val (unwrapVal I_v))) @@ SINK @@ k) @@ (k @@ (S @@ (S @@ kApply (val (unwrapVal I_v))) @@ SINK @@ k)) @@ (S @@ S @@ S @@ k) @@ d) extra)
               (applySpine k (List.map (evalSym5 S S S k d) args42 ++ extra)) := by
  have hs := applySpine_evalSym5_safeIter S S S k d 42 sym5_Iv_on_Iv
  cases e : sym5SafeIter 42 sym5_Iv_on_Iv with
  | none => have hc := Iv_on_Iv_42_isSome; rw [e] at hc; simp at hc
  | some u =>
    have hstep := hs u extra e
    have heq : evalSym5 S S S k d sym5_Iv_on_Iv = val (unwrapVal I_v) @@ (S @@ (S @@ kApply (val (unwrapVal I_v))) @@ SINK @@ k) @@ (k @@ (S @@ (S @@ kApply (val (unwrapVal I_v))) @@ SINK @@ k)) @@ (S @@ S @@ S @@ k) @@ d := by
      simp only [sym5_Iv_on_Iv, s5AppBody, s5K1, s5KApply, evalSym5_sym5Val, evalSym5, I_v, unwrapVal, mkLam1, kPure, makeKInto, I_S, K_S, kApply, val]
    rw [heq] at hstep
    have hc := Iv_on_Iv_42_head_varK; rw [e] at hc; simp only [beq_iff_eq] at hc
    rcases hp : peelSym5 u with ⟨hd, args⟩; rw [hp] at hc; subst hc
    rw [evalSym5_peelSym5 S S S k d u, hp] at hstep
    simp only [evalSym5, ← applySpine_append_sterm] at hstep
    exact ⟨args, hstep⟩


def s5T0 : SymTerm5 := .app (.app .S (.app (.app .S (.app .S .SINK)) (.app .S .SINK))) .SINK
def s5T1 : SymTerm5 := .app (.app .S (.app (.app .S (.app .S .SINK)) (.app .S (.app .S .SINK)))) .SINK
def sym5_T0_real : SymTerm5 := s5AppBody s5T0 .varX
def sym5_T1_real : SymTerm5 := s5AppBody s5T1 .varX
theorem T0_real_21_isSome : (sym5SafeIter 21 sym5_T0_real).isSome = true := by decide
theorem T0_real_21_head : (match sym5SafeIter 21 sym5_T0_real with | some u => checkSym5VarXSpine2 u | none => false) = true := by decide
theorem T1_real_21_isSome : (sym5SafeIter 21 sym5_T1_real).isSome = true := by decide
theorem T1_real_21_head : (match sym5SafeIter 21 sym5_T1_real with | some u => checkSym5VarXSpine2 u | none => false) = true := by decide

def IsCPSRetValT0Real (pv : STerm) : Prop :=
  forall (ta k d : STerm) (extra : List STerm) (ka21 da21 : SymTerm5) (rest21 : List SymTerm5),
    peelSym5 ((sym5SafeIter 21 sym5_T0_real).getD .S) = (.varX, ka21 :: da21 :: rest21) ->
    EmitsHalt (applySpine (val (S @@ TAG0 @@ SINK) @@ k @@ d) extra) ->
    EmitsHalt (applySpine (val pv @@ evalSym5 S S ta k d ka21 @@ evalSym5 S S ta k d da21) (List.map (evalSym5 S S ta k d) rest21 ++ extra))

def IsCPSRetValT1Real (pv : STerm) : Prop :=
  forall (ta k d : STerm) (extra : List STerm) (ka21 da21 : SymTerm5) (rest21 : List SymTerm5),
    peelSym5 ((sym5SafeIter 21 sym5_T1_real).getD .S) = (.varX, ka21 :: da21 :: rest21) ->
    EmitsHalt (applySpine (val (S @@ TAG1 @@ SINK) @@ k @@ d) extra) ->
    EmitsHalt (applySpine (val pv @@ evalSym5 S S ta k d ka21 @@ evalSym5 S S ta k d da21) (List.map (evalSym5 S S ta k d) rest21 ++ extra))

theorem rval_TAG0_closed (hretT0 : forall (v : TagSBCI) (pv : STerm), RVal 0 v pv -> IsCPSRetValT0Real pv)
    (hsat : forall a b, forall n, RVal n (.app (.app .TAG0 a) b) (S @@ TAG0 @@ SINK)) :
    forall n, RVal n .TAG0 (S @@ TAG0 @@ SINK) := by
  refine RVal.of_all rfl ?_ ?_
  · exact EmitHaltCond.of_nonEmit (fun _ => And.intro (fun e => by cases e) (fun e => by cases e)) (fun h => False.elim (IsEmittedTagH.not_atom (fun _ _ e => by cases e) h))
  · intro n j hj a ta ha k d extra hk
    let k1 := S @@ (S @@ kApply ta) @@ SINK @@ k
    have hs21 := applySpine_evalSym5_safeIter S S ta k d 21 sym5_T0_real
    cases e21 : sym5SafeIter 21 sym5_T0_real with
    | none => have hc := T0_real_21_isSome; rw [e21] at hc; simp at hc
    | some u21 =>
      have hstep21 := hs21 u21 extra e21
      have heq21 : evalSym5 S S ta k d sym5_T0_real = val (S @@ TAG0 @@ SINK) @@ k1 @@ (k @@ k1) @@ (S @@ S @@ S @@ k) @@ d := rfl
      rw [heq21] at hstep21
      have hc21 := T0_real_21_head; rw [e21] at hc21
      simp only [checkSym5VarXSpine2, Bool.and_eq_true, beq_iff_eq] at hc21
      rcases hp21 : peelSym5 u21 with ⟨hd21, args21⟩; rw [hp21] at hc21
      have hhd21 : hd21 = .varX := hc21.1; subst hhd21
      cases args21 with | nil => simp at hc21 | cons ka21 args21_1 =>
      cases args21_1 with | nil => simp at hc21 | cons da21 rest21 =>
      rw [evalSym5_peelSym5 S S ta k d u21, hp21] at hstep21
      simp only [evalSym5, List.map_cons, applySpine, ← applySpine_append_sterm] at hstep21
      refine emitsHalt_of_stepStar hstep21 ?_
      simp only [RComp] at ha
      refine ha _ _ _ fun va pva _ hva => ?_
      refine hretT0 va pva (RVal.to_zero hva) ta k d extra ka21 da21 rest21 (by simp [e21, hp21]) ?_
      refine hk (.app .TAG0 a) (S @@ TAG0 @@ SINK) ⟨0, ⟨rfl, fun _ _ hi => by omega⟩⟩ ?_
      refine (RVal.of_all (v := .app .TAG0 a) (pv := S @@ TAG0 @@ SINK) rfl ?_ ?_) j
      · exact EmitHaltCond.of_nonEmit (fun _ => And.intro (fun e => by cases e) (fun e => by cases e)) (fun h => False.elim (not_isEmittedTagH_of_tag0_app a h))
      · intro n' j' hj' b tb hb k' d' extra' hk'
        let k1' := S @@ (S @@ kApply tb) @@ SINK @@ k'
        have hs21' := applySpine_evalSym5_safeIter S S tb k' d' 21 sym5_T0_real
        cases e21' : sym5SafeIter 21 sym5_T0_real with
        | none => have hc := T0_real_21_isSome; rw [e21'] at hc; simp at hc
        | some u21' =>
          have hstep21' := hs21' u21' extra' e21'
          have heq21' : evalSym5 S S tb k' d' sym5_T0_real = val (S @@ TAG0 @@ SINK) @@ k1' @@ (k' @@ k1') @@ (S @@ S @@ S @@ k') @@ d' := rfl
          rw [heq21'] at hstep21'
          have hc21' := T0_real_21_head; rw [e21'] at hc21'
          simp only [checkSym5VarXSpine2, Bool.and_eq_true, beq_iff_eq] at hc21'
          rcases hp21' : peelSym5 u21' with ⟨hd21', args21'⟩; rw [hp21'] at hc21'
          have hhd21' : hd21' = .varX := hc21'.1; subst hhd21'
          cases args21' with | nil => simp at hc21' | cons ka21' args21'_1 =>
          cases args21'_1 with | nil => simp at hc21' | cons da21' rest21' =>
          rw [evalSym5_peelSym5 S S tb k' d' u21', hp21'] at hstep21'
          simp only [evalSym5, List.map_cons, applySpine, ← applySpine_append_sterm] at hstep21'
          refine emitsHalt_of_stepStar hstep21' ?_
          simp only [RComp] at hb
          refine hb _ _ _ fun vb pvb _ hvb => ?_
          refine hretT0 vb pvb (RVal.to_zero hvb) tb k' d' extra' ka21' da21' rest21' (by simp [e21', hp21']) ?_
          exact hk' (.app (.app .TAG0 a) b) (S @@ TAG0 @@ SINK) ⟨0, ⟨rfl, fun _ _ hi => by omega⟩⟩ (hsat a b j')

theorem not_isEmittedTagH_of_tag1_app (a : TagSBCI) (h : IsEmittedTagH (.app .TAG1 a)) : False := by
  have hl := leftmostTagAtom_isEmittedTagH h
  simp [leftmostTagAtom] at hl

theorem rval_TAG1_closed
    (hretT1 : forall (v : TagSBCI) (pv : STerm), RVal 0 v pv -> IsCPSRetValT1Real pv)
    (hsat1 : forall (a b : TagSBCI) (n : Nat), RVal n (.app (.app .TAG1 a) b) (S @@ TAG1 @@ SINK)) :
    forall n, RVal n .TAG1 (S @@ TAG1 @@ SINK) := by
  refine RVal.of_all rfl ?_ ?_
  · exact EmitHaltCond.of_nonEmit (fun _ => And.intro (fun e => by cases e) (fun e => by cases e)) (fun h => False.elim (IsEmittedTagH.not_atom (fun _ _ e => by cases e) h))
  · intro n j hj a ta ha k d extra hk
    let k1 := S @@ (S @@ kApply ta) @@ SINK @@ k
    have hs21 := applySpine_evalSym5_safeIter S S ta k d 21 sym5_T1_real
    cases e21 : sym5SafeIter 21 sym5_T1_real with
    | none => have hc := T1_real_21_isSome; rw [e21] at hc; simp at hc
    | some u21 =>
      have hstep21 := hs21 u21 extra e21
      have heq21 : evalSym5 S S ta k d sym5_T1_real = val (S @@ TAG1 @@ SINK) @@ k1 @@ (k @@ k1) @@ (S @@ S @@ S @@ k) @@ d := rfl
      rw [heq21] at hstep21
      have hc21 := T1_real_21_head; rw [e21] at hc21
      simp only [checkSym5VarXSpine2, Bool.and_eq_true, beq_iff_eq] at hc21
      rcases hp21 : peelSym5 u21 with ⟨hd21, args21⟩; rw [hp21] at hc21
      have hhd21 : hd21 = .varX := hc21.1; subst hhd21
      cases args21 with | nil => simp at hc21 | cons ka21 args21_1 =>
      cases args21_1 with | nil => simp at hc21 | cons da21 rest21 =>
      rw [evalSym5_peelSym5 S S ta k d u21, hp21] at hstep21
      simp only [evalSym5, List.map_cons, applySpine, ← applySpine_append_sterm] at hstep21
      refine emitsHalt_of_stepStar hstep21 ?_
      simp only [RComp] at ha
      refine ha _ _ _ fun va pva _ hva => ?_
      refine hretT1 va pva (RVal.to_zero hva) ta k d extra ka21 da21 rest21 (by simp [e21, hp21]) ?_
      refine hk (.app .TAG1 a) (S @@ TAG1 @@ SINK) ⟨0, ⟨rfl, fun _ _ hi => by omega⟩⟩ ?_
      refine (RVal.of_all (v := .app .TAG1 a) (pv := S @@ TAG1 @@ SINK) rfl ?_ ?_) j
      · exact EmitHaltCond.of_nonEmit (fun _ => And.intro (fun e => by cases e) (fun e => by cases e)) (fun h => False.elim (not_isEmittedTagH_of_tag1_app a h))
      · intro n' j' hj' b tb hb k' d' extra' hk'
        let k1' := S @@ (S @@ kApply tb) @@ SINK @@ k'
        have hs21' := applySpine_evalSym5_safeIter S S tb k' d' 21 sym5_T1_real
        cases e21' : sym5SafeIter 21 sym5_T1_real with
        | none => have hc := T1_real_21_isSome; rw [e21'] at hc; simp at hc
        | some u21' =>
          have hstep21' := hs21' u21' extra' e21'
          have heq21' : evalSym5 S S tb k' d' sym5_T1_real = val (S @@ TAG1 @@ SINK) @@ k1' @@ (k' @@ k1') @@ (S @@ S @@ S @@ k') @@ d' := rfl
          rw [heq21'] at hstep21'
          have hc21' := T1_real_21_head; rw [e21'] at hc21'
          simp only [checkSym5VarXSpine2, Bool.and_eq_true, beq_iff_eq] at hc21'
          rcases hp21' : peelSym5 u21' with ⟨hd21', args21'⟩; rw [hp21'] at hc21'
          have hhd21' : hd21' = .varX := hc21'.1; subst hhd21'
          cases args21' with | nil => simp at hc21' | cons ka21' args21'_1 =>
          cases args21'_1 with | nil => simp at hc21' | cons da21' rest21' =>
          rw [evalSym5_peelSym5 S S tb k' d' u21', hp21'] at hstep21'
          simp only [evalSym5, List.map_cons, applySpine, ← applySpine_append_sterm] at hstep21'
          refine emitsHalt_of_stepStar hstep21' ?_
          simp only [RComp] at hb
          refine hb _ _ _ fun vb pvb _ hvb => ?_
          refine hretT1 vb pvb (RVal.to_zero hvb) tb k' d' extra' ka21' da21' rest21' (by simp [e21', hp21']) ?_
          exact hk' (.app (.app .TAG1 a) b) (S @@ TAG1 @@ SINK) ⟨0, ⟨rfl, fun _ _ hi => by omega⟩⟩ (hsat1 a b j')

end SCombinator.LambdaI
