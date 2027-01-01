import SCombinator.LambdaI
import SCombinator.CTSSim
import SCombinator.Simulation

namespace SCombinator.LambdaI
open SCombinator STerm

inductive IsCPSValue : STerm -> Prop where
  | mk (v : STerm) : IsCPSValue (val v)

def unwrapVal : STerm -> STerm
  | S @@ (S @@ S) @@ (S @@ (S @@ v) @@ S) => v
  | t => t

theorem unwrapVal_val (v : STerm) : unwrapVal (val v) = v := rfl

theorem val_eq_unwrap {t : STerm} (hv : IsCPSValue t) : t = val (unwrapVal t) := by
  cases hv
  rfl

theorem lowerTagSBCI_leaf_isCPSValue : forall (t : TagSBCI),
    (forall f a, t != .app f a) -> IsCPSValue (lowerTagSBCI t)
  | .S, _ => IsCPSValue.mk _
  | .I, _ => IsCPSValue.mk _
  | .B, _ => IsCPSValue.mk _
  | .C, _ => IsCPSValue.mk _
  | .TAG0, _ => IsCPSValue.mk _
  | .TAG1, _ => IsCPSValue.mk _
  | .TAGH, _ => IsCPSValue.mk _
  | .EMIT0, _ => IsCPSValue.mk _
  | .EMIT1, _ => IsCPSValue.mk _
  | .var _, _ => IsCPSValue.mk _
  | .app f a, h => False.elim (by simp at h)

def findLOObs (target : TagObs) : Nat -> STerm -> Option STerm
  | 0, t => if rawTagObs t = target then some t else none
  | n + 1, t =>
    if rawTagObs t = target then some t
    else match LOStep t with
      | none => none
      | some u => findLOObs target n u

theorem stepStar_of_findLOObs (target : TagObs) : forall (n : Nat) (t u : STerm),
    findLOObs target n t = some u -> And (StepStar t u) (rawTagObs u = target)
  | 0, t, u, h => by {
    simp only [findLOObs] at h;
    split at h;
    case isTrue ho =>
      simp only [Option.some.injEq] at h;
      subst h;
      exact And.intro (StepStar.refl t) ho
    case isFalse => cases h
  }
  | n + 1, t, u, h => by {
    simp only [findLOObs] at h;
    split at h;
    case isTrue ho =>
      simp only [Option.some.injEq] at h;
      subst h;
      exact And.intro (StepStar.refl t) ho
    case isFalse =>
      cases hs : LOStep t with
      | none => rw [hs] at h; cases h
      | some w =>
        rw [hs] at h;
        rcases stepStar_of_findLOObs target n w u h with ⟨hstar, ho⟩;
        exact And.intro (StepStar.trans (StepStar.tail (StepStar.refl t) hs) hstar) ho
  }

def applySpine : STerm -> List STerm -> STerm
  | h, List.nil => h
  | h, a :: rest => applySpine (h @@ a) rest

def inCPSContext (h : STerm) (extra : List STerm) : STerm :=
  applySpine (h @@ B0 @@ SINK) extra

theorem encodeCTS_eq_inCPSContext_nil (c : CTSConfig) :
    encodeCTS c = inCPSContext (lowerTagSBCI (encodeCfgUniversal c)) List.nil := rfl

theorem hasPrefix_TAGH_applySpine (h : STerm) (extra : List STerm)
    (hp : hasPrefix h TAGH = true) :
    hasPrefix (applySpine h extra) TAGH = true := by
  induction extra generalizing h with
  | nil => exact hp
  | cons x xs ih =>
    apply ih
    simp only [hasPrefix, hp, Bool.or_true]

theorem rawTagObs_HALT_of_hasPrefix_TAGH {t : STerm} (hp : hasPrefix t TAGH = true) :
    rawTagObs t = TagObs.HALT := by
  simp [rawTagObs, hp]

theorem loStep_appL_some {a b : STerm} (x : STerm)
    (hab : LOStep a = some b)
    (hnotS2 : forall p q, a = S @@ p @@ q -> False) :
    LOStep (a @@ x) = some (b @@ x) := by
  cases LOStep_app_cases a x with
  | inl hred =>
    rcases hred with ⟨p, q, hpq, _⟩
    exact False.elim (hnotS2 p q hpq)
  | inr hc =>
    rw [hc, hab, stepCongr_some]

def hasAtLeastThreeSpineArgs : STerm -> Bool
  | _ @@ _ @@ _ @@ _ => true
  | _ => false

theorem not_S2_of_hasThree {t : STerm} (h : hasAtLeastThreeSpineArgs t = true) :
    forall p q, t = S @@ p @@ q -> False := by
  intro p q heq
  subst heq
  simp [hasAtLeastThreeSpineArgs] at h

theorem hasThree_app {t : STerm} (h : hasAtLeastThreeSpineArgs t = true) (x : STerm) :
    hasAtLeastThreeSpineArgs (t @@ x) = true := by
  cases t with
  | S => simp [hasAtLeastThreeSpineArgs] at h
  | app f1 a1 =>
    cases f1 with
    | S => simp [hasAtLeastThreeSpineArgs] at h
    | app f2 a2 =>
      cases f2 with
      | S => simp [hasAtLeastThreeSpineArgs] at h
      | app f3 a3 => rfl

theorem loStep_applySpine_some : forall (xs : List STerm) {a b : STerm},
    LOStep a = some b ->
    hasAtLeastThreeSpineArgs a = true ->
    LOStep (applySpine a xs) = some (applySpine b xs)
  | List.nil, _, _, hab, _ => hab
  | x :: xs, _, _, hab, h3 =>
    loStep_applySpine_some xs (loStep_appL_some x hab (not_S2_of_hasThree h3)) (hasThree_app h3 x)

def findSafeTAGH : Nat -> STerm -> Option STerm
  | 0, t => if hasPrefix t TAGH then some t else none
  | n + 1, t =>
    if hasPrefix t TAGH then some t
    else if hasAtLeastThreeSpineArgs t then
      match LOStep t with
      | none => none
      | some u => findSafeTAGH n u
    else none

theorem applySpine_reaches_TAGH_of_findSafeTAGH : forall (n : Nat) (t u : STerm) (extra : List STerm),
    findSafeTAGH n t = some u ->
    And (StepStar (applySpine t extra) (applySpine u extra)) (hasPrefix u TAGH = true)
  | 0, t, u, extra, h => by {
    simp only [findSafeTAGH] at h;
    split at h;
    case isTrue hp =>
      simp only [Option.some.injEq] at h;
      subst h;
      exact And.intro (StepStar.refl _) hp
    case isFalse => cases h
  }
  | n + 1, t, u, extra, h => by {
    simp only [findSafeTAGH] at h;
    split at h;
    case isTrue hp =>
      simp only [Option.some.injEq] at h;
      subst h;
      exact And.intro (StepStar.refl _) hp
    case isFalse =>
      split at h;
      case isTrue h3 =>
        cases hs : LOStep t with
        | none => rw [hs] at h; cases h
        | some w =>
          rw [hs] at h;
          rcases applySpine_reaches_TAGH_of_findSafeTAGH n w u extra h with ⟨hstar, hp⟩;
          have hstep1 := loStep_applySpine_some extra hs h3;
          exact And.intro (StepStar.trans (StepStar.tail (StepStar.refl _) hstep1) hstar) hp
      case isFalse => cases h
  }

theorem emitHaltV_inCPSContext_emits_halt (extra : List STerm) :
    EmitsHalt (inCPSContext emitHaltV extra) := by
  have hf : (findSafeTAGH 25 (emitHaltV @@ B0 @@ SINK)).isSome = true := by decide
  cases e : findSafeTAGH 25 (emitHaltV @@ B0 @@ SINK) with
  | none => rw [e] at hf; cases hf
  | some u0 =>
    rcases applySpine_reaches_TAGH_of_findSafeTAGH 25 (emitHaltV @@ B0 @@ SINK) u0 extra e with ⟨hstar, hp⟩
    refine Exists.intro (applySpine u0 extra) (And.intro hstar ?_)
    exact rawTagObs_HALT_of_hasPrefix_TAGH (hasPrefix_TAGH_applySpine u0 extra hp)

theorem emitHaltV_exposes_halt :
    EmitsHalt (emitHaltV @@ B0 @@ SINK) :=
  emitHaltV_inCPSContext_emits_halt List.nil

theorem Iv_halt_cert :
    exists u, And (StepStar ((I_v @~ emitHaltV) @@ B0 @@ SINK) u) (rawTagObs u = TagObs.HALT) := by
  have hf : (findLOObs TagObs.HALT 32 ((I_v @~ emitHaltV) @@ B0 @@ SINK)).isSome = true := by decide
  cases e : findLOObs TagObs.HALT 32 ((I_v @~ emitHaltV) @@ B0 @@ SINK) with
  | none => rw [e] at hf; cases hf
  | some u => exact Exists.intro u (stepStar_of_findLOObs TagObs.HALT 32 _ u e)

theorem Bv_halt_cert :
    exists u, And (StepStar ((((B_v @~ I_v) @~ I_v) @~ emitHaltV) @@ B0 @@ SINK) u) (rawTagObs u = TagObs.HALT) := by
  have hf : (findLOObs TagObs.HALT 105 ((((B_v @~ I_v) @~ I_v) @~ emitHaltV) @@ B0 @@ SINK)).isSome = true := by decide
  cases e : findLOObs TagObs.HALT 105 ((((B_v @~ I_v) @~ I_v) @~ emitHaltV) @@ B0 @@ SINK) with
  | none => rw [e] at hf; cases hf
  | some u => exact Exists.intro u (stepStar_of_findLOObs TagObs.HALT 105 _ u e)

theorem Cv_halt_cert :
    exists u, And (StepStar ((((C_v @~ (B_v @~ I_v)) @~ I_v) @~ emitHaltV) @@ B0 @@ SINK) u) (rawTagObs u = TagObs.HALT) := by
  have hf : (findLOObs TagObs.HALT 140 ((((C_v @~ (B_v @~ I_v)) @~ I_v) @~ emitHaltV) @@ B0 @@ SINK)).isSome = true := by decide
  cases e : findLOObs TagObs.HALT 140 ((((C_v @~ (B_v @~ I_v)) @~ I_v) @~ emitHaltV) @@ B0 @@ SINK) with
  | none => rw [e] at hf; cases hf
  | some u => exact Exists.intro u (stepStar_of_findLOObs TagObs.HALT 140 _ u e)

theorem Sv_halt_cert :
    exists u, And (StepStar ((((S_v @~ (B_v @~ I_v)) @~ I_v) @~ emitHaltV) @@ B0 @@ SINK) u) (rawTagObs u = TagObs.HALT) := by
  have hf : (findLOObs TagObs.HALT 140 ((((S_v @~ (B_v @~ I_v)) @~ I_v) @~ emitHaltV) @@ B0 @@ SINK)).isSome = true := by decide
  cases e : findLOObs TagObs.HALT 140 ((((S_v @~ (B_v @~ I_v)) @~ I_v) @~ emitHaltV) @@ B0 @@ SINK) with
  | none => rw [e] at hf; cases hf
  | some u => exact Exists.intro u (stepStar_of_findLOObs TagObs.HALT 140 _ u e)
def PureSReachesHalt (t : STerm) : Prop :=
  EmitsHalt t

inductive TagCPSSimulates : TagSBCI -> Prop where
  | mk (t : TagSBCI) :
      (forall u, tagStep t = some u ->
        (forall extra, PureSReachesHalt (inCPSContext (lowerTagSBCI u) extra)) ->
        (forall extra, PureSReachesHalt (inCPSContext (lowerTagSBCI t) extra))) ->
      TagCPSSimulates t

theorem tagIter_lower_halt_transport : forall (k : Nat) (t nf : TagSBCI),
    tagIter k t = some nf ->
    (forall m u, m < k -> tagIter m t = some u -> TagCPSSimulates u) ->
    (forall extra, PureSReachesHalt (inCPSContext (lowerTagSBCI nf) extra)) ->
    (forall extra, PureSReachesHalt (inCPSContext (lowerTagSBCI t) extra))
  | 0, t, nf, hiter, _, hhalt => by {
    simp only [tagIter, Option.some.injEq] at hiter;
    subst hiter;
    exact hhalt
  }
  | k + 1, t, nf, hiter, hsim, hhalt => by {
    simp only [tagIter] at hiter;
    cases hstep : tagStep t with
    | none => rw [hstep] at hiter; cases hiter
    | some u =>
      rw [hstep, Option.some_bind] at hiter;
      cases hsim 0 t (Nat.zero_lt_succ k) rfl with
      | mk hback =>
        exact hback u hstep (tagIter_lower_halt_transport k u nf hiter
          (fun m w hm hw => hsim (m + 1) w (Nat.succ_lt_succ hm) (by simp only [tagIter, hstep, Option.some_bind]; exact hw))
          hhalt)
  }

theorem lowerTagSBCI_combinator_basis_sound :
    And (forall t : TagSBCI, (forall f a, t != .app f a) -> IsCPSValue (lowerTagSBCI t))
      (And (forall extra : List STerm, PureSReachesHalt (inCPSContext (lowerTagSBCI .TAGH) extra))
        (And (PureSReachesHalt (lowerTagSBCI (.app .I .TAGH) @@ B0 @@ SINK))
          (And (PureSReachesHalt (lowerTagSBCI (.app (.app (.app .B .I) .I) .TAGH) @@ B0 @@ SINK))
            (And (PureSReachesHalt (lowerTagSBCI (.app (.app (.app .C (.app .B .I)) .I) .TAGH) @@ B0 @@ SINK))
              (PureSReachesHalt (lowerTagSBCI (.app (.app (.app .S (.app .B .I)) .I) .TAGH) @@ B0 @@ SINK)))))) :=
  And.intro lowerTagSBCI_leaf_isCPSValue
    (And.intro emitHaltV_inCPSContext_emits_halt
      (And.intro Iv_halt_cert
        (And.intro Bv_halt_cert
          (And.intro Cv_halt_cert Sv_halt_cert))))

def PureSRealizesCTS (n : Nat) (c : CTSConfig) : Prop :=
  And (TagSimulates n (encodeCfgUniversal c) c)
    (And ((ctsIter n c).data = List.nil ->
        exists k nf, And (tagIter k (encodeCfgUniversal c) = some nf) (IsHaltTerm nf))
      (And (forall b next, EmitsBit (emitBit b next) b)
        (And (PureSReachesHalt emitHalt)
          (And (forall extra : List STerm, PureSReachesHalt (inCPSContext (lowerTagSBCI .TAGH) extra))
            (forall k nf,
              tagIter k (encodeCfgUniversal c) = some nf ->
              (forall m u, m < k -> tagIter m (encodeCfgUniversal c) = some u -> TagCPSSimulates u) ->
              (forall extra, PureSReachesHalt (inCPSContext (lowerTagSBCI nf) extra)) ->
              PureSReachesHalt (encodeCTS c))))))

theorem pureS_universal_cts (n : Nat) (c : CTSConfig) :
    PureSRealizesCTS n c :=
  And.intro (cts_universal_simulation n c)
    (And.intro (cts_universal_halting n c)
      (And.intro emitBit_emits
        (And.intro emitHalt_emits.1
          (And.intro emitHaltV_inCPSContext_emits_halt
            (fun k nf hiter hsim hhalt =>
              tagIter_lower_halt_transport k (encodeCfgUniversal c) nf hiter hsim hhalt List.nil)))))

inductive SymTerm2 where
  | S : SymTerm2
  | B0 : SymTerm2
  | SINK : SymTerm2
  | TAGH : SymTerm2
  | varA : SymTerm2
  | varK : SymTerm2
  | app : SymTerm2 -> SymTerm2 -> SymTerm2
  deriving DecidableEq, Repr

def evalSym2 (a k : STerm) : SymTerm2 -> STerm
  | .S => STerm.S
  | .B0 => B0
  | .SINK => SINK
  | .TAGH => TAGH
  | .varA => a
  | .varK => k
  | .app f x => STerm.app (evalSym2 a k f) (evalSym2 a k x)

def sym2HeadLOStep : SymTerm2 -> Option SymTerm2
  | .app (.app (.app .S x) y) z => some (.app (.app x z) (.app y z))
  | .app (.app (.app f1 f2) f3) x =>
    Option.map (fun f' => .app f' x) (sym2HeadLOStep (.app (.app f1 f2) f3))
  | _ => none

theorem sym2HeadLOStep_sound (a k : STerm) : forall s s',
    sym2HeadLOStep s = some s' -> LOStep (evalSym2 a k s) = some (evalSym2 a k s')
  | .app (.app (.app .S x) y) z, s', h => by
    simp only [sym2HeadLOStep, Option.some.injEq] at h
    subst h
    simp [evalSym2, LOStep]
  | .app (.app (.app (.app a1 a2) f2) f3) x, s', h => by
    simp only [sym2HeadLOStep] at h
    cases hs : sym2HeadLOStep (.app (.app (.app a1 a2) f2) f3) with
    | none => rw [hs] at h; cases h
    | some w =>
      rw [hs] at h; simp only [Option.map, Option.some.injEq] at h
      subst h
      have ih := sym2HeadLOStep_sound a k (.app (.app (.app a1 a2) f2) f3) w hs
      simp only [evalSym2, LOStep] at ih ⊢
      rw [ih]
  | .S, _, h => by simp [sym2HeadLOStep] at h
  | .B0, _, h => by simp [sym2HeadLOStep] at h
  | .SINK, _, h => by simp [sym2HeadLOStep] at h
  | .TAGH, _, h => by simp [sym2HeadLOStep] at h
  | .varA, _, h => by simp [sym2HeadLOStep] at h
  | .varK, _, h => by simp [sym2HeadLOStep] at h
  | .app .S _, _, h => by simp [sym2HeadLOStep] at h
  | .app .B0 _, _, h => by simp [sym2HeadLOStep] at h
  | .app .SINK _, _, h => by simp [sym2HeadLOStep] at h
  | .app .TAGH _, _, h => by simp [sym2HeadLOStep] at h
  | .app .varA _, _, h => by simp [sym2HeadLOStep] at h
  | .app .varK _, _, h => by simp [sym2HeadLOStep] at h
  | .app (.app .S _) _, _, h => by simp [sym2HeadLOStep] at h
  | .app (.app .B0 _) _, _, h => by simp [sym2HeadLOStep] at h
  | .app (.app .SINK _) _, _, h => by simp [sym2HeadLOStep] at h
  | .app (.app .TAGH _) _, _, h => by simp [sym2HeadLOStep] at h
  | .app (.app .varA _) _, _, h => by simp [sym2HeadLOStep] at h
  | .app (.app .varK _) _, _, h => by simp [sym2HeadLOStep] at h
def sym2HasPrefixTAGH : SymTerm2 -> Bool
  | .TAGH => true
  | .app f _ => sym2HasPrefixTAGH f
  | _ => false

theorem hasPrefix_TAGH_of_sym2 (a k : STerm) : forall s,
    sym2HasPrefixTAGH s = true -> hasPrefix (evalSym2 a k s) TAGH = true
  | .TAGH, _ => by simp only [evalSym2]; decide
  | .app f x, h => by
    simp only [sym2HasPrefixTAGH] at h
    simp only [evalSym2, hasPrefix, hasPrefix_TAGH_of_sym2 a k f h, Bool.or_true]
  | .S, h => by simp [sym2HasPrefixTAGH] at h
  | .B0, h => by simp [sym2HasPrefixTAGH] at h
  | .SINK, h => by simp [sym2HasPrefixTAGH] at h
  | .varA, h => by simp [sym2HasPrefixTAGH] at h
  | .varK, h => by simp [sym2HasPrefixTAGH] at h

def sym2HasThreeArgs : SymTerm2 -> Bool
  | .app (.app (.app _ _) _) _ => true
  | _ => false

theorem hasThree_of_sym2 (a k : STerm) : forall s,
    sym2HasThreeArgs s = true -> hasAtLeastThreeSpineArgs (evalSym2 a k s) = true
  | .app (.app (.app _ _) _) _, _ => rfl
  | .S, h => by simp [sym2HasThreeArgs] at h
  | .B0, h => by simp [sym2HasThreeArgs] at h
  | .SINK, h => by simp [sym2HasThreeArgs] at h
  | .TAGH, h => by simp [sym2HasThreeArgs] at h
  | .varA, h => by simp [sym2HasThreeArgs] at h
  | .varK, h => by simp [sym2HasThreeArgs] at h
  | .app .S _, h => by simp [sym2HasThreeArgs] at h
  | .app .B0 _, h => by simp [sym2HasThreeArgs] at h
  | .app .SINK _, h => by simp [sym2HasThreeArgs] at h
  | .app .TAGH _, h => by simp [sym2HasThreeArgs] at h
  | .app .varA _, h => by simp [sym2HasThreeArgs] at h
  | .app .varK _, h => by simp [sym2HasThreeArgs] at h
  | .app (.app .S _) _, h => by simp [sym2HasThreeArgs] at h
  | .app (.app .B0 _) _, h => by simp [sym2HasThreeArgs] at h
  | .app (.app .SINK _) _, h => by simp [sym2HasThreeArgs] at h
  | .app (.app .TAGH _) _, h => by simp [sym2HasThreeArgs] at h
  | .app (.app .varA _) _, h => by simp [sym2HasThreeArgs] at h
  | .app (.app .varK _) _, h => by simp [sym2HasThreeArgs] at h

def sym2FindSafeTAGH : Nat -> SymTerm2 -> Option SymTerm2
  | 0, s => if sym2HasPrefixTAGH s then some s else none
  | n + 1, s =>
    if sym2HasPrefixTAGH s then some s
    else if sym2HasThreeArgs s then
      match sym2HeadLOStep s with
      | none => none
      | some u => sym2FindSafeTAGH n u
    else none

theorem applySpine_evalSym2_reaches_TAGH (a k : STerm) : forall (n : Nat) (s u : SymTerm2) (extra : List STerm),
    sym2FindSafeTAGH n s = some u ->
    And (StepStar (applySpine (evalSym2 a k s) extra) (applySpine (evalSym2 a k u) extra))
        (hasPrefix (evalSym2 a k u) TAGH = true)
  | 0, s, u, extra, h => by {
    simp only [sym2FindSafeTAGH] at h;
    split at h;
    case isTrue hp =>
      simp only [Option.some.injEq] at h;
      subst h;
      exact And.intro (StepStar.refl _) (hasPrefix_TAGH_of_sym2 a k s hp)
    case isFalse => cases h
  }
  | n + 1, s, u, extra, h => by {
    simp only [sym2FindSafeTAGH] at h;
    split at h;
    case isTrue hp =>
      simp only [Option.some.injEq] at h;
      subst h;
      exact And.intro (StepStar.refl _) (hasPrefix_TAGH_of_sym2 a k s hp)
    case isFalse =>
      split at h;
      case isTrue h3 =>
        cases hs : sym2HeadLOStep s with
        | none => rw [hs] at h; cases h
        | some w =>
          rw [hs] at h;
          rcases applySpine_evalSym2_reaches_TAGH a k n w u extra h with ⟨hstar, hp⟩;
          have hstep1 := loStep_applySpine_some extra (sym2HeadLOStep_sound a k s w hs) (hasThree_of_sym2 a k s h3);
          exact And.intro (StepStar.trans (StepStar.tail (StepStar.refl _) hstep1) hstar) hp
      case isFalse => cases h
  }

def sym2Val (v : SymTerm2) : SymTerm2 :=
  .app (.app .S (.app .S .S)) (.app (.app .S (.app .S v)) .S)

def sym2EmitHaltV : SymTerm2 :=
  sym2Val (.app .S (.app (.app .S (.app .S .TAGH)) .SINK))

def sym2KApplyA : SymTerm2 :=
  .app (.app .S (.app .S .SINK)) (.app (.app .S (.app .S .varA)) .SINK)

def sym2AppV_emitHaltV_a_k : SymTerm2 :=
  .app (.app (.app .S (.app (.app .S (.app .S sym2EmitHaltV)) (.app (.app .S (.app .S sym2KApplyA)) .SINK))) (.app (.app .S .S) .S)) .varK

theorem evalSym2_emitHaltV_appV_k (a k : STerm) :
    evalSym2 a k sym2AppV_emitHaltV_a_k = (emitHaltV @~ a) @@ k := rfl

theorem emitHaltV_appV_anyK_emits_halt (a k : STerm) (extra : List STerm) :
    EmitsHalt (applySpine ((emitHaltV @~ a) @@ k) extra) := by
  have hf : (sym2FindSafeTAGH 15 sym2AppV_emitHaltV_a_k).isSome = true := by decide
  cases e : sym2FindSafeTAGH 15 sym2AppV_emitHaltV_a_k with
  | none => rw [e] at hf; cases hf
  | some u0 =>
    rcases applySpine_evalSym2_reaches_TAGH a k 15 sym2AppV_emitHaltV_a_k u0 extra e with ⟨hstar, hp⟩
    have hstar' : StepStar (applySpine ((emitHaltV @~ a) @@ k) extra) (applySpine (evalSym2 a k u0) extra) := hstar
    refine Exists.intro (applySpine (evalSym2 a k u0) extra) (And.intro hstar' ?_)
    exact rawTagObs_HALT_of_hasPrefix_TAGH (hasPrefix_TAGH_applySpine (evalSym2 a k u0) extra hp)

theorem appV_app_applySpine_three_steps (f a k : STerm) (extra : List STerm) :
    let k1 := S @@ (S @@ kApply a) @@ SINK @@ k
    StepStar (applySpine ((f @~ a) @@ k) extra)
             (applySpine (f @@ k1) ((k @@ k1) :: (S @@ S @@ S @@ k) :: extra)) := by
  intro k1
  have s1 : LOStep ((f @~ a) @@ k) = some (S @@ (S @@ f) @@ (S @@ (S @@ kApply a) @@ SINK) @@ k @@ (S @@ S @@ S @@ k)) := rfl
  have s2 : LOStep (S @@ (S @@ f) @@ (S @@ (S @@ kApply a) @@ SINK) @@ k @@ (S @@ S @@ S @@ k)) =
      some (S @@ f @@ k @@ k1 @@ (S @@ S @@ S @@ k)) := rfl
  have s3 : LOStep (S @@ f @@ k @@ k1 @@ (S @@ S @@ S @@ k)) =
      some (f @@ k1 @@ (k @@ k1) @@ (S @@ S @@ S @@ k)) := rfl
  have h1 := loStep_applySpine_some extra s1 rfl
  have h2 := loStep_applySpine_some extra s2 rfl
  have h3 := loStep_applySpine_some extra s3 rfl
  exact StepStar.tail (StepStar.tail (StepStar.tail (StepStar.refl _) h1) h2) h3

def isTagApp : TagSBCI -> Bool
  | .app _ _ => true
  | _ => false

theorem hasTagHLeft_app_anyK_emits_halt : forall (t : TagSBCI),
    hasTagHLeft t = true ->
    isTagApp t = true ->
    forall (k : STerm) (extra : List STerm),
    EmitsHalt (applySpine (lowerTagSBCI t @@ k) extra)
  | .TAGH, _, happ, _, _ => by simp [isTagApp] at happ
  | .app .TAGH a, _, _, k, extra => by
    simp only [lowerTagSBCI]
    exact emitHaltV_appV_anyK_emits_halt (lowerTagSBCI a) k extra
  | .app (.app f1 a1) b, h, _, k, extra => by
    simp only [hasTagHLeft] at h
    simp only [lowerTagSBCI]
    let k1 := S @@ (S @@ kApply (lowerTagSBCI b)) @@ SINK @@ k
    have h3 := appV_app_applySpine_three_steps (lowerTagSBCI (.app f1 a1)) (lowerTagSBCI b) k extra
    rcases hasTagHLeft_app_anyK_emits_halt (.app f1 a1) h rfl k1 ((k @@ k1) :: (S @@ S @@ S @@ k) :: extra) with ⟨u, hstar, ho⟩
    exact Exists.intro u (And.intro (StepStar.trans h3 hstar) ho)
  | .S, h, _, _, _ => by simp [hasTagHLeft] at h
  | .I, h, _, _, _ => by simp [hasTagHLeft] at h
  | .B, h, _, _, _ => by simp [hasTagHLeft] at h
  | .C, h, _, _, _ => by simp [hasTagHLeft] at h
  | .TAG0, h, _, _, _ => by simp [hasTagHLeft] at h
  | .TAG1, h, _, _, _ => by simp [hasTagHLeft] at h
  | .EMIT0, h, _, _, _ => by simp [hasTagHLeft] at h
  | .EMIT1, h, _, _, _ => by simp [hasTagHLeft] at h
  | .var _, h, _, _, _ => by simp [hasTagHLeft] at h

theorem hasTagHLeft_inCPSContext_emits_halt : forall (nf : TagSBCI),
    hasTagHLeft nf = true ->
    forall (extra : List STerm), EmitsHalt (inCPSContext (lowerTagSBCI nf) extra)
  | .TAGH, _, extra => emitHaltV_inCPSContext_emits_halt extra
  | .app f a, h, extra => hasTagHLeft_app_anyK_emits_halt (.app f a) h rfl B0 (SINK :: extra)
  | .S, h, _ => by simp [hasTagHLeft] at h
  | .I, h, _ => by simp [hasTagHLeft] at h
  | .B, h, _ => by simp [hasTagHLeft] at h
  | .C, h, _ => by simp [hasTagHLeft] at h
  | .TAG0, h, _ => by simp [hasTagHLeft] at h
  | .TAG1, h, _ => by simp [hasTagHLeft] at h
  | .EMIT0, h, _ => by simp [hasTagHLeft] at h
  | .EMIT1, h, _ => by simp [hasTagHLeft] at h
  | .var _, h, _ => by simp [hasTagHLeft] at h

/-! ## 5-Variable Parametric Reflection (`SymTerm5`) for `I_v`, `B_v`, `C_v`, `S_v` -/

inductive SymTerm5 where
  | S : SymTerm5
  | B0 : SymTerm5
  | SINK : SymTerm5
  | TAG0 : SymTerm5
  | TAG1 : SymTerm5
  | TAGH : SymTerm5
  | varF : SymTerm5
  | varG : SymTerm5
  | varX : SymTerm5
  | varK : SymTerm5
  | varD : SymTerm5
  | app : SymTerm5 -> SymTerm5 -> SymTerm5
  deriving DecidableEq, Repr

def evalSym5 (vf vg vx k d : STerm) : SymTerm5 -> STerm
  | .S => STerm.S
  | .B0 => B0
  | .SINK => SINK
  | .TAG0 => TAG0
  | .TAG1 => TAG1
  | .TAGH => TAGH
  | .varF => vf
  | .varG => vg
  | .varX => vx
  | .varK => k
  | .varD => d
  | .app f x => STerm.app (evalSym5 vf vg vx k d f) (evalSym5 vf vg vx k d x)

def sym5HeadLOStep : SymTerm5 -> Option SymTerm5
  | .app (.app (.app .S x) y) z => some (.app (.app x z) (.app y z))
  | .app (.app .SINK y) z => some (.app (.app .S z) (.app y z))
  | .app (.app (.app f1 f2) f3) x =>
    Option.map (fun f' => .app f' x) (sym5HeadLOStep (.app (.app f1 f2) f3))
  | _ => none

theorem sym5HeadLOStep_sound (vf vg vx k d : STerm) : forall s s',
    sym5HeadLOStep s = some s' ->
    LOStep (evalSym5 vf vg vx k d s) = some (evalSym5 vf vg vx k d s')
  | .app (.app (.app .S x) y) z, s', h => by
    simp only [sym5HeadLOStep, Option.some.injEq] at h
    subst h
    simp [evalSym5, LOStep]
  | .app (.app .SINK y) z, s', h => by
    simp only [sym5HeadLOStep, Option.some.injEq] at h
    subst h
    simp [evalSym5, SINK]; rfl
  | .app (.app (.app (.app a1 a2) f2) f3) x, s', h => by
    simp only [sym5HeadLOStep] at h
    cases hs : sym5HeadLOStep (.app (.app (.app a1 a2) f2) f3) with
    | none => rw [hs] at h; cases h
    | some w =>
      rw [hs] at h; simp only [Option.map, Option.some.injEq] at h
      subst h
      have ih := sym5HeadLOStep_sound vf vg vx k d (.app (.app (.app a1 a2) f2) f3) w hs
      simp only [evalSym5, LOStep] at ih ⊢
      rw [ih]
  | .app (.app (.app .SINK y) z) x, s', h => by
    simp only [sym5HeadLOStep, Option.map, Option.some.injEq] at h
    subst h
    simp [evalSym5, SINK]; rfl
  | .S, _, h => by simp [sym5HeadLOStep] at h
  | .B0, _, h => by simp [sym5HeadLOStep] at h
  | .SINK, _, h => by simp [sym5HeadLOStep] at h
  | .TAG0, _, h => by simp [sym5HeadLOStep] at h
  | .TAG1, _, h => by simp [sym5HeadLOStep] at h
  | .TAGH, _, h => by simp [sym5HeadLOStep] at h
  | .varF, _, h => by simp [sym5HeadLOStep] at h
  | .varG, _, h => by simp [sym5HeadLOStep] at h
  | .varX, _, h => by simp [sym5HeadLOStep] at h
  | .varK, _, h => by simp [sym5HeadLOStep] at h
  | .varD, _, h => by simp [sym5HeadLOStep] at h
  | .app .S _, _, h => by simp [sym5HeadLOStep] at h
  | .app .B0 _, _, h => by simp [sym5HeadLOStep] at h
  | .app .SINK _, _, h => by simp [sym5HeadLOStep] at h
  | .app .TAG0 _, _, h => by simp [sym5HeadLOStep] at h
  | .app .TAG1 _, _, h => by simp [sym5HeadLOStep] at h
  | .app .TAGH _, _, h => by simp [sym5HeadLOStep] at h
  | .app .varF _, _, h => by simp [sym5HeadLOStep] at h
  | .app .varG _, _, h => by simp [sym5HeadLOStep] at h
  | .app .varX _, _, h => by simp [sym5HeadLOStep] at h
  | .app .varK _, _, h => by simp [sym5HeadLOStep] at h
  | .app .varD _, _, h => by simp [sym5HeadLOStep] at h
  | .app (.app .S _) _, _, h => by simp [sym5HeadLOStep] at h
  | .app (.app .B0 _) _, _, h => by simp [sym5HeadLOStep] at h
  | .app (.app .TAG0 _) _, _, h => by simp [sym5HeadLOStep] at h
  | .app (.app .TAG1 _) _, _, h => by simp [sym5HeadLOStep] at h
  | .app (.app .TAGH _) _, _, h => by simp [sym5HeadLOStep] at h
  | .app (.app .varF _) _, _, h => by simp [sym5HeadLOStep] at h
  | .app (.app .varG _) _, _, h => by simp [sym5HeadLOStep] at h
  | .app (.app .varX _) _, _, h => by simp [sym5HeadLOStep] at h
  | .app (.app .varK _) _, _, h => by simp [sym5HeadLOStep] at h
  | .app (.app .varD _) _, _, h => by simp [sym5HeadLOStep] at h
def sym5HasThreeArgs : SymTerm5 -> Bool
  | .app (.app (.app _ _) _) _ => true
  | _ => false

theorem hasThree_of_sym5 (vf vg vx k d : STerm) : forall s,
    sym5HasThreeArgs s = true -> hasAtLeastThreeSpineArgs (evalSym5 vf vg vx k d s) = true
  | .app (.app (.app _ _) _) _, _ => rfl
  | .S, h => by simp [sym5HasThreeArgs] at h
  | .B0, h => by simp [sym5HasThreeArgs] at h
  | .SINK, h => by simp [sym5HasThreeArgs] at h
  | .TAG0, h => by simp [sym5HasThreeArgs] at h
  | .TAG1, h => by simp [sym5HasThreeArgs] at h
  | .TAGH, h => by simp [sym5HasThreeArgs] at h
  | .varF, h => by simp [sym5HasThreeArgs] at h
  | .varG, h => by simp [sym5HasThreeArgs] at h
  | .varX, h => by simp [sym5HasThreeArgs] at h
  | .varK, h => by simp [sym5HasThreeArgs] at h
  | .varD, h => by simp [sym5HasThreeArgs] at h
  | .app .S _, h => by simp [sym5HasThreeArgs] at h
  | .app .B0 _, h => by simp [sym5HasThreeArgs] at h
  | .app .SINK _, h => by simp [sym5HasThreeArgs] at h
  | .app .TAG0 _, h => by simp [sym5HasThreeArgs] at h
  | .app .TAG1 _, h => by simp [sym5HasThreeArgs] at h
  | .app .TAGH _, h => by simp [sym5HasThreeArgs] at h
  | .app .varF _, h => by simp [sym5HasThreeArgs] at h
  | .app .varG _, h => by simp [sym5HasThreeArgs] at h
  | .app .varX _, h => by simp [sym5HasThreeArgs] at h
  | .app .varK _, h => by simp [sym5HasThreeArgs] at h
  | .app .varD _, h => by simp [sym5HasThreeArgs] at h
  | .app (.app .S _) _, h => by simp [sym5HasThreeArgs] at h
  | .app (.app .B0 _) _, h => by simp [sym5HasThreeArgs] at h
  | .app (.app .SINK _) _, h => by simp [sym5HasThreeArgs] at h
  | .app (.app .TAG0 _) _, h => by simp [sym5HasThreeArgs] at h
  | .app (.app .TAG1 _) _, h => by simp [sym5HasThreeArgs] at h
  | .app (.app .TAGH _) _, h => by simp [sym5HasThreeArgs] at h
  | .app (.app .varF _) _, h => by simp [sym5HasThreeArgs] at h
  | .app (.app .varG _) _, h => by simp [sym5HasThreeArgs] at h
  | .app (.app .varX _) _, h => by simp [sym5HasThreeArgs] at h
  | .app (.app .varK _) _, h => by simp [sym5HasThreeArgs] at h
  | .app (.app .varD _) _, h => by simp [sym5HasThreeArgs] at h

def sym5SafeIter : Nat -> SymTerm5 -> Option SymTerm5
  | 0, s => some s
  | n + 1, s =>
    if sym5HasThreeArgs s then
      match sym5HeadLOStep s with
      | none => none
      | some u => sym5SafeIter n u
    else none

theorem applySpine_evalSym5_safeIter (vf vg vx k d : STerm) :
    forall (n : Nat) (s u : SymTerm5) (extra : List STerm),
    sym5SafeIter n s = some u ->
    StepStar (applySpine (evalSym5 vf vg vx k d s) extra) (applySpine (evalSym5 vf vg vx k d u) extra)
  | 0, s, u, extra, h => by
    simp only [sym5SafeIter, Option.some.injEq] at h
    subst h
    exact StepStar.refl _
  | n + 1, s, u, extra, h => by {
    simp only [sym5SafeIter] at h;
    split at h;
    case isTrue h3 =>
      cases hs : sym5HeadLOStep s with
      | none => rw [hs] at h; cases h
      | some w =>
        rw [hs] at h;
        have ih := applySpine_evalSym5_safeIter vf vg vx k d n w u extra h;
        have hstep1 := loStep_applySpine_some extra (sym5HeadLOStep_sound vf vg vx k d s w hs) (hasThree_of_sym5 vf vg vx k d s h3);
        exact StepStar.trans (StepStar.tail (StepStar.refl _) hstep1) ih
    case isFalse => cases h
  }
def toSym5 : STerm -> SymTerm5
  | STerm.S => .S
  | f @@ a =>
    if (f @@ a) == B0 then .B0
    else if (f @@ a) == SINK then .SINK
    else if (f @@ a) == TAG0 then .TAG0
    else if (f @@ a) == TAG1 then .TAG1
    else if (f @@ a) == TAGH then .TAGH
    else .app (toSym5 f) (toSym5 a)

theorem evalSym5_toSym5_closed (vf vg vx k d : STerm) : forall (t : STerm),
    evalSym5 vf vg vx k d (toSym5 t) = t
  | STerm.S => rfl
  | f @@ a => by
    simp only [toSym5]
    split
    case isTrue h =>
      have heq : f @@ a = B0 := eq_of_beq h
      rw [heq]; rfl
    case isFalse =>
      split
      case isTrue h =>
        have heq : f @@ a = SINK := eq_of_beq h
        rw [heq]; rfl
      case isFalse =>
        split
        case isTrue h =>
          have heq : f @@ a = TAG0 := eq_of_beq h
          rw [heq]; rfl
        case isFalse =>
          split
          case isTrue h =>
            have heq : f @@ a = TAG1 := eq_of_beq h
            rw [heq]; rfl
          case isFalse =>
            split
            case isTrue h =>
              have heq : f @@ a = TAGH := eq_of_beq h
              rw [heq]; rfl
            case isFalse =>
              simp only [evalSym5, evalSym5_toSym5_closed vf vg vx k d f, evalSym5_toSym5_closed vf vg vx k d a]

def sym5Val (v : SymTerm5) : SymTerm5 :=
  .app (.app .S (.app .S .S)) (.app (.app .S (.app .S v)) .S)

def sym5AppV (f a : SymTerm5) : SymTerm5 :=
  .app (.app .S (.app (.app .S (.app .S f))
    (.app (.app .S (.app .S (.app (.app .S (.app .S .SINK)) (.app (.app .S (.app .S a)) .SINK)))) .SINK)))
    (.app (.app .S .S) .S)

theorem evalSym5_sym5Val (vf vg vx k d : STerm) (v : SymTerm5) :
    evalSym5 vf vg vx k d (sym5Val v) = val (evalSym5 vf vg vx k d v) := rfl

theorem evalSym5_sym5AppV (vf vg vx k d : STerm) (f a : SymTerm5) :
    evalSym5 vf vg vx k d (sym5AppV f a) = evalSym5 vf vg vx k d f @~ evalSym5 vf vg vx k d a := rfl

def sym5_Iv_term : SymTerm5 :=
  .app (.app (sym5AppV (toSym5 I_v) (sym5Val .varX)) .varK) .varD

def sym5_Bv_term : SymTerm5 :=
  .app (.app (sym5AppV (sym5AppV (sym5AppV (toSym5 B_v) (sym5Val .varF)) (sym5Val .varG)) (sym5Val .varX)) .varK) .varD

def sym5_Cv_term : SymTerm5 :=
  .app (.app (sym5AppV (sym5AppV (sym5AppV (toSym5 C_v) (sym5Val .varF)) (sym5Val .varG)) (sym5Val .varX)) .varK) .varD

def sym5_Sv_term : SymTerm5 :=
  .app (.app (sym5AppV (sym5AppV (sym5AppV (toSym5 S_v) (sym5Val .varF)) (sym5Val .varG)) (sym5Val .varX)) .varK) .varD

--
--
--
--
theorem Iv_safeIter_23_isSome : (sym5SafeIter 23 sym5_Iv_term).isSome = true := by decide
theorem Bv_safeIter_29_isSome : (sym5SafeIter 29 sym5_Bv_term).isSome = true := by decide
theorem Cv_safeIter_29_isSome : (sym5SafeIter 29 sym5_Cv_term).isSome = true := by decide
theorem Sv_safeIter_29_isSome : (sym5SafeIter 29 sym5_Sv_term).isSome = true := by decide

/-! ## Parametric CPS Unrolling Theorems (`Iv_cps_unroll` – `Sv_cps_unroll`) -/

theorem Iv_cps_unroll (vx k d : STerm) (extra : List STerm) :
    exists u : SymTerm5,
      And (sym5SafeIter 23 sym5_Iv_term = some u)
          (StepStar (applySpine ((I_v @~ val vx) @@ k @@ d) extra)
                    (applySpine (evalSym5 S S vx k d u) extra)) := by
  have hf := Iv_safeIter_23_isSome
  cases e : sym5SafeIter 23 sym5_Iv_term with
  | none => rw [e] at hf; cases hf
  | some u =>
    refine Exists.intro u (And.intro rfl ?_)
    have heq : evalSym5 S S vx k d sym5_Iv_term = (I_v @~ val vx) @@ k @@ d := rfl
    rw [← heq]
    exact applySpine_evalSym5_safeIter S S vx k d 23 sym5_Iv_term u extra e

theorem Bv_cps_unroll (vf vg vx k d : STerm) (extra : List STerm) :
    exists u : SymTerm5,
      And (sym5SafeIter 29 sym5_Bv_term = some u)
          (StepStar (applySpine ((((B_v @~ val vf) @~ val vg) @~ val vx) @@ k @@ d) extra)
                    (applySpine (evalSym5 vf vg vx k d u) extra)) := by
  have hf := Bv_safeIter_29_isSome
  cases e : sym5SafeIter 29 sym5_Bv_term with
  | none => rw [e] at hf; cases hf
  | some u =>
    refine Exists.intro u (And.intro rfl ?_)
    have heq : evalSym5 vf vg vx k d sym5_Bv_term = (((B_v @~ val vf) @~ val vg) @~ val vx) @@ k @@ d := rfl
    rw [← heq]
    exact applySpine_evalSym5_safeIter vf vg vx k d 29 sym5_Bv_term u extra e

theorem Cv_cps_unroll (vf vg vx k d : STerm) (extra : List STerm) :
    exists u : SymTerm5,
      And (sym5SafeIter 29 sym5_Cv_term = some u)
          (StepStar (applySpine ((((C_v @~ val vf) @~ val vg) @~ val vx) @@ k @@ d) extra)
                    (applySpine (evalSym5 vf vg vx k d u) extra)) := by
  have hf := Cv_safeIter_29_isSome
  cases e : sym5SafeIter 29 sym5_Cv_term with
  | none => rw [e] at hf; cases hf
  | some u =>
    refine Exists.intro u (And.intro rfl ?_)
    have heq : evalSym5 vf vg vx k d sym5_Cv_term = (((C_v @~ val vf) @~ val vg) @~ val vx) @@ k @@ d := rfl
    rw [← heq]
    exact applySpine_evalSym5_safeIter vf vg vx k d 29 sym5_Cv_term u extra e

theorem Sv_cps_unroll (vf vg vx k d : STerm) (extra : List STerm) :
    exists u : SymTerm5,
      And (sym5SafeIter 29 sym5_Sv_term = some u)
          (StepStar (applySpine ((((S_v @~ val vf) @~ val vg) @~ val vx) @@ k @@ d) extra)
                    (applySpine (evalSym5 vf vg vx k d u) extra)) := by
  have hf := Sv_safeIter_29_isSome
  cases e : sym5SafeIter 29 sym5_Sv_term with
  | none => rw [e] at hf; cases hf
  | some u =>
    refine Exists.intro u (And.intro rfl ?_)
    have heq : evalSym5 vf vg vx k d sym5_Sv_term = (((S_v @~ val vf) @~ val vg) @~ val vx) @@ k @@ d := rfl
    rw [← heq]
    exact applySpine_evalSym5_safeIter vf vg vx k d 29 sym5_Sv_term u extra e

/-! ## Big-Step Call-by-Value CPS Adequacy (`CBVEval` & `CBVHalt`) -/

inductive IsTagVal : TagSBCI -> Prop where
  | S : IsTagVal .S
  | I : IsTagVal .I
  | B : IsTagVal .B
  | C : IsTagVal .C
  | TAG0 : IsTagVal .TAG0
  | TAG1 : IsTagVal .TAG1
  | TAGH : IsTagVal .TAGH
  | EMIT0 : IsTagVal .EMIT0
  | EMIT1 : IsTagVal .EMIT1
  | var (n : Nat) : IsTagVal (.var n)
  | appB1 {f : TagSBCI} : IsTagVal f -> IsTagVal (.app .B f)
  | appB2 {f g : TagSBCI} : IsTagVal f -> IsTagVal g -> IsTagVal (.app (.app .B f) g)
  | appC1 {f : TagSBCI} : IsTagVal f -> IsTagVal (.app .C f)
  | appC2 {f x : TagSBCI} : IsTagVal f -> IsTagVal x -> IsTagVal (.app (.app .C f) x)
  | appS1 {f : TagSBCI} : IsTagVal f -> IsTagVal (.app .S f)
  | appS2 {f g : TagSBCI} : IsTagVal f -> IsTagVal g -> IsTagVal (.app (.app .S f) g)

def CPSPreservesHalt (t1 t2 : STerm) : Prop :=
  forall (k d : STerm) (extra : List STerm),
    EmitsHalt (applySpine (STerm.app (STerm.app t2 k) d) extra) ->
    EmitsHalt (applySpine (STerm.app (STerm.app t1 k) d) extra)

theorem CPSPreservesHalt.refl (t : STerm) : CPSPreservesHalt t t :=
  fun _ _ _ h => h

theorem CPSPreservesHalt.trans {t1 t2 t3 : STerm}
    (h12 : CPSPreservesHalt t1 t2) (h23 : CPSPreservesHalt t2 t3) :
    CPSPreservesHalt t1 t3 :=
  fun k d extra h3 => h12 k d extra (h23 k d extra h3)

theorem CPSPreservesHalt.of_inCPSContext {t1 t2 : STerm}
    (h : CPSPreservesHalt t1 t2) (extra : List STerm) :
    EmitsHalt (inCPSContext t2 extra) -> EmitsHalt (inCPSContext t1 extra) :=
  fun h2 => h B0 SINK extra h2

inductive CBVHalt : TagSBCI -> Prop where
  | tagH {nf : TagSBCI} : hasTagHLeft nf = true -> CBVHalt nf
  | step {t u : TagSBCI} :
      CPSPreservesHalt (lowerTagSBCI t) (lowerTagSBCI u) ->
      CBVHalt u ->
      CBVHalt t

theorem cbvHalt_emits_halt {t : TagSBCI} (hh : CBVHalt t) :
    forall (extra : List STerm), EmitsHalt (inCPSContext (lowerTagSBCI t) extra) := by {
  induction hh with
  | tagH htag => exact hasTagHLeft_inCPSContext_emits_halt _ htag
  | step hpres _ ih =>
    intro extra;
    exact hpres.of_inCPSContext extra (ih extra)
}

theorem encodeCTS_halts_of_cbvHalt (c : CTSConfig) (hh : CBVHalt (encodeCfgUniversal c)) :
    PureSReachesHalt (encodeCTS c) :=
  cbvHalt_emits_halt hh List.nil

theorem emitsHalt_of_stepStar {t u : STerm} (hs : StepStar t u) (hu : EmitsHalt u) :
    EmitsHalt t := by {
  rcases hu with ⟨w, hw, hobs⟩;
  exact Exists.intro w (And.intro (StepStar.trans hs hw) hobs)
}

theorem stepStar_of_loStep_of_ne {t u w : STerm}
    (hstep : LOStep t = some u)
    (hne : t ≠ w)
    (hw : StepStar t w) :
    StepStar u w := by {
  induction hw with
  | refl => exact False.elim (hne rfl)
  | tail htm hmv ih =>
    rename_i m v;
    by_cases htm_eq : t = m
    · subst htm_eq;
      rw [hstep, Option.some.injEq] at hmv;
      subst hmv;
      exact StepStar.refl _
    · exact StepStar.tail (ih htm_eq) hmv
}

theorem emitsHalt_advance_loStep {t u : STerm}
    (hstep : LOStep t = some u)
    (hnot : rawTagObs t ≠ TagObs.HALT)
    (ht : EmitsHalt t) :
    EmitsHalt u := by {
  rcases ht with ⟨w, hw, hobs⟩;
  have hne : t ≠ w := fun heq => hnot (heq ▸ hobs);
  exact Exists.intro w (And.intro (stepStar_of_loStep_of_ne hstep hne hw) hobs)
}

def isSafeSSpine : STerm -> Bool
  | STerm.app (STerm.app (STerm.app STerm.S a3) a2) _ => decide (a3 ≠ TAGH ∧ a2 ≠ STerm.app STerm.S SINK)
  | STerm.app f _ => isSafeSSpine f
  | _ => false

theorem isSafeSSpine_applySpine (h : STerm) (extra : List STerm)
    (hs : isSafeSSpine h = true) :
    isSafeSSpine (applySpine h extra) = true := by {
  induction extra generalizing h with
  | nil => exact hs
  | cons x xs ih =>
    apply ih;
    cases h with
    | S => simp [isSafeSSpine] at hs
    | app f1 a1 =>
      cases f1 with
      | S => simp [isSafeSSpine] at hs
      | app f2 a2 =>
        cases f2 with
        | S => simp [isSafeSSpine] at hs ⊢
        | app f3 a3 => simp [isSafeSSpine] at hs ⊢; exact hs
}

theorem isSafeSSpine_not_hasPrefix_TAGH : forall (t : STerm),
    isSafeSSpine t = true -> hasPrefix t TAGH = false
  | STerm.S, h => by simp [isSafeSSpine] at h
  | STerm.app STerm.S _, h => by simp [isSafeSSpine] at h
  | STerm.app (STerm.app STerm.S _) _, h => by simp [isSafeSSpine] at h
  | STerm.app (STerm.app (STerm.app STerm.S a3) a2) a1, h => by {
    have ha2 : a2 ≠ STerm.app STerm.S SINK := (of_decide_eq_true h).2;
    have h0 : decide (STerm.S = TAGH) = false := by decide;
    have h1 : decide (STerm.app STerm.S a3 = TAGH) = false := decide_eq_false (by intro e; cases e);
    have h2 : decide (STerm.app (STerm.app STerm.S a3) a2 = TAGH) = false := decide_eq_false (by intro e; injection e with _ h'; exact ha2 h');
    have h3 : decide (STerm.app (STerm.app (STerm.app STerm.S a3) a2) a1 = TAGH) = false := decide_eq_false (by intro e; cases e);
    simp only [hasPrefix, h0, h1, h2, h3, Bool.false_or]
  }
  | STerm.app (STerm.app (STerm.app (STerm.app f4 a4) a3) a2) a1, h => by {
    have hf : isSafeSSpine (STerm.app (STerm.app (STerm.app f4 a4) a3) a2) = true := h;
    have ih := isSafeSSpine_not_hasPrefix_TAGH (STerm.app (STerm.app (STerm.app f4 a4) a3) a2) hf;
    have hne : STerm.app (STerm.app (STerm.app (STerm.app f4 a4) a3) a2) a1 ≠ TAGH := by { intro e; rw [e] at h; simp [isSafeSSpine] at h };
    generalize hprev : STerm.app (STerm.app (STerm.app f4 a4) a3) a2 = prev at ih hne ⊢;
    simp only [hasPrefix, ih, decide_eq_false hne, Bool.false_or]
  }

theorem isSafeSSpine_not_hasPrefix_STAGH : forall (t : STerm),
    isSafeSSpine t = true -> hasPrefix t (STerm.app STerm.S TAGH) = false
  | STerm.S, h => by simp [isSafeSSpine] at h
  | STerm.app STerm.S _, h => by simp [isSafeSSpine] at h
  | STerm.app (STerm.app STerm.S _) _, h => by simp [isSafeSSpine] at h
  | STerm.app (STerm.app (STerm.app STerm.S a3) a2) a1, h => by {
    have ha3 : a3 ≠ TAGH := (of_decide_eq_true h).1;
    have h0 : decide (STerm.S = STerm.app STerm.S TAGH) = false := by decide;
    have h1 : decide (STerm.app STerm.S a3 = STerm.app STerm.S TAGH) = false := decide_eq_false (by intro e; injection e with _ h'; exact ha3 h');
    have h2 : decide (STerm.app (STerm.app STerm.S a3) a2 = STerm.app STerm.S TAGH) = false := decide_eq_false (by intro e; cases e);
    have h3 : decide (STerm.app (STerm.app (STerm.app STerm.S a3) a2) a1 = STerm.app STerm.S TAGH) = false := decide_eq_false (by intro e; cases e);
    simp only [hasPrefix, h0, h1, h2, h3, Bool.false_or]
  }
  | STerm.app (STerm.app (STerm.app (STerm.app f4 a4) a3) a2) a1, h => by {
    have hf : isSafeSSpine (STerm.app (STerm.app (STerm.app f4 a4) a3) a2) = true := h;
    have ih := isSafeSSpine_not_hasPrefix_STAGH (STerm.app (STerm.app (STerm.app f4 a4) a3) a2) hf;
    have hne : STerm.app (STerm.app (STerm.app (STerm.app f4 a4) a3) a2) a1 ≠ STerm.app STerm.S TAGH := by { intro e; rw [e] at h; simp [isSafeSSpine] at h };
    generalize hprev : STerm.app (STerm.app (STerm.app f4 a4) a3) a2 = prev at ih hne ⊢;
    simp only [hasPrefix, ih, decide_eq_false hne, Bool.false_or]
  }

theorem rawTagObs_ne_HALT_of_isSafeSSpine {t : STerm} (hs : isSafeSSpine t = true) :
    rawTagObs t ≠ TagObs.HALT := by {
  have h1 := isSafeSSpine_not_hasPrefix_TAGH t hs;
  have h2 := isSafeSSpine_not_hasPrefix_STAGH t hs;
  by_cases b1 : hasPrefix t TAG1 = true <;> by_cases b0 : hasPrefix t TAG0 = true <;>
    simp [rawTagObs, h1, h2, b1, b0]
}

theorem CPSPreservesHalt.appL {f1 f2 : STerm} (a : STerm)
    (hf2_ne : f2 ≠ S @@ (S @@ SINK))
    (hf : CPSPreservesHalt f1 f2) :
    CPSPreservesHalt (f1 @~ a) (f2 @~ a) := by
  intro k d extra h2
  let k1 := S @@ (S @@ kApply a) @@ SINK @@ k
  let d1 := k @@ k1
  let extra1 := (S @@ S @@ S @@ k) :: d :: extra
  have hs1 := appV_app_applySpine_three_steps f1 a k (d :: extra)
  have s1 : LOStep (applySpine ((f2 @~ a) @@ k) (d :: extra)) =
      some (applySpine (S @@ (S @@ f2) @@ (S @@ (S @@ kApply a) @@ SINK) @@ k @@ (S @@ S @@ S @@ k)) (d :: extra)) :=
    loStep_applySpine_some (d :: extra) rfl rfl
  have s2 : LOStep (applySpine (S @@ (S @@ f2) @@ (S @@ (S @@ kApply a) @@ SINK) @@ k @@ (S @@ S @@ S @@ k)) (d :: extra)) =
      some (applySpine (S @@ f2 @@ k @@ k1 @@ (S @@ S @@ S @@ k)) (d :: extra)) :=
    loStep_applySpine_some (d :: extra) rfl rfl
  have s3 : LOStep (applySpine (S @@ f2 @@ k @@ k1 @@ (S @@ S @@ S @@ k)) (d :: extra)) =
      some (applySpine (f2 @@ k1 @@ d1) extra1) :=
    loStep_applySpine_some (d :: extra) rfl rfl
  have hs0_safe : isSafeSSpine ((f2 @~ a) @@ k) = true := by
    simp only [appV, isSafeSSpine]
    exact decide_eq_true (And.intro (by intro e; cases e) (by intro e; cases e))
  have hs1_safe : isSafeSSpine (S @@ (S @@ f2) @@ (S @@ (S @@ kApply a) @@ SINK) @@ k) = true := by
    simp only [isSafeSSpine]
    exact decide_eq_true (And.intro (by intro e; cases e) (by intro e; cases e))
  have h2_1 := emitsHalt_advance_loStep s1 (rawTagObs_ne_HALT_of_isSafeSSpine (isSafeSSpine_applySpine _ (d :: extra) hs0_safe)) h2
  have h2_2 := emitsHalt_advance_loStep s2 (rawTagObs_ne_HALT_of_isSafeSSpine (isSafeSSpine_applySpine _ (d :: extra) hs1_safe)) h2_1
  by_cases hs3 : isSafeSSpine (S @@ f2 @@ k @@ k1) = true
  case pos =>
    have h2_3 := emitsHalt_advance_loStep s3 (rawTagObs_ne_HALT_of_isSafeSSpine (isSafeSSpine_applySpine _ (d :: extra) hs3)) h2_2
    exact emitsHalt_of_stepStar hs1 (hf k1 d1 extra1 h2_3)
  case neg =>
    simp only [isSafeSSpine, decide_eq_true_iff, not_and, Classical.not_not] at hs3
    by_cases hf2 : f2 = TAGH
    case pos =>
      subst hf2
      have htagh : EmitsHalt (applySpine (TAGH @@ k1 @@ d1) extra1) := by
        refine Exists.intro (applySpine (TAGH @@ k1 @@ d1) extra1) (And.intro (StepStar.refl _) ?_)
        have hp0 : hasPrefix (TAGH @@ k1 @@ d1) TAGH = true := by
          simp only [hasPrefix, TAGH]
          simp [hasPrefix, TAGH]
        exact rawTagObs_HALT_of_hasPrefix_TAGH (hasPrefix_TAGH_applySpine _ extra1 hp0)
      exact emitsHalt_of_stepStar hs1 (hf k1 d1 extra1 htagh)
    case neg =>
      have hk : k = S @@ SINK := hs3 hf2
      subst hk
      have hnot3 : rawTagObs (applySpine (S @@ f2 @@ (S @@ SINK) @@ k1 @@ (S @@ S @@ S @@ (S @@ SINK))) (d :: extra)) ≠ TagObs.HALT := by
        have h3_ne : forall (u : STerm), hasAtLeastThreeSpineArgs u = true -> u ≠ TAGH ∧ u ≠ S @@ TAGH := by
          intro u h3
          cases u with
          | S => simp [hasAtLeastThreeSpineArgs] at h3
          | app f1 a1 =>
            cases f1 with
            | S => simp [hasAtLeastThreeSpineArgs] at h3
            | app f2' a2 =>
              cases f2' with
              | S => simp [hasAtLeastThreeSpineArgs] at h3
              | app f3 a3 => exact And.intro (fun e => by cases e) (fun e => by cases e)
        have hstep_app : forall (xs : List STerm) (hd : STerm),
            hasAtLeastThreeSpineArgs hd = true ->
            hasPrefix hd TAGH = false ->
            hasPrefix hd (S @@ TAGH) = false ->
            hasPrefix (applySpine hd xs) TAGH = false ∧ hasPrefix (applySpine hd xs) (S @@ TAGH) = false := by
          intro xs
          induction xs with
          | nil => intro _ _ hb1 hb2; exact And.intro hb1 hb2
          | cons y ys ih =>
            intro hd h3 hb1 hb2
            have h3y := hasThree_app h3 y
            have hne := h3_ne (hd @@ y) h3y
            apply ih (hd @@ y) h3y
            · rw [hasPrefix.eq_def]; dsimp only; rw [hb1, Bool.or_false]; exact decide_eq_false hne.1
            · rw [hasPrefix.eq_def]; dsimp only; rw [hb2, Bool.or_false]; exact decide_eq_false hne.2
        have hb1 : hasPrefix (S @@ f2 @@ (S @@ SINK) @@ k1) TAGH = false := by
          have e0 : decide (S = TAGH) = false := by decide
          have e1 : decide (S @@ f2 = TAGH) = false := decide_eq_false (by intro e; cases e)
          have e2 : decide (S @@ f2 @@ (S @@ SINK) = TAGH) = false := decide_eq_false (by intro e; injection e with h1' _; injection h1' with _ h2'; exact hf2_ne h2')
          have e3 : decide (S @@ f2 @@ (S @@ SINK) @@ k1 = TAGH) = false := decide_eq_false (by intro e; cases e)
          simp only [hasPrefix, e0, e1, e2, e3, Bool.false_or]
        have hb2 : hasPrefix (S @@ f2 @@ (S @@ SINK) @@ k1) (S @@ TAGH) = false := by
          have e0 : decide (S = S @@ TAGH) = false := by decide
          have e1 : decide (S @@ f2 = S @@ TAGH) = false := decide_eq_false (by intro e; injection e with _ h'; exact hf2 h')
          have e2 : decide (S @@ f2 @@ (S @@ SINK) = S @@ TAGH) = false := decide_eq_false (by intro e; cases e)
          have e3 : decide (S @@ f2 @@ (S @@ SINK) @@ k1 = S @@ TAGH) = false := decide_eq_false (by intro e; cases e)
          simp only [hasPrefix, e0, e1, e2, e3, Bool.false_or]
        let hd0 := S @@ f2 @@ (S @@ SINK) @@ k1
        let xs0 := (S @@ S @@ S @@ (S @@ SINK)) :: d :: extra
        have hp := hstep_app xs0 hd0 rfl hb1 hb2
        have hp1 : hasPrefix (applySpine hd0 xs0) TAGH = false := hp.1
        have hp2 : hasPrefix (applySpine hd0 xs0) (S @@ TAGH) = false := hp.2
        change rawTagObs (applySpine hd0 xs0) ≠ TagObs.HALT
        by_cases b1 : hasPrefix (applySpine hd0 xs0) TAG1 = true <;>
          by_cases b0 : hasPrefix (applySpine hd0 xs0) TAG0 = true <;>
          simp [rawTagObs, hp1, hp2, b1, b0]
      have h2_3 := emitsHalt_advance_loStep s3 hnot3 h2_2
      exact emitsHalt_of_stepStar hs1 (hf k1 d1 extra1 h2_3)

theorem Iv_ne_SSINK : I_v ≠ S @@ (S @@ SINK) := by
  rcases mkLam1_is_val B0 with ⟨v, hv⟩
  intro e
  simp only [I_v, hv, val] at e
  injection e with h1 _
  cases h1

theorem lowerTagSBCI_ne_SSINK : forall (t : TagSBCI),
    lowerTagSBCI t ≠ S @@ (S @@ SINK)
  | .S => by decide
  | .I => Iv_ne_SSINK
  | .B => by decide
  | .C => by decide
  | .TAG0 => by decide
  | .TAG1 => by decide
  | .TAGH => by decide
  | .EMIT0 => by decide
  | .EMIT1 => by decide
  | .var _ => Iv_ne_SSINK
  | .app _ _ => by intro e; simp [lowerTagSBCI, appV] at e

theorem CPSPreservesHalt.appL_tag {f1 : STerm} {f2 : TagSBCI} (a : STerm)
    (hf : CPSPreservesHalt f1 (lowerTagSBCI f2)) :
    CPSPreservesHalt (f1 @~ a) (lowerTagSBCI f2 @~ a) :=
  CPSPreservesHalt.appL a (lowerTagSBCI_ne_SSINK f2) hf


/-! ## Step 3c: `TAG0` / `TAG1` Normal-Form Wrapper Halting Preservation -/

/-! ## Step 3c: `EMIT0` / `EMIT1` Bit-Emission Wrapper Unrolling -/

def toSym5Pure : STerm -> SymTerm5
  | STerm.S => .S
  | f @@ a => .app (toSym5Pure f) (toSym5Pure a)

theorem evalSym5_toSym5Pure (vf vg vx k d : STerm) : forall (t : STerm),
    evalSym5 vf vg vx k d (toSym5Pure t) = t
  | STerm.S => rfl
  | f @@ a => by simp [toSym5Pure, evalSym5, evalSym5_toSym5Pure vf vg vx k d f, evalSym5_toSym5Pure vf vg vx k d a]

def sym5_emit0_term : SymTerm5 := .app (.app (sym5AppV (toSym5Pure (emitBitCombinator false)) .varX) .varK) .varD
def sym5_emit1_term : SymTerm5 := .app (.app (sym5AppV (toSym5Pure (emitBitCombinator true)) .varX) .varK) .varD

theorem emit0_safeIter_32_isSome : (sym5SafeIter 32 sym5_emit0_term).isSome = true := by decide
theorem emit1_safeIter_32_isSome : (sym5SafeIter 32 sym5_emit1_term).isSome = true := by decide

theorem emit0_cps_unroll (x k d : STerm) (extra : List STerm) :
    exists u, sym5SafeIter 32 sym5_emit0_term = some u ∧
      StepStar (applySpine ((emitBitCombinator false @~ x) @@ k @@ d) extra)
               (applySpine (evalSym5 S S x k d u) extra) := by
  cases h : sym5SafeIter 32 sym5_emit0_term with
  | none =>
    have hs := emit0_safeIter_32_isSome
    rw [h] at hs
    cases hs
  | some u =>
    refine Exists.intro u (And.intro rfl ?_)
    have hstep := applySpine_evalSym5_safeIter S S x k d 32 sym5_emit0_term u extra h
    simp only [sym5_emit0_term, sym5AppV, evalSym5, evalSym5_toSym5Pure, evalSym5_toSym5_closed, appV, kApply, SINK, B0] at hstep
    exact hstep

theorem emit1_cps_unroll (x k d : STerm) (extra : List STerm) :
    exists u, sym5SafeIter 32 sym5_emit1_term = some u ∧
      StepStar (applySpine ((emitBitCombinator true @~ x) @@ k @@ d) extra)
               (applySpine (evalSym5 S S x k d u) extra) := by
  cases h : sym5SafeIter 32 sym5_emit1_term with
  | none =>
    have hs := emit1_safeIter_32_isSome
    rw [h] at hs
    cases hs
  | some u =>
    refine Exists.intro u (And.intro rfl ?_)
    have hstep := applySpine_evalSym5_safeIter S S x k d 32 sym5_emit1_term u extra h
    simp only [sym5_emit1_term, sym5AppV, evalSym5, evalSym5_toSym5Pure, evalSym5_toSym5_closed, appV, kApply, SINK, B0] at hstep
    exact hstep

def hasTagHLeftSym5 : SymTerm5 -> Bool
  | .TAGH => true
  | .app f _ => hasTagHLeftSym5 f
  | _ => false

theorem hasPrefix_TAGH_of_hasTagHLeftSym5 (vf vg vx k d : STerm) : forall (s : SymTerm5),
    hasTagHLeftSym5 s = true -> hasPrefix (evalSym5 vf vg vx k d s) TAGH = true
  | .TAGH, _ => by simp [evalSym5, hasPrefix, TAGH]
  | .app f a, h => by
    simp only [hasTagHLeftSym5] at h
    have ih := hasPrefix_TAGH_of_hasTagHLeftSym5 vf vg vx k d f h
    rw [evalSym5, hasPrefix.eq_def]; dsimp only
    rw [ih, Bool.or_true]

def sym5_emit0_halt_term : SymTerm5 := .app (.app (sym5AppV (toSym5Pure (emitBitCombinator false)) (toSym5 emitHaltV)) .varK) .varD
def sym5_emit1_halt_term : SymTerm5 := .app (.app (sym5AppV (toSym5Pure (emitBitCombinator true)) (toSym5 emitHaltV)) .varK) .varD

theorem emit0_halt_40_cert :
    (match sym5SafeIter 40 sym5_emit0_halt_term with | some u => hasTagHLeftSym5 u | none => false) = true := by decide

theorem emit1_halt_40_cert :
    (match sym5SafeIter 40 sym5_emit1_halt_term with | some u => hasTagHLeftSym5 u | none => false) = true := by decide

theorem emit0_emitHaltV_emits_halt (k d : STerm) (extra : List STerm) :
    EmitsHalt (applySpine ((emitBitCombinator false @~ emitHaltV) @@ k @@ d) extra) := by
  cases h : sym5SafeIter 40 sym5_emit0_halt_term with
  | none =>
    have hc := emit0_halt_40_cert; rw [h] at hc; cases hc
  | some u =>
    have hc := emit0_halt_40_cert; rw [h] at hc
    have hstep := applySpine_evalSym5_safeIter S S S k d 40 sym5_emit0_halt_term u extra h
    simp only [sym5_emit0_halt_term, sym5AppV, evalSym5, evalSym5_toSym5Pure, evalSym5_toSym5_closed, appV, kApply, SINK, B0] at hstep
    refine Exists.intro (applySpine (evalSym5 S S S k d u) extra) (And.intro hstep ?_)
    exact rawTagObs_HALT_of_hasPrefix_TAGH (hasPrefix_TAGH_applySpine _ extra (hasPrefix_TAGH_of_hasTagHLeftSym5 S S S k d u hc))

theorem emit1_emitHaltV_emits_halt (k d : STerm) (extra : List STerm) :
    EmitsHalt (applySpine ((emitBitCombinator true @~ emitHaltV) @@ k @@ d) extra) := by
  cases h : sym5SafeIter 40 sym5_emit1_halt_term with
  | none =>
    have hc := emit1_halt_40_cert; rw [h] at hc; cases hc
  | some u =>
    have hc := emit1_halt_40_cert; rw [h] at hc
    have hstep := applySpine_evalSym5_safeIter S S S k d 40 sym5_emit1_halt_term u extra h
    simp only [sym5_emit1_halt_term, sym5AppV, evalSym5, evalSym5_toSym5Pure, evalSym5_toSym5_closed, appV, kApply, SINK, B0] at hstep
    refine Exists.intro (applySpine (evalSym5 S S S k d u) extra) (And.intro hstep ?_)
    exact rawTagObs_HALT_of_hasPrefix_TAGH (hasPrefix_TAGH_applySpine _ extra (hasPrefix_TAGH_of_hasTagHLeftSym5 S S S k d u hc))

/-! ## Step 3c-2: Arbitrary-Context Halting for `TAGH` + `EMIT0`/`EMIT1` Wrappers -/

def EmitsHaltAllContexts (t : STerm) : Prop :=
  forall (k d : STerm) (extra : List STerm),
    EmitsHalt (applySpine (t @@ k @@ d) extra)

def sym5_tagh_app_term : SymTerm5 := .app (.app (sym5AppV (toSym5 emitHaltV) .varX) .varK) .varD

theorem tagh_app_11_cert :
    (match sym5SafeIter 11 sym5_tagh_app_term with | some u => hasTagHLeftSym5 u | none => false) = true := by decide

theorem emitsHaltAllContexts_tagh_app (x : STerm) :
    EmitsHaltAllContexts (emitHaltV @~ x) := by
  intro k d extra
  cases h : sym5SafeIter 11 sym5_tagh_app_term with
  | none =>
    have hc := tagh_app_11_cert; rw [h] at hc; cases hc
  | some u =>
    have hc := tagh_app_11_cert; rw [h] at hc
    have hstep := applySpine_evalSym5_safeIter S S x k d 11 sym5_tagh_app_term u extra h
    simp only [sym5_tagh_app_term, sym5AppV, evalSym5, evalSym5_toSym5_closed, appV, kApply, SINK, B0] at hstep
    refine Exists.intro (applySpine (evalSym5 S S x k d u) extra) (And.intro hstep ?_)
    exact rawTagObs_HALT_of_hasPrefix_TAGH (hasPrefix_TAGH_applySpine _ extra (hasPrefix_TAGH_of_hasTagHLeftSym5 S S x k d u hc))

theorem emitsHaltAllContexts_of_hasTagHLeft_app : forall (f a : TagSBCI),
    hasTagHLeft f = true -> EmitsHaltAllContexts (lowerTagSBCI (.app f a))
  | .TAGH, a, _ => emitsHaltAllContexts_tagh_app (lowerTagSBCI a)
  | .app f1 a1, a, h => by
    simp only [hasTagHLeft] at h
    intro k d extra
    have ih := emitsHaltAllContexts_of_hasTagHLeft_app f1 a1 h
    have hs := appV_app_applySpine_three_steps (lowerTagSBCI (.app f1 a1)) (lowerTagSBCI a) k (d :: extra)
    exact emitsHalt_of_stepStar hs (ih _ _ _)
def peelSym5 : SymTerm5 -> SymTerm5 × List SymTerm5
  | .app f a => let (h, xs) := peelSym5 f; (h, xs ++ [a])
  | t => (t, List.nil)

theorem applySpine_append_sterm (h : STerm) (xs ys : List STerm) :
    applySpine h (xs ++ ys) = applySpine (applySpine h xs) ys := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih => simp [applySpine, ih]

theorem evalSym5_peelSym5 (vf vg vx k d : STerm) : forall (s : SymTerm5),
    evalSym5 vf vg vx k d s =
      applySpine (evalSym5 vf vg vx k d (peelSym5 s).1) ((peelSym5 s).2.map (evalSym5 vf vg vx k d))
  | .S => rfl
  | .B0 => rfl
  | .SINK => rfl
  | .TAG0 => rfl
  | .TAG1 => rfl
  | .TAGH => rfl
  | .varF => rfl
  | .varG => rfl
  | .varX => rfl
  | .varK => rfl
  | .varD => rfl
  | .app f a => by
    simp only [peelSym5]
    have ih := evalSym5_peelSym5 vf vg vx k d f
    rcases hp : peelSym5 f with ⟨h, xs⟩
    rw [hp] at ih
    simp only [List.map_append, List.map_cons, List.map_nil, applySpine_append_sterm, applySpine]
    simp only [evalSym5, ih]

def checkSym5VarXSpine2 (u : SymTerm5) : Bool :=
  let p := peelSym5 u
  (p.1 == .varX) && (p.2.length >= 2)

theorem emit0_head_is_varX_spine2 :
    (match sym5SafeIter 32 sym5_emit0_term with | some u => checkSym5VarXSpine2 u | none => false) = true := by decide

theorem emit1_head_is_varX_spine2 :
    (match sym5SafeIter 32 sym5_emit1_term with | some u => checkSym5VarXSpine2 u | none => false) = true := by decide

theorem emitsHaltAllContexts_emit0 {x : STerm} (hx : EmitsHaltAllContexts x) :
    EmitsHaltAllContexts (emitBitCombinator false @~ x) := by
  intro k d extra
  rcases emit0_cps_unroll x k d extra with ⟨u, hu, hstep⟩
  have hc := emit0_head_is_varX_spine2
  rw [hu] at hc
  simp only [checkSym5VarXSpine2, Bool.and_eq_true, beq_iff_eq] at hc
  rcases hp : peelSym5 u with ⟨hd, args⟩
  rw [hp] at hc
  have hhd : hd = .varX := hc.1
  subst hhd
  cases args with
  | nil => simp at hc
  | cons ka args1 =>
    cases args1 with
    | nil => simp at hc
    | cons da restArgs =>
      rw [evalSym5_peelSym5 S S x k d u, hp] at hstep
      simp only [evalSym5, List.map_cons, applySpine, ← applySpine_append_sterm] at hstep
      exact emitsHalt_of_stepStar hstep (hx _ _ _)

theorem emitsHaltAllContexts_emit1 {x : STerm} (hx : EmitsHaltAllContexts x) :
    EmitsHaltAllContexts (emitBitCombinator true @~ x) := by
  intro k d extra
  rcases emit1_cps_unroll x k d extra with ⟨u, hu, hstep⟩
  have hc := emit1_head_is_varX_spine2
  rw [hu] at hc
  simp only [checkSym5VarXSpine2, Bool.and_eq_true, beq_iff_eq] at hc
  rcases hp : peelSym5 u with ⟨hd, args⟩
  rw [hp] at hc
  have hhd : hd = .varX := hc.1
  subst hhd
  cases args with
  | nil => simp at hc
  | cons ka args1 =>
    cases args1 with
    | nil => simp at hc
    | cons da restArgs =>
      rw [evalSym5_peelSym5 S S x k d u, hp] at hstep
      simp only [evalSym5, List.map_cons, applySpine, ← applySpine_append_sterm] at hstep
      exact emitsHalt_of_stepStar hstep (hx _ _ _)

theorem emitsHaltAllContexts_applyList_tag (more : List TagSBCI) {t : TagSBCI}
    (ht : EmitsHaltAllContexts (lowerTagSBCI t)) :
    EmitsHaltAllContexts (lowerTagSBCI (applyList t more)) := by
  induction more generalizing t with
  | nil => exact ht
  | cons m ms ih =>
    apply ih
    intro k d extra
    have hs := appV_app_applySpine_three_steps (lowerTagSBCI t) (lowerTagSBCI m) k (d :: extra)
    exact emitsHalt_of_stepStar hs (ht _ _ _)

/-! ## Step 3c-3: Structural `IsEmittedTagH` Adequacy -/

inductive IsEmittedTagH : TagSBCI -> Prop where
  | tagHApp {f a : TagSBCI} : hasTagHLeft f = true -> IsEmittedTagH (.app f a)
  | emit0 {rest : TagSBCI} (more : List TagSBCI) :
      IsEmittedTagH rest -> IsEmittedTagH (applyList (.app .EMIT0 rest) more)
  | emit1 {rest : TagSBCI} (more : List TagSBCI) :
      IsEmittedTagH rest -> IsEmittedTagH (applyList (.app .EMIT1 rest) more)

theorem emitsHaltAllContexts_of_isEmittedTagH {nf : TagSBCI} (h : IsEmittedTagH nf) :
    EmitsHaltAllContexts (lowerTagSBCI nf) := by
  induction h with
  | tagHApp hf => exact emitsHaltAllContexts_of_hasTagHLeft_app _ _ hf
  | emit0 more _ ih =>
    apply emitsHaltAllContexts_applyList_tag more
    exact emitsHaltAllContexts_emit0 ih
  | emit1 more _ ih =>
    apply emitsHaltAllContexts_applyList_tag more
    exact emitsHaltAllContexts_emit1 ih

theorem cbvHalt_of_isEmittedTagH {nf : TagSBCI} (h : IsEmittedTagH nf) :
    CBVHalt nf := by
  apply CBVHalt.step (u := .app .TAGH .S)
  · intro k d extra _
    exact emitsHaltAllContexts_of_isEmittedTagH h k d extra
  · exact CBVHalt.tagH rfl

/-! ## Step 3c-4: Canonical CPS Values (`IsCPSVal`) & Right-Congruence -/

def IsCPSVal (t : STerm) : Prop :=
  exists (v : STerm), forall (k d : STerm) (extra : List STerm),
    StepStar (applySpine (t @@ k @@ d) extra) (applySpine (val v @@ k @@ d) extra)

theorem isCPSVal_of_eq_val {t v : STerm} (h : t = val v) : IsCPSVal t :=
  Exists.intro v (fun _ _ _ => by rw [h]; exact StepStar.refl _)

theorem isCPSVal_lowerTagSBCI_prim : forall (t : TagSBCI),
    (forall f a, t ≠ .app f a) -> IsCPSVal (lowerTagSBCI t)
  | .S, _ => isCPSVal_of_eq_val rfl
  | .I, _ => isCPSVal_of_eq_val rfl
  | .B, _ => isCPSVal_of_eq_val rfl
  | .C, _ => isCPSVal_of_eq_val rfl
  | .TAG0, _ => isCPSVal_of_eq_val rfl
  | .TAG1, _ => isCPSVal_of_eq_val rfl
  | .TAGH, _ => isCPSVal_of_eq_val rfl
  | .EMIT0, _ => isCPSVal_of_eq_val rfl
  | .EMIT1, _ => isCPSVal_of_eq_val rfl
  | .var _, _ => isCPSVal_of_eq_val rfl
  | .app f a, h => False.elim (h f a rfl)

theorem val_app_two_steps_applySpine (v k : STerm) (extra : List STerm) :
    StepStar (applySpine (val v @@ k) extra)
      (applySpine (S @@ (S @@ (S @@ v) @@ S @@ k) @@ (k @@ (S @@ (S @@ v) @@ S @@ k))) extra) :=
  StepStar.tail (StepStar.tail (StepStar.refl _) (loStep_applySpine_some extra rfl rfl)) (loStep_applySpine_some extra rfl rfl)

/-! ## Step 3c-5: Logical Relation (`SimRel`) & Unconditional Halting Bridge -/

theorem tagIter_cbvHalt_of_steps : forall (k : Nat) (t nf : TagSBCI),
    tagIter k t = some nf ->
    (forall m u, m < k -> tagIter m t = some u ->
      forall v, tagStep u = some v -> CPSPreservesHalt (lowerTagSBCI u) (lowerTagSBCI v)) ->
    CBVHalt nf ->
    CBVHalt t
  | 0, t, nf, hiter, _, hhalt => by
    simp only [tagIter, Option.some.injEq] at hiter
    subst hiter
    exact hhalt
  | k + 1, t, nf, hiter, hsteps, hhalt => by
    simp only [tagIter] at hiter
    cases hs : tagStep t with
    | none => rw [hs] at hiter; cases hiter
    | some u =>
      rw [hs, Option.some_bind] at hiter
      apply CBVHalt.step (hsteps 0 t (Nat.zero_lt_succ k) rfl u hs)
      exact tagIter_cbvHalt_of_steps k u nf hiter
        (fun m w hm hw => hsteps (m + 1) w (Nat.succ_lt_succ hm) (by simp only [tagIter, hs, Option.some_bind]; exact hw))
        hhalt

theorem encodeCTS_halts_of_step_sound (k : Nat) (c : CTSConfig) (nf : TagSBCI)
    (hiter : tagIter k (encodeCfgUniversal c) = some nf)
    (hsteps : forall m u, m < k -> tagIter m (encodeCfgUniversal c) = some u ->
      forall v, tagStep u = some v -> CPSPreservesHalt (lowerTagSBCI u) (lowerTagSBCI v))
    (hhalt : IsEmittedTagH nf) :
    PureSReachesHalt (encodeCTS c) := by
  have hcbv := tagIter_cbvHalt_of_steps k (encodeCfgUniversal c) nf hiter hsteps (cbvHalt_of_isEmittedTagH hhalt)
  exact encodeCTS_halts_of_cbvHalt c hcbv

end SCombinator.LambdaI
