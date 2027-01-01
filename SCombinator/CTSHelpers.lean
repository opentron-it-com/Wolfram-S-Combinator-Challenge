import SCombinator.SpineSubst
import SCombinator.CTSDefs
import SCombinator.CTSCerts
import SCombinator.CTSCerts2

namespace SCombinator.LambdaI
open SCombinator

theorem tagIter_trans : ∀ {m n : Nat} {t u v : TagSBCI},
    tagIter m t = some u → tagIter n u = some v → tagIter (m + n) t = some v
  | 0, _, _, _, _, h1, h2 => by
    simp only [tagIter, Option.some.injEq] at h1
    simpa [h1] using h2
  | m + 1, n, t, u, v, h1, h2 => by
    simp only [tagIter] at h1
    cases hs : tagStep t with
    | none => rw [hs] at h1; cases h1
    | some w =>
      rw [hs] at h1
      simp only [Nat.succ_add, tagIter, hs, Option.bind_some]
      exact tagIter_trans h1 h2

theorem spineIter_trans : ∀ {m n : Nat} {t u v : TagSBCI},
    spineIter m t = some u → spineIter n u = some v → spineIter (m + n) t = some v
  | 0, _, _, _, _, h1, h2 => by
    simp only [spineIter, Option.some.injEq] at h1
    simpa [h1] using h2
  | m + 1, n, t, u, v, h1, h2 => by
    simp only [spineIter] at h1
    cases hs : spineStep t with
    | none => rw [hs] at h1; cases h1
    | some w =>
      rw [hs] at h1
      simp only [Nat.succ_add, spineIter, hs, Option.bind_some]
      exact spineIter_trans h1 h2

theorem spine_to_tag (σ : Nat → TagSBCI) {n : Nat} {s s1 : TagSBCI}
    (h : spineIter n s = some s1) :
    tagIter n (substTag σ s) = some (substTag σ s1) :=
  tagIter_of_spineIter (spineIter_subst σ h)

theorem tagIter_emit0 : ∀ {k : Nat} {t u : TagSBCI},
    tagIter k t = some u → tagIter k (.app .EMIT0 t) = some (.app .EMIT0 u)
  | 0, t, u, h => by simp only [tagIter, Option.some.injEq] at h; simp [tagIter, h]
  | k + 1, t, u, h => by
    simp only [tagIter] at h
    cases hs : tagStep t with
    | none => rw [hs] at h; cases h
    | some w =>
      rw [hs] at h
      simp only [tagIter, tagStep_emit0, hs, Option.map_some', Option.bind_some]
      exact tagIter_emit0 h

theorem tagIter_emit1 : ∀ {k : Nat} {t u : TagSBCI},
    tagIter k t = some u → tagIter k (.app .EMIT1 t) = some (.app .EMIT1 u)
  | 0, t, u, h => by simp only [tagIter, Option.some.injEq] at h; simp [tagIter, h]
  | k + 1, t, u, h => by
    simp only [tagIter] at h
    cases hs : tagStep t with
    | none => rw [hs] at h; cases h
    | some w =>
      rw [hs] at h
      simp only [tagIter, tagStep_emit1, hs, Option.map_some', Option.bind_some]
      exact tagIter_emit1 h

def wrapEmits : List Bool → TagSBCI → TagSBCI
  | [], t => t
  | b :: bs, t => .app (if b then .EMIT1 else .EMIT0) (wrapEmits bs t)

theorem tagIter_wrapEmits : ∀ (bs : List Bool) {k : Nat} {t u : TagSBCI},
    tagIter k t = some u → tagIter k (wrapEmits bs t) = some (wrapEmits bs u)
  | [], _, _, _, h => h
  | false :: bs, _, _, _, h => tagIter_emit0 (tagIter_wrapEmits bs h)
  | true :: bs, _, _, _, h => tagIter_emit1 (tagIter_wrapEmits bs h)

theorem substTag_of_noVar (σ : Nat → TagSBCI) : ∀ {t : TagSBCI},
    noVar t = true → substTag σ t = t
  | .var _, h => by simp [noVar] at h
  | .app f a, h => by
    simp only [noVar, Bool.and_eq_true] at h
    simp [substTag, substTag_of_noVar σ h.1, substTag_of_noVar σ h.2]

  | .S, _ | .B, _ | .C, _ | .I, _ | .TAG0, _ | .TAG1, _ | .TAGH, _ | .EMIT0, _ | .EMIT1, _ => rfl

theorem substTag_congr_vars {vs : List Nat} {σ₁ σ₂ : Nat → TagSBCI}
    (hσ : ∀ n, vs.contains n = true → σ₁ n = σ₂ n) : ∀ {t : TagSBCI},
    onlyVarsIn vs t = true → substTag σ₁ t = substTag σ₂ t
  | .var n, h => by simp only [onlyVarsIn] at h; exact hσ n h
  | .app f a, h => by
    simp only [onlyVarsIn, Bool.and_eq_true] at h
    simp [substTag, substTag_congr_vars hσ h.1, substTag_congr_vars hσ h.2]

  | .S, _ | .B, _ | .C, _ | .I, _ | .TAG0, _ | .TAG1, _ | .TAGH, _ | .EMIT0, _ | .EMIT1, _ => rfl

theorem sv2_eq_substTag (v : Nat) (e : TagSBCI) : ∀ (t : TagSBCI),
    sv2 v e t = substTag (fun n => if n == v then e else .var n) t
  | .var n => by simp [sv2, substTag]
  | .app f a => by simp [sv2, substTag, sv2_eq_substTag v e f, sv2_eq_substTag v e a]

  | .S | .B | .C | .I | .TAG0 | .TAG1 | .TAGH | .EMIT0 | .EMIT1 => rfl

theorem substTag_comp (σ₁ σ₂ : Nat → TagSBCI) : ∀ (t : TagSBCI),
    substTag σ₁ (substTag σ₂ t) = substTag (fun n => substTag σ₁ (σ₂ n)) t
  | .var _ => rfl
  | .app f a => by simp [substTag, substTag_comp σ₁ σ₂ f, substTag_comp σ₁ σ₂ a]

  | .S | .B | .C | .I | .TAG0 | .TAG1 | .TAGH | .EMIT0 | .EMIT1 => rfl

theorem noVar_encodeDataTag : ∀ (xs : List Bool), noVar (encodeDataTag xs) = true
  | [] => noVar_nilData
  | b :: bs => by
    simp [encodeDataTag_cons, noVar, noVar_consLN, noVar_pairN, noVar_encodeDataTag bs]
    cases b <;> decide

theorem noVar_encodeRulesTag : ∀ (rs : List (List Bool)), noVar (encodeRulesTag rs) = true
  | [] => noVar_nilData
  | r :: rs => by
    simp [encodeRulesTag_cons, noVar, noVar_consLN, noVar_encodeDataTag r, noVar_encodeRulesTag rs]

def mkDataItem (b : Bool) : TagSBCI :=
  .app (.app (compileNamed pairN) (if b then .EMIT1 else .EMIT0)) (if b then compileNamed sel1N else compileNamed sel0N)

theorem noVar_mkDataItem (b : Bool) : noVar (mkDataItem b) = true := by
  simp [mkDataItem, noVar, noVar_pairN]
  cases b <;> decide

theorem spineStep_appL {a a' b : TagSBCI} (h : spineStep a = some a') :
    spineStep (.app a b) = some (.app a' b) := by
  cases a with

  | S | B | C | I | TAG0 | TAG1 | TAGH | EMIT0 | EMIT1 | var _ =>
    simp [spineStep] at h
  | app f x =>
    cases f with
    | I =>
      simp only [spineStep] at h ⊢
      cases h
      rfl

    | S | B | C | TAG0 | TAG1 | TAGH | EMIT0 | EMIT1 | var _ =>
      simp [spineStep] at h
    | app f1 f2 =>
      cases f1 with

      | B | C =>
        simp [spineStep] at h
      | I =>
        simp [spineStep] at h ⊢
        rw [h]

      | S | TAG0 | TAG1 | TAGH | EMIT0 | EMIT1 | var _ =>
        simp [spineStep] at h
      | app f1a f1b =>
        cases f1a with
        | S =>
          simp only [spineStep] at h ⊢
          cases h
          rfl

        | I | B | C =>
          simp [spineStep] at h ⊢
          rw [h]

        | TAG0 | TAG1 | TAGH | EMIT0 | EMIT1 | var _ =>
          simp [spineStep] at h
        | app u v =>
          simp [spineStep] at h ⊢
          rw [h]

theorem spineIter_appL {k : Nat} {a a' : TagSBCI} (b : TagSBCI)
    (h : spineIter k a = some a') :
    spineIter k (.app a b) = some (.app a' b) := by
  induction k generalizing a with
  | zero =>
    simp [spineIter] at h ⊢
    exact h
  | succ k ih =>
    simp only [spineIter] at h ⊢
    cases hs : spineStep a with
    | none =>
      rw [hs] at h
      simp at h
    | some a1 =>
      rw [hs] at h
      rw [spineStep_appL hs]
      exact ih h

theorem tagIter_appR {k : Nat} {a b b' : TagSBCI}
    (ha_app : ∀ x, tagStep (.app a x) = Option.map (.app a) (tagStep x))
    (hb : tagIter k b = some b') :
    tagIter k (.app a b) = some (.app a b') := by
  induction k generalizing b with
  | zero =>
    simp [tagIter] at hb ⊢
    exact hb
  | succ k ih =>
    simp only [tagIter] at hb ⊢
    cases hsb : tagStep b with
    | none =>
      rw [hsb] at hb
      simp at hb
    | some b1 =>
      rw [hsb] at hb
      rw [ha_app b, hsb]
      simp only [Option.map]
      exact ih hb

theorem tagStep_onNilDVal_app (x : TagSBCI) :
    tagStep (.app onNilDVal x) = Option.map (.app onNilDVal) (tagStep x) := by
  have h1 : ∀ y, tagStep y = none →
      tagStep (.app (.app .C y) x) = Option.map (.app (.app .C y)) (tagStep x) := by
    intro y hy
    simp [tagStep, spineStep, hasTagHLeft, hy]
  exact h1 _ onNilD_nf

theorem tagStep_onNilDVal_app_nf {x : TagSBCI} (hx : tagStep x = none) :
    tagStep (.app onNilDVal x) = none := by
  rw [tagStep_onNilDVal_app, hx]
  rfl

def applyNilD : Nat → TagSBCI → TagSBCI
  | 0, t => t
  | n + 1, t => .app (applyNilD n t) onNilDVal

theorem applyNilD_app_inside (n : Nat) (t : TagSBCI) :
    applyNilD n (.app t onNilDVal) = applyNilD (n + 1) t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [applyNilD]
    rw [ih]
    rfl

theorem spineIter_applyNilD (n : Nat) {k : Nat} {a a' : TagSBCI}
    (h : spineIter k a = some a') :
    spineIter k (applyNilD n a) = some (applyNilD n a') := by
  induction n with
  | zero => exact h
  | succ n ih => exact spineIter_appL onNilDVal ih

theorem hasTagHLeft_applyNilD_tagh (n : Nat) :
    hasTagHLeft (applyNilD (n + 1) .TAGH) = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih
theorem tagStep_app3_tagh {a b c d : TagSBCI}
    (htagh : hasTagHLeft a = true)
    (h1 : tagStep ((a.app b).app c) = none)
    (hd : tagStep d = none) :
    tagStep (((a.app b).app c).app d) = none := by
  cases a with
  | TAGH =>
    simp [tagStep, hasTagHLeft, hd] at h1 ⊢
    rw [h1]

  | S | B | C | I | TAG0 | TAG1 | EMIT0 | EMIT1 | var _ =>
    simp [hasTagHLeft] at htagh
  | app u v =>
    simp [tagStep, htagh, h1, hd]

theorem tagStep_applyNilD_tagh (n : Nat) :
    tagStep (applyNilD (n + 1) .TAGH) = none := by
  induction n with
  | zero =>
    simp [applyNilD, tagStep, hasTagHLeft, onNilD_nf]
  | succ n ih =>
    cases n with
    | zero =>
      simp [applyNilD, tagStep, hasTagHLeft, onNilD_nf]
    | succ m =>
      exact tagStep_app3_tagh (hasTagHLeft_applyNilD_tagh m) ih onNilD_nf
theorem onNilD_applyNilD_reduces (n : Nat) (x : TagSBCI) :
    ∃ k, spineIter k (applyNilD (n + 1) (.app onNilDVal x)) = some (.app onNilDVal x) := by
  let τ : Nat → TagSBCI := fun m => if m = 11 then x else onNilDVal
  have hstep2 : spineIter 2 (.app (.app onNilDVal x) onNilDVal) = some (.app onNilDVal x) := by
    have hsub := spineIter_subst τ spine_nilD_2
    simpa [substTag, τ] using hsub
  induction n with
  | zero =>
    exact ⟨2, hstep2⟩
  | succ n ih =>
    rcases ih with ⟨k, hk⟩
    have hfirst : spineIter 2 (applyNilD (n + 2) (.app onNilDVal x)) =
        some (applyNilD (n + 1) (.app onNilDVal x)) := by
      rw [← applyNilD_app_inside (n + 1)]
      exact spineIter_applyNilD (n + 1) hstep2
    exact ⟨2 + k, spineIter_trans hfirst hk⟩

theorem hasTagHLeft_applyNilD_app_tagh (v : TagSBCI) (n : Nat) :
    hasTagHLeft (applyNilD n (.app .TAGH v)) = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

def isSafeHead : TagSBCI -> Bool | .I => false | .app (.app .B _) _ => false | .app (.app .C _) _ => false | .app (.app .S _) _ => false | _ => true
def isNotBCS : TagSBCI -> Bool | .B | .C | .S => false | _ => true
def isCApp : TagSBCI -> Bool | .app .C _ => true | _ => false
theorem isSafeHead_onNilDVal : isSafeHead onNilDVal = true := by decide
theorem onNilDVal_isCApp : isCApp onNilDVal = true := by decide
theorem isSafeHead_app2 {f : TagSBCI} (hf : isNotBCS f = true) (y z : TagSBCI) : isSafeHead (.app (.app f y) z) = true := by cases f <;> simp [isNotBCS] at hf <;> simp [isSafeHead]
theorem isSafeHead_app3 (f y z w : TagSBCI) : isSafeHead (.app (.app (.app f y) z) w) = true := by cases f <;> simp [isSafeHead]
theorem isSafeHead_not_redex {f : TagSBCI} (hf : isSafeHead f = true) : Ne f .I /\ (forall u v, Ne f (.app (.app .B u) v)) /\ (forall u v, Ne f (.app (.app .C u) v)) /\ (forall u v, Ne f (.app (.app .S u) v)) := by constructor; { intro h; subst h; cases hf }; constructor; { intro u v h; subst h; cases hf }; constructor; { intro u v h; subst h; cases hf }; { intro u v h; subst h; cases hf }

theorem onNilDVal_app_not_IBS (y : TagSBCI) :
    Ne (TagSBCI.app onNilDVal y) .I ∧
    (∀ u v, Ne (TagSBCI.app onNilDVal y) (.app (.app .B u) v)) ∧
    (∀ u v, Ne (TagSBCI.app onNilDVal y) (.app (.app .S u) v)) := by
  have h := onNilDVal_isCApp
  cases h0 : onNilDVal with
  | app f1 f2 =>
    rw [h0] at h
    cases f1 <;> simp [isCApp] at h <;> simp
  | _ =>
    rw [h0] at h
    cases h

theorem tagStep_app_not_redex_none {f : TagSBCI}
    (hI : Ne f .I)
    (hB : ∀ u v, Ne f (.app (.app .B u) v))
    (hC : ∀ u v, Ne f (.app (.app .C u) v))
    (hS : ∀ u v, Ne f (.app (.app .S u) v))
    (hf : tagStep f = none) (y : TagSBCI) :
    tagStep (.app f y) = Option.map (.app f) (tagStep y) := by
  cases f with
  | I => exact absurd rfl hI
  | app g1 g2 => cases g1 with
    | app h1 h2 => cases h1 with
      | B => exact absurd rfl (hB h2 g2)
      | C => exact absurd rfl (hC h2 g2)
      | S => exact absurd rfl (hS h2 g2)
      | I => dsimp only [tagStep] at hf ⊢; cases hf
      | _ => dsimp only [tagStep] at hf ⊢; rw [hf]
    | I => dsimp only [tagStep] at hf ⊢; cases hf
    | _ => dsimp only [tagStep] at hf ⊢; rw [hf]
  | _ => dsimp only [tagStep] at hf ⊢

theorem tagStep_safeHead_app {f : TagSBCI} (hf : isSafeHead f = true) (hft : tagStep f = none) (y : TagSBCI) :
    tagStep (.app f y) = Option.map (.app f) (tagStep y) := by
  have hnr := isSafeHead_not_redex hf
  exact tagStep_app_not_redex_none hnr.1 hnr.2.1 hnr.2.2.1 hnr.2.2.2 hft y

theorem tagStep_safeHead_app_nf {f y : TagSBCI} (hf : isSafeHead f = true) (hft : tagStep f = none) (hyt : tagStep y = none) :
    tagStep (.app f y) = none := by
  rw [tagStep_safeHead_app hf hft y, hyt]
  rfl

theorem tagStep_CI_app (x : TagSBCI) :
    tagStep (.app (.app .C .I) x) = Option.map (.app (.app .C .I)) (tagStep x) := by
  simp [tagStep, spineStep, hasTagHLeft]

theorem tagStep_CI_app_nf {x : TagSBCI} (hx : tagStep x = none) :
    tagStep (.app (.app .C .I) x) = none := by
  rw [tagStep_CI_app, hx]
  rfl

theorem tagStep_B_preserves {u v w : TagSBCI} (h : tagStep (.app (.app .B u) v) = some w) :
    ∃ u' v', w = .app (.app .B u') v' := by
  simp [tagStep] at h
  cases hu : tagStep u with
  | some u1 => rw [hu] at h; simp at h; exact ⟨u1, v, h.symm⟩
  | none =>
    rw [hu] at h
    cases hv : tagStep v with
    | none => rw [hv] at h; cases h
    | some v1 => rw [hv] at h; simp at h; exact ⟨u, v1, h.symm⟩

theorem tagStep_C_preserves {u v w : TagSBCI} (h : tagStep (.app (.app .C u) v) = some w) :
    ∃ u' v', w = .app (.app .C u') v' := by
  simp [tagStep] at h
  cases hu : tagStep u with
  | some u1 => rw [hu] at h; simp at h; exact ⟨u1, v, h.symm⟩
  | none =>
    rw [hu] at h
    cases hv : tagStep v with
    | none => rw [hv] at h; cases h
    | some v1 => rw [hv] at h; simp at h; exact ⟨u, v1, h.symm⟩

theorem tagStep_S_preserves {u v w : TagSBCI} (h : tagStep (.app (.app .S u) v) = some w) :
    ∃ u' v', w = .app (.app .S u') v' := by
  simp [tagStep] at h
  cases hu : tagStep u with
  | some u1 => rw [hu] at h; simp at h; exact ⟨u1, v, h.symm⟩
  | none =>
    rw [hu] at h
    cases hv : tagStep v with
    | none => rw [hv] at h; cases h
    | some v1 => rw [hv] at h; simp at h; exact ⟨u, v1, h.symm⟩

theorem tagIter_B_preserves : ∀ {k : Nat} {u v a' : TagSBCI},
    tagIter k (.app (.app .B u) v) = some a' → ∃ u' v', a' = .app (.app .B u') v'
  | 0, u, v, _, h => by simp [tagIter] at h; exact ⟨u, v, h.symm⟩
  | k + 1, u, v, a', h => by
    simp only [tagIter] at h
    cases hs : tagStep (.app (.app .B u) v) with
    | none => rw [hs] at h; cases h
    | some w =>
      rw [hs] at h
      rcases tagStep_B_preserves hs with ⟨u1, v1, rfl⟩
      exact tagIter_B_preserves h

theorem tagIter_C_preserves : ∀ {k : Nat} {u v a' : TagSBCI},
    tagIter k (.app (.app .C u) v) = some a' → ∃ u' v', a' = .app (.app .C u') v'
  | 0, u, v, _, h => by simp [tagIter] at h; exact ⟨u, v, h.symm⟩
  | k + 1, u, v, a', h => by
    simp only [tagIter] at h
    cases hs : tagStep (.app (.app .C u) v) with
    | none => rw [hs] at h; cases h
    | some w =>
      rw [hs] at h
      rcases tagStep_C_preserves hs with ⟨u1, v1, rfl⟩
      exact tagIter_C_preserves h

theorem tagIter_S_preserves : ∀ {k : Nat} {u v a' : TagSBCI},
    tagIter k (.app (.app .S u) v) = some a' → ∃ u' v', a' = .app (.app .S u') v'
  | 0, u, v, _, h => by simp [tagIter] at h; exact ⟨u, v, h.symm⟩
  | k + 1, u, v, a', h => by
    simp only [tagIter] at h
    cases hs : tagStep (.app (.app .S u) v) with
    | none => rw [hs] at h; cases h
    | some w =>
      rw [hs] at h
      rcases tagStep_S_preserves hs with ⟨u1, v1, rfl⟩
      exact tagIter_S_preserves h

theorem tagIter_appL_of_not_redex_target {k : Nat} {a a' : TagSBCI} (x : TagSBCI)
    (ha : tagIter k a = some a')
    (hnI : Ne a' .I)
    (hnB : ∀ u v, Ne a' (.app (.app .B u) v))
    (hnC : ∀ u v, Ne a' (.app (.app .C u) v))
    (hnS : ∀ u v, Ne a' (.app (.app .S u) v)) :
    tagIter k (.app a x) = some (.app a' x) := by
  induction k generalizing a with
  | zero => simp [tagIter] at ha ⊢; rw [ha]
  | succ k ih =>
    simp only [tagIter] at ha ⊢
    cases hs : tagStep a with
    | none => rw [hs] at ha; cases ha
    | some w =>
      rw [hs] at ha
      have haI : Ne a .I := by intro eq; rw [eq] at hs; simp [tagStep] at hs
      have haB : ∀ u v, Ne a (.app (.app .B u) v) := by
        intro u v eq; rw [eq] at hs
        rcases tagStep_B_preserves hs with ⟨u1, v1, rfl⟩
        rcases tagIter_B_preserves ha with ⟨u2, v2, rfl⟩
        exact hnB u2 v2 rfl
      have haC : ∀ u v, Ne a (.app (.app .C u) v) := by
        intro u v eq; rw [eq] at hs
        rcases tagStep_C_preserves hs with ⟨u1, v1, rfl⟩
        rcases tagIter_C_preserves ha with ⟨u2, v2, rfl⟩
        exact hnC u2 v2 rfl
      have haS : ∀ u v, Ne a (.app (.app .S u) v) := by
        intro u v eq; rw [eq] at hs
        rcases tagStep_S_preserves hs with ⟨u1, v1, rfl⟩
        rcases tagIter_S_preserves ha with ⟨u2, v2, rfl⟩
        exact hnS u2 v2 rfl
      have hst' := tagStep_app_of_not_redex (a := x) haI haB haC haS hs
      rw [hst']
      simp only [Option.bind]
      exact ih ha

def isSafeAppHead : TagSBCI -> Bool
  | .I | .B | .C | .S => false
  | .app .B _ => false
  | .app .C _ => false
  | .app .S _ => false
  | .app (.app .B _) _ => false
  | .app (.app .C _) _ => false
  | .app (.app .S _) _ => false
  | _ => true

theorem isSafeHead_of_isSafeAppHead {f : TagSBCI} (hf : isSafeAppHead f = true) (y : TagSBCI) :
    isSafeHead (.app f y) = true := by
  cases f with
  | app f1 f2 => cases f1 <;> simp [isSafeAppHead] at hf ⊢ <;> simp [isSafeHead]
  | _ => simp [isSafeAppHead] at hf <;> simp [isSafeHead]

theorem isSafeAppHead_app {f : TagSBCI} (hf : isSafeAppHead f = true) (y : TagSBCI) :
    isSafeAppHead (.app f y) = true := by
  cases f with
  | app f1 f2 => cases f1 <;> simp [isSafeAppHead] at hf ⊢
  | _ => simp [isSafeAppHead] at hf ⊢

def IsGoodDataNF (nf : TagSBCI) : Prop :=
  tagStep nf = none ∧
  (hasTagHLeft nf = true ∨
   (∃ y, nf = .app onNilDVal y ∧ isSafeHead y = true) ∨
   (∃ y, nf = .app (.app .C .I) y ∧ isSafeHead y = true) ∨
   (∃ f y, nf = .app f y ∧ isSafeAppHead f = true))

def IsSafeGoodNF (nf : TagSBCI) : Prop :=
  tagStep nf = none ∧
  (hasTagHLeft nf = true ∨
   (∃ f y, nf = .app f y ∧ isSafeAppHead f = true))

def NormalizesAppSafe (x : TagSBCI) : Prop :=
  (∃ kx nfx, tagIter kx x = some nfx ∧ tagStep nfx = none) ∧
  (∀ y, tagStep y = none → isSafeHead y = true →
    ∃ k nf, tagIter k (.app x y) = some nf ∧ IsGoodDataNF nf)

theorem normalizesAppSafe_onNilDVal : NormalizesAppSafe onNilDVal := by
  refine ⟨⟨0, onNilDVal, rfl, onNilD_nf⟩, ?_⟩
  intro y hy hsy
  exact ⟨0, .app onNilDVal y, rfl, tagStep_safeHead_app_nf isSafeHead_onNilDVal onNilD_nf hy,
    Or.inr (Or.inl ⟨y, rfl, hsy⟩)⟩

theorem isSafeGoodNF_not_redex {nf : TagSBCI} (hnf : IsSafeGoodNF nf) :
    Ne nf .I ∧
    (∀ u v, Ne nf (.app (.app .B u) v)) ∧
    (∀ u v, Ne nf (.app (.app .C u) v)) ∧
    (∀ u v, Ne nf (.app (.app .S u) v)) := by
  rcases hnf with ⟨_, hh | ⟨f, y, rfl, hnb⟩⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; rw [h] at hh; simp [hasTagHLeft] at hh
    · intro u v h; rw [h] at hh; simp [hasTagHLeft] at hh
    · intro u v h; rw [h] at hh; simp [hasTagHLeft] at hh
    · intro u v h; rw [h] at hh; simp [hasTagHLeft] at hh
  · exact isSafeHead_not_redex (isSafeHead_of_isSafeAppHead hnb y)

theorem tagIter_appL_of_safeGoodNF {k : Nat} {a a' : TagSBCI} (x : TagSBCI)
    (ha : tagIter k a = some a') (ha' : IsSafeGoodNF a') :
    tagIter k (.app a x) = some (.app a' x) := by
  have hnr := isSafeGoodNF_not_redex ha'
  exact tagIter_appL_of_not_redex_target x ha hnr.1 hnr.2.1 hnr.2.2.1 hnr.2.2.2

theorem tagIter_appR_of_safeGoodNF {k : Nat} {a x x' : TagSBCI} (ha : IsSafeGoodNF a)
    (hx : tagIter k x = some x') :
    tagIter k (.app a x) = some (.app a x') := by
  apply tagIter_appR _ hx
  intro z
  rcases ha with ⟨hst, hh | ⟨f, y, rfl, hnb⟩⟩
  · cases a with
    | TAGH => simp [tagStep, spineStep, hasTagHLeft]
    | app u v =>
      have hnr := isSafeGoodNF_not_redex ⟨hst, Or.inl hh⟩
      exact tagStep_app_not_redex_none hnr.1 hnr.2.1 hnr.2.2.1 hnr.2.2.2 hst z
    | _ => simp [hasTagHLeft] at hh
  · exact tagStep_safeHead_app (isSafeHead_of_isSafeAppHead hnb y) hst z

theorem isGoodDataNF_applyNilD_tagh (n : Nat) :
    IsGoodDataNF (applyNilD (n + 1) .TAGH) :=
  ⟨tagStep_applyNilD_tagh n, Or.inl (hasTagHLeft_applyNilD_tagh n)⟩

theorem isGoodDataNF_app_safe {nf' x : TagSBCI} (hnf' : IsGoodDataNF nf')
    (hx : NormalizesAppSafe x) :
    ∃ k nf, tagIter k (.app nf' x) = some nf ∧ IsGoodDataNF nf := by
  rcases hnf' with ⟨hst', hh | ⟨y, rfl, hsy⟩ | ⟨y, rfl, hsy⟩ | ⟨f, y, rfl, hnb⟩⟩
  · rcases hx.1 with ⟨kx, nfx, hkx, hnfx⟩
    have ht_right : tagIter kx (.app nf' x) = some (.app nf' nfx) :=
      tagIter_appR_of_safeGoodNF ⟨hst', Or.inl hh⟩ hkx
    have hnr := isSafeGoodNF_not_redex ⟨hst', Or.inl hh⟩
    refine ⟨kx, .app nf' nfx, ht_right, ?_, Or.inl hh⟩
    rw [tagStep_app_not_redex_none hnr.1 hnr.2.1 hnr.2.2.1 hnr.2.2.2 hst' nfx, hnfx]
    rfl
  · let τ : Nat → TagSBCI := fun m => if m = 11 then y else x
    have hsp : spineIter 2 (.app (.app onNilDVal y) x) = some (.app x y) := by
      simpa [substTag, τ] using spineIter_subst τ spine_nilD_2
    have hyt : tagStep y = none := by
      have h1 := tagStep_onNilDVal_app y
      rw [hst'] at h1
      cases hy0 : tagStep y with
      | none => rfl
      | some w => rw [hy0] at h1; cases h1
    rcases hx.2 y hyt hsy with ⟨k2, nf2, hk2, hnf2⟩
    exact ⟨2 + k2, nf2, tagIter_trans (tagIter_of_spineIter hsp) hk2, hnf2⟩
  · have hsp : spineIter 2 (.app (.app (.app .C .I) y) x) = some (.app x y) := by
      dsimp [spineIter, spineStep]
    have hyt : tagStep y = none := by
      simp [tagStep, spineStep, hasTagHLeft] at hst'
      exact hst'
    rcases hx.2 y hyt hsy with ⟨k2, nf2, hk2, hnf2⟩
    exact ⟨2 + k2, nf2, tagIter_trans (tagIter_of_spineIter hsp) hk2, hnf2⟩
  · rcases hx.1 with ⟨kx, nfx, hkx, hnfx⟩
    have hfy := isSafeHead_of_isSafeAppHead hnb y
    have ht_right : tagIter kx (.app (.app f y) x) = some (.app (.app f y) nfx) :=
      tagIter_appR (tagStep_safeHead_app hfy hst') hkx
    exact ⟨kx, .app (.app f y) nfx, ht_right,
      tagStep_safeHead_app_nf hfy hst' hnfx,
      Or.inr (Or.inr (Or.inr ⟨.app f y, nfx, rfl, isSafeAppHead_app hnb y⟩))⟩

theorem isGoodDataNF_applyNilD_step : ∀ (n : Nat) {nf : TagSBCI},
    IsGoodDataNF nf → ∃ k nf2, tagIter k (applyNilD n nf) = some nf2 ∧ IsGoodDataNF nf2
  | 0, nf, hnf => ⟨0, nf, rfl, hnf⟩
  | n + 1, nf, hnf => by
    rcases hnf with ⟨hst, hh | ⟨y, rfl, hsy⟩ | ⟨y, rfl, hsy⟩ | ⟨f, y, rfl, hnb⟩⟩
    · have hnr := isSafeGoodNF_not_redex ⟨hst, Or.inl hh⟩
      have hst' : tagStep (.app nf onNilDVal) = none := by
        rw [tagStep_app_not_redex_none hnr.1 hnr.2.1 hnr.2.2.1 hnr.2.2.2 hst onNilDVal, onNilD_nf]
        rfl
      rw [← applyNilD_app_inside n]
      exact isGoodDataNF_applyNilD_step n ⟨hst', Or.inl hh⟩
    · rcases onNilD_applyNilD_reduces n y with ⟨kd, hkd⟩
      exact ⟨kd, .app onNilDVal y, tagIter_of_spineIter hkd, hst, Or.inr (Or.inl ⟨y, rfl, hsy⟩)⟩
    · have hsp : spineIter 2 (.app (.app (.app .C .I) y) onNilDVal) = some (.app onNilDVal y) := by
        dsimp [spineIter, spineStep]
      have hspN : spineIter 2 (applyNilD (n + 1) (.app (.app .C .I) y)) =
          some (applyNilD n (.app onNilDVal y)) := by
        rw [← applyNilD_app_inside n]
        exact spineIter_applyNilD n hsp
      have hyt : tagStep y = none := by
        simp [tagStep, spineStep, hasTagHLeft] at hst
        exact hst
      have hnf_nil : IsGoodDataNF (.app onNilDVal y) :=
        ⟨tagStep_onNilDVal_app_nf hyt, Or.inr (Or.inl ⟨y, rfl, hsy⟩)⟩
      rcases isGoodDataNF_applyNilD_step n hnf_nil with ⟨k2, nf2, hk2, hnf2⟩
      exact ⟨2 + k2, nf2, tagIter_trans (tagIter_of_spineIter hspN) hk2, hnf2⟩
    · have hfy := isSafeHead_of_isSafeAppHead hnb y
      have hst' : tagStep (.app (.app f y) onNilDVal) = none :=
        tagStep_safeHead_app_nf hfy hst onNilD_nf
      rw [← applyNilD_app_inside n]
      exact isGoodDataNF_applyNilD_step n
        ⟨hst', Or.inr (Or.inr (Or.inr ⟨.app f y, onNilDVal, rfl, isSafeAppHead_app hnb y⟩))⟩

theorem tagStep_C_nf_app {b : TagSBCI} (hb : tagStep b = none) (x : TagSBCI) :
    tagStep (.app (.app .C b) x) = Option.map (.app (.app .C b)) (tagStep x) := by
  simp [tagStep, spineStep, hasTagHLeft, hb]

theorem tagIter_C_arg1 : ∀ {k : Nat} {b b0 : TagSBCI},
    tagIter k b = some b0 → ∀ x : TagSBCI,
    tagIter k (.app (.app .C b) x) = some (.app (.app .C b0) x)
  | 0, b, b0, h, x => by simp [tagIter] at h ⊢; rw [h]
  | k + 1, b, b0, h, x => by
    simp only [tagIter] at h ⊢
    cases hs : tagStep b with
    | none => rw [hs] at h; cases h
    | some b1 =>
      rw [hs] at h
      have hst : tagStep (.app (.app .C b) x) = some (.app (.app .C b1) x) := by
        simp [tagStep, spineStep, hasTagHLeft, hs]
      rw [hst]
      simp only [Option.bind]
      exact tagIter_C_arg1 h x

theorem isSafeGoodNF_isSafeHead {nf : TagSBCI} (hnf : IsSafeGoodNF nf) :
    isSafeHead nf = true := by
  rcases hnf with ⟨_, hh | ⟨f, y, rfl, hnb⟩⟩
  · cases nf with
    | I => simp [hasTagHLeft] at hh
    | app a b =>
      cases a with
      | app c d => cases c <;> simp [hasTagHLeft] at hh <;> simp [isSafeHead]
      | _ => simp [isSafeHead]
    | _ => simp [isSafeHead]
  · exact isSafeHead_of_isSafeAppHead hnb y

theorem isSafeGoodNF_app_nf {nf y : TagSBCI} (hnf : IsSafeGoodNF nf) (hy : tagStep y = none) :
    IsSafeGoodNF (.app nf y) := by
  rcases hnf with ⟨hst, hh | ⟨f, z, rfl, hnb⟩⟩
  · have hnr := isSafeGoodNF_not_redex ⟨hst, Or.inl hh⟩
    refine ⟨?_, Or.inl hh⟩
    rw [tagStep_app_not_redex_none hnr.1 hnr.2.1 hnr.2.2.1 hnr.2.2.2 hst y, hy]
    rfl
  · have hfz := isSafeHead_of_isSafeAppHead hnb z
    exact ⟨tagStep_safeHead_app_nf hfz hst hy, Or.inr ⟨.app f z, y, rfl, isSafeAppHead_app hnb z⟩⟩

theorem isSafeGoodNF_applyNilD (m : Nat) {nf : TagSBCI} (hnf : IsSafeGoodNF nf) :
    IsSafeGoodNF (applyNilD m nf) := by
  induction m with
  | zero => exact hnf
  | succ m ihm => exact isSafeGoodNF_app_nf ihm onNilD_nf

theorem isSafeGoodNF_to_good {nf : TagSBCI} (hnf : IsSafeGoodNF nf) : IsGoodDataNF nf :=
  ⟨hnf.1, hnf.2.elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h)))⟩

def applyList : TagSBCI → List TagSBCI → TagSBCI
  | t, [] => t
  | t, x :: xs => applyList (.app t x) xs

theorem spineIter_applyList {k : Nat} {a a' : TagSBCI} (h : spineIter k a = some a') :
    ∀ xs, spineIter k (applyList a xs) = some (applyList a' xs)
  | [] => h
  | x :: xs => spineIter_applyList (spineIter_appL x h) xs

theorem isSafeGoodNF_applyList_nf : ∀ {nf : TagSBCI} {xs : List TagSBCI},
    IsSafeGoodNF nf → (∀ z ∈ xs, tagStep z = none) →
    ∃ k nf2, tagIter k (applyList nf xs) = some nf2 ∧ IsSafeGoodNF nf2
  | nf, [], hnf, _ => ⟨0, nf, rfl, hnf⟩
  | nf, x :: xs, hnf, hxs => by
    have hx : tagStep x = none := hxs x (List.mem_cons_self _ _)
    have hxs' : ∀ z ∈ xs, tagStep z = none := fun z hz => hxs z (List.mem_cons_of_mem _ hz)
    exact @isSafeGoodNF_applyList_nf (.app nf x) xs (isSafeGoodNF_app_nf hnf hx) hxs'

inductive InnerDataCont : TagSBCI → Prop where
  | tagh : InnerDataCont .TAGH
  | ci_nf {x g : TagSBCI} :
      tagStep x = none →
      InnerDataCont g → InnerDataCont (.app (.app (.app .C .I) x) g)

theorem innerDataCont_halts_all {g : TagSBCI} (hg : InnerDataCont g) :
    ∀ n xs, (∀ z ∈ xs, tagStep z = none) →
      ∃ k nf, tagIter k (applyNilD (n + 1) (applyList g xs)) = some nf ∧ IsSafeGoodNF nf := by
  induction hg with
  | tagh =>
    intro n xs hxs
    rcases @isSafeGoodNF_applyList_nf .TAGH xs ⟨by simp [tagStep, hasTagHLeft], Or.inl rfl⟩ hxs with ⟨k1, nf1, h1, hnf1⟩
    have h1N : tagIter k1 (applyNilD (n + 1) (applyList .TAGH xs)) = some (applyNilD (n + 1) nf1) := by
      induction (n + 1) with
      | zero => exact h1
      | succ m ihm => exact tagIter_appL_of_safeGoodNF onNilDVal ihm (isSafeGoodNF_applyNilD m hnf1)
    rcases @isSafeGoodNF_applyList_nf nf1 (List.replicate (n + 1) onNilDVal) hnf1
      (by intro z hz; simp at hz; subst hz; exact onNilD_nf) with ⟨k2, nf2, h2, hnf2⟩
    have hrep : ∀ m t, applyList t (List.replicate m onNilDVal) = applyNilD m t := by
      intro m; induction m with
      | zero => intro t; rfl
      | succ m ihm => intro t; simp [List.replicate, applyList, applyNilD, ihm, applyNilD_app_inside]
    rw [hrep] at h2
    exact ⟨k1 + k2, nf2, tagIter_trans h1N h2, hnf2⟩
  | @ci_nf x g' hx hg' ih =>
    intro n xs hxs
    have hstep2 : spineIter 2 (applyNilD (n + 1) (applyList (.app (.app (.app .C .I) x) g') xs)) =
        some (applyNilD (n + 1) (applyList g' (x :: xs))) := by
      cases xs with
      | nil =>
        have hsp : spineIter 2 (.app (.app (.app (.app .C .I) x) g') onNilDVal) =
            some (.app (.app g' x) onNilDVal) := by
          dsimp [spineIter, spineStep]
        have hspN := spineIter_applyNilD n hsp
        simpa [applyList, applyNilD_app_inside] using hspN
      | cons y ys =>
        have hsp : spineIter 2 (.app (.app (.app (.app .C .I) x) g') y) =
            some (.app (.app g' x) y) := by
          dsimp [spineIter, spineStep]
        simpa [applyList] using spineIter_applyNilD (n + 1) (spineIter_applyList hsp ys)
    have hxs' : ∀ z ∈ x :: xs, tagStep z = none := by
      intro z hz
      cases List.mem_cons.mp hz with
      | inl hzx => subst hzx; exact hx
      | inr hz1 => exact hxs z hz1
    rcases ih n (x :: xs) hxs' with ⟨k2, nf2, hk2, hnf2⟩
    exact ⟨2 + k2, nf2, tagIter_trans (tagIter_of_spineIter hstep2) hk2, hnf2⟩

def IsGoodDataNF2 (nf : TagSBCI) : Prop :=
  tagStep nf = none ∧
  (hasTagHLeft nf = true ∨
   (∃ y, nf = .app onNilDVal y) ∨
   (∃ f y, nf = .app f y ∧ isSafeAppHead f = true))

def IsGoodDataNF3 (nf : TagSBCI) : Prop :=
  IsGoodDataNF2 nf ∨ (tagStep nf = none ∧ ∃ y, nf = .app (.app .C .I) y)

theorem isGoodDataNF2_to_3 {nf : TagSBCI} (h : IsGoodDataNF2 nf) : IsGoodDataNF3 nf :=
  Or.inl h

def NormalizesAppAny (x : TagSBCI) : Prop :=
  (∃ kx nfx, tagIter kx x = some nfx ∧ tagStep nfx = none) ∧
  (∀ arg, tagStep arg = none → ∃ k nf, tagIter k (.app x arg) = some nf ∧ IsGoodDataNF2 nf)

theorem normalizesAppAny_onNilDVal : NormalizesAppAny onNilDVal :=
  ⟨⟨0, onNilDVal, rfl, onNilD_nf⟩, fun arg harg =>
    ⟨0, .app onNilDVal arg, rfl, tagStep_onNilDVal_app_nf harg, Or.inr (Or.inl ⟨arg, rfl⟩)⟩⟩

theorem isGoodDataNF2_app_any {nf' x : TagSBCI} (hnf' : IsGoodDataNF2 nf')
    (hx : NormalizesAppAny x) :
    ∃ k nf, tagIter k (.app nf' x) = some nf ∧ IsGoodDataNF2 nf := by
  rcases hx with ⟨⟨kx, nfx, hkx, hnfx⟩, happ⟩
  rcases hnf' with ⟨hst', hh | ⟨y, rfl⟩ | ⟨f, y, rfl, hnb⟩⟩
  · have ht_right : tagIter kx (.app nf' x) = some (.app nf' nfx) :=
      tagIter_appR_of_safeGoodNF ⟨hst', Or.inl hh⟩ hkx
    have hnr := isSafeGoodNF_not_redex ⟨hst', Or.inl hh⟩
    refine ⟨kx, .app nf' nfx, ht_right, ?_, Or.inl hh⟩
    rw [tagStep_app_not_redex_none hnr.1 hnr.2.1 hnr.2.2.1 hnr.2.2.2 hst' nfx, hnfx]
    rfl
  · let τ : Nat → TagSBCI := fun m => if m = 11 then y else x
    have hsp : spineIter 2 (.app (.app onNilDVal y) x) = some (.app x y) := by
      simpa [substTag, τ] using spineIter_subst τ spine_nilD_2
    have hyt : tagStep y = none := by
      have h1 := tagStep_onNilDVal_app y
      rw [hst'] at h1
      cases hy0 : tagStep y with
      | none => rfl
      | some w => rw [hy0] at h1; cases h1
    rcases happ y hyt with ⟨k2, nf2, hk2, hnf2⟩
    exact ⟨2 + k2, nf2, tagIter_trans (tagIter_of_spineIter hsp) hk2, hnf2⟩
  · have hfy := isSafeHead_of_isSafeAppHead hnb y
    have ht_right : tagIter kx (.app (.app f y) x) = some (.app (.app f y) nfx) :=
      tagIter_appR (tagStep_safeHead_app hfy hst') hkx
    exact ⟨kx, .app (.app f y) nfx, ht_right,
      tagStep_safeHead_app_nf hfy hst' hnfx,
      Or.inr (Or.inr ⟨.app f y, nfx, rfl, isSafeAppHead_app hnb y⟩)⟩

theorem isGoodDataNF2_applyNilD_step : ∀ (n : Nat) {nf : TagSBCI},
    IsGoodDataNF2 nf → ∃ k nf2, tagIter k (applyNilD n nf) = some nf2 ∧ IsGoodDataNF2 nf2
  | 0, nf, hnf => ⟨0, nf, rfl, hnf⟩
  | n + 1, nf, hnf => by
    rcases hnf with ⟨hst, hh | ⟨y, rfl⟩ | ⟨f, y, rfl, hnb⟩⟩
    · have hnr := isSafeGoodNF_not_redex ⟨hst, Or.inl hh⟩
      have hst' : tagStep (.app nf onNilDVal) = none := by
        rw [tagStep_app_not_redex_none hnr.1 hnr.2.1 hnr.2.2.1 hnr.2.2.2 hst onNilDVal, onNilD_nf]
        rfl
      rw [← applyNilD_app_inside n]
      exact isGoodDataNF2_applyNilD_step n ⟨hst', Or.inl hh⟩
    · rcases onNilD_applyNilD_reduces n y with ⟨kd, hkd⟩
      exact ⟨kd, .app onNilDVal y, tagIter_of_spineIter hkd, hst, Or.inr (Or.inl ⟨y, rfl⟩)⟩
    · have hfy := isSafeHead_of_isSafeAppHead hnb y
      have hst' : tagStep (.app (.app f y) onNilDVal) = none :=
        tagStep_safeHead_app_nf hfy hst onNilD_nf
      rw [← applyNilD_app_inside n]
      exact isGoodDataNF2_applyNilD_step n
        ⟨hst', Or.inr (Or.inr ⟨.app f y, onNilDVal, rfl, isSafeAppHead_app hnb y⟩)⟩

inductive GoodDataCont0 : TagSBCI → Prop where
  | inner {g : TagSBCI} : InnerDataCont g → GoodDataCont0 g
  | ci_b_nilD {g : TagSBCI} :
      GoodDataCont0 g → GoodDataCont0 (.app (.app (.app .C .I) onNilDVal) (.app (.app .B onNilDVal) g))
  | nilTpl (σ : Nat → TagSBCI) :
      σ 3 = onNilDVal →
      (∃ b b0 k0, σ 0 = .app .C b ∧ tagIter k0 b = some b0 ∧ tagStep b0 = none) →
      GoodDataCont0 (σ 6) →
      GoodDataCont0 (substTag σ gNilTplA)
  | rotNil (σ : Nat → TagSBCI) :
      σ 4 = .app .C .I →
      (∃ b b0 k0, σ 0 = .app .C b ∧ tagIter k0 b = some b0 ∧ tagStep b0 = none) →
      GoodDataCont0 (σ 3) →
      GoodDataCont0 (substTag σ gRotNilY)

inductive GoodDataCont : TagSBCI → Prop where
  | base {g : TagSBCI} : GoodDataCont0 g → GoodDataCont g
  | ci_head_const {x g : TagSBCI} :
      (∃ kx nfx, tagIter kx x = some nfx ∧ tagStep nfx = none) →
      (∀ arg, ∃ k nf, tagIter k (.app x arg) = some nf ∧ IsSafeGoodNF nf) →
      GoodDataCont0 g → GoodDataCont (.app (.app (.app .C .I) x) g)

theorem isSafeGoodNF_to_2 {nf : TagSBCI} (hnf : IsSafeGoodNF nf) : IsGoodDataNF2 nf :=
  ⟨hnf.1, hnf.2.elim Or.inl (fun h => Or.inr (Or.inr h))⟩

theorem goodDataCont0_halts_all {g : TagSBCI} (hg : GoodDataCont0 g) :
    ∀ n, ∃ k nf, tagIter k (applyNilD (n + 1) g) = some nf ∧ IsGoodDataNF3 nf := by
  induction hg with
  | inner hi =>
    intro n
    rcases innerDataCont_halts_all hi n [] (by simp) with ⟨k, nf, hk, hnf⟩
    exact ⟨k, nf, hk, Or.inl (isSafeGoodNF_to_2 hnf)⟩
  | @ci_b_nilD g' hg' ih =>
    intro n
    rcases ih 0 with ⟨k, nf, hk, hnf⟩
    have hsp : spineIter 2 (.app (.app (.app (.app .C .I) onNilDVal) (.app (.app .B onNilDVal) g')) onNilDVal) =
        some (.app (.app (.app (.app .B onNilDVal) g') onNilDVal) onNilDVal) := by
      dsimp [spineIter, spineStep]
    have hsp_b : spineIter 1 (.app (.app (.app .B onNilDVal) g') onNilDVal) =
        some (.app onNilDVal (.app g' onNilDVal)) := by
      dsimp [spineIter, spineStep]
    have hsp3 : spineIter 3 (.app (.app (.app (.app .C .I) onNilDVal) (.app (.app .B onNilDVal) g')) onNilDVal) =
        some (.app (.app onNilDVal (.app g' onNilDVal)) onNilDVal) :=
      spineIter_trans hsp (spineIter_appL onNilDVal hsp_b)
    have hspN : spineIter 3 (applyNilD (n + 1) (.app (.app (.app .C .I) onNilDVal) (.app (.app .B onNilDVal) g'))) =
        some (applyNilD (n + 1) (.app onNilDVal (.app g' onNilDVal))) := by
      rw [← applyNilD_app_inside n, ← applyNilD_app_inside n]
      exact spineIter_applyNilD n hsp3
    rcases onNilD_applyNilD_reduces n (.app g' onNilDVal) with ⟨kd, hkd⟩
    have ht_inner : tagIter k (.app onNilDVal (.app g' onNilDVal)) =
        some (.app onNilDVal nf) :=
      tagIter_appR tagStep_onNilDVal_app hk
    have hst_nf : tagStep nf = none := hnf.elim (fun h => h.1) (fun h => h.1)
    have hnf_res : IsGoodDataNF3 (.app onNilDVal nf) :=
      Or.inl ⟨tagStep_onNilDVal_app_nf hst_nf, Or.inr (Or.inl ⟨nf, rfl⟩)⟩
    exact ⟨3 + (kd + k), .app onNilDVal nf,
      tagIter_trans (tagIter_of_spineIter hspN) (tagIter_trans (tagIter_of_spineIter hkd) ht_inner),
      hnf_res⟩
  | @nilTpl σ h3 hC0 hg6 ih6 =>
    intro n
    rcases hC0 with ⟨b, b0, k0, h0_eq, hb0, hb0_nf⟩
    rcases ih6 0 with ⟨k1, nf1, h1, hnf1⟩
    have hst1 : tagStep nf1 = none := hnf1.elim (fun h => h.1) (fun h => h.1)
    let σ' : Nat → TagSBCI := fun m => if m = 11 then onNilDVal else σ m
    have hsub5 : spineIter 5 (.app (substTag σ gNilTplA) onNilDVal) =
        some (.app onNilDVal (.app (.app (.app .B (σ 0)) (σ 6)) onNilDVal)) := by
      have hsub := spineIter_subst σ' spine_gNilTplA_5
      simp only [substTag] at hsub ⊢
      have hsub2 : spineIter 5 (.app (.app (.app (.app (.app (.app .B (.app .C (.app (.app .B .B) .B))) .B) (σ 0)) (σ 3)) (σ 6)) onNilDVal) =
          some (.app (σ 3) (.app (.app (.app .B (σ 0)) (σ 6)) onNilDVal)) := by
        simpa [σ'] using hsub
      simpa [h3] using hsub2
    have hsp_b : spineIter 1 (.app (.app (.app .B (σ 0)) (σ 6)) onNilDVal) =
        some (.app (σ 0) (.app (σ 6) onNilDVal)) := by
      dsimp [spineIter, spineStep]
    have ht_b : tagIter 1 (.app onNilDVal (.app (.app (.app .B (σ 0)) (σ 6)) onNilDVal)) =
        some (.app onNilDVal (.app (σ 0) (.app (σ 6) onNilDVal))) :=
      tagIter_appR tagStep_onNilDVal_app (tagIter_of_spineIter hsp_b)
    have ht_c0 : tagIter k0 (.app (σ 0) (.app (σ 6) onNilDVal)) =
        some (.app (.app .C b0) (.app (σ 6) onNilDVal)) := by
      rw [h0_eq]
      exact tagIter_C_arg1 hb0 (.app (σ 6) onNilDVal)
    have ht_inner : tagIter k1 (.app (.app .C b0) (.app (σ 6) onNilDVal)) =
        some (.app (.app .C b0) nf1) :=
      tagIter_appR (tagStep_C_nf_app hb0_nf) h1
    have ht_mid : tagIter (k0 + k1) (.app (σ 0) (.app (σ 6) onNilDVal)) =
        some (.app (.app .C b0) nf1) :=
      tagIter_trans ht_c0 ht_inner
    have ht_outer : tagIter (k0 + k1) (.app onNilDVal (.app (σ 0) (.app (σ 6) onNilDVal))) =
        some (.app onNilDVal (.app (.app .C b0) nf1)) :=
      tagIter_appR tagStep_onNilDVal_app ht_mid
    have hnf_res : IsGoodDataNF3 (.app onNilDVal (.app (.app .C b0) nf1)) := by
      apply Or.inl
      apply And.intro _ (Or.inr (Or.inl ⟨_, rfl⟩))
      apply tagStep_onNilDVal_app_nf
      rw [tagStep_C_nf_app hb0_nf, hst1]
      rfl
    cases n with
    | zero =>
      exact ⟨5 + (1 + (k0 + k1)), .app onNilDVal (.app (.app .C b0) nf1),
        tagIter_trans (tagIter_of_spineIter hsub5) (tagIter_trans ht_b ht_outer), hnf_res⟩
    | succ m =>
      have hsp5N : spineIter 5 (applyNilD (m + 2) (substTag σ gNilTplA)) =
          some (applyNilD (m + 1) (.app onNilDVal (.app (.app (.app .B (σ 0)) (σ 6)) onNilDVal))) := by
        rw [← applyNilD_app_inside (m + 1)]
        exact spineIter_applyNilD (m + 1) hsub5
      rcases onNilD_applyNilD_reduces m (.app (.app (.app .B (σ 0)) (σ 6)) onNilDVal) with ⟨kd, hkd⟩
      exact ⟨5 + (kd + (1 + (k0 + k1))), .app onNilDVal (.app (.app .C b0) nf1),
        tagIter_trans (tagIter_of_spineIter hsp5N)
          (tagIter_trans (tagIter_of_spineIter hkd) (tagIter_trans ht_b ht_outer)), hnf_res⟩
  | @rotNil σ h4 hC0 hg3 ih3 =>
    intro n
    rcases hC0 with ⟨b, b0, k0, h0_eq, hb0, hb0_nf⟩
    rcases ih3 0 with ⟨k1, nf1, h1, hnf1⟩
    have hst1 : tagStep nf1 = none := hnf1.elim (fun h => h.1) (fun h => h.1)
    let σ' : Nat → TagSBCI := fun m => if m = 11 then onNilDVal else σ m
    have hsub5 : spineIter 5 (.app (substTag σ gRotNilY) onNilDVal) =
        some (.app (.app .C .I) (.app (.app (.app .B (σ 0)) (σ 3)) onNilDVal)) := by
      have hsub := spineIter_subst σ' spine_gRotNilY_5
      simp only [substTag] at hsub ⊢
      have hsub2 : spineIter 5 (.app (.app (.app (.app (.app (.app .B (.app .C (.app (.app .B .B) .B))) .B) (σ 0)) (σ 4)) (σ 3)) onNilDVal) =
          some (.app (σ 4) (.app (.app (.app .B (σ 0)) (σ 3)) onNilDVal)) := by
        simpa [σ'] using hsub
      simpa [h4] using hsub2
    have hsp_b : spineIter 1 (.app (.app (.app .B (σ 0)) (σ 3)) onNilDVal) =
        some (.app (σ 0) (.app (σ 3) onNilDVal)) := by
      dsimp [spineIter, spineStep]
    have ht_b : tagIter 1 (.app (.app .C .I) (.app (.app (.app .B (σ 0)) (σ 3)) onNilDVal)) =
        some (.app (.app .C .I) (.app (σ 0) (.app (σ 3) onNilDVal))) :=
      tagIter_appR tagStep_CI_app (tagIter_of_spineIter hsp_b)
    have ht_c0 : tagIter k0 (.app (σ 0) (.app (σ 3) onNilDVal)) =
        some (.app (.app .C b0) (.app (σ 3) onNilDVal)) := by
      rw [h0_eq]
      exact tagIter_C_arg1 hb0 (.app (σ 3) onNilDVal)
    have ht_inner : tagIter k1 (.app (.app .C b0) (.app (σ 3) onNilDVal)) =
        some (.app (.app .C b0) nf1) :=
      tagIter_appR (tagStep_C_nf_app hb0_nf) h1
    have ht_mid : tagIter (k0 + k1) (.app (σ 0) (.app (σ 3) onNilDVal)) =
        some (.app (.app .C b0) nf1) :=
      tagIter_trans ht_c0 ht_inner
    have ht_outer : tagIter (k0 + k1) (.app (.app .C .I) (.app (σ 0) (.app (σ 3) onNilDVal))) =
        some (.app (.app .C .I) (.app (.app .C b0) nf1)) :=
      tagIter_appR tagStep_CI_app ht_mid
    have hnf_res : IsGoodDataNF3 (.app (.app .C .I) (.app (.app .C b0) nf1)) := by
      apply Or.inr
      apply And.intro _ ⟨_, rfl⟩
      apply tagStep_CI_app_nf
      rw [tagStep_C_nf_app hb0_nf, hst1]
      rfl
    cases n with
    | zero =>
      exact ⟨5 + (1 + (k0 + k1)), .app (.app .C .I) (.app (.app .C b0) nf1),
        tagIter_trans (tagIter_of_spineIter hsub5) (tagIter_trans ht_b ht_outer), hnf_res⟩
    | succ m =>
      have hsp5N : spineIter 5 (applyNilD (m + 2) (substTag σ gRotNilY)) =
          some (applyNilD (m + 1) (.app (.app .C .I) (.app (.app (.app .B (σ 0)) (σ 3)) onNilDVal))) := by
        rw [← applyNilD_app_inside (m + 1)]
        exact spineIter_applyNilD (m + 1) hsub5
      have hsp_ci2 : spineIter 2 (.app (.app (.app .C .I) (.app (.app (.app .B (σ 0)) (σ 3)) onNilDVal)) onNilDVal) =
          some (.app onNilDVal (.app (.app (.app .B (σ 0)) (σ 3)) onNilDVal)) := by
        dsimp [spineIter, spineStep]
      have hsp_ciN : spineIter 2 (applyNilD (m + 1) (.app (.app .C .I) (.app (.app (.app .B (σ 0)) (σ 3)) onNilDVal))) =
          some (applyNilD m (.app onNilDVal (.app (.app (.app .B (σ 0)) (σ 3)) onNilDVal))) := by
        rw [← applyNilD_app_inside m]
        exact spineIter_applyNilD m hsp_ci2
      have ht_outer'' : tagIter (k0 + k1) (.app onNilDVal (.app (σ 0) (.app (σ 3) onNilDVal))) =
          some (.app onNilDVal (.app (.app .C b0) nf1)) :=
        tagIter_appR tagStep_onNilDVal_app ht_mid
      have hnf_res'' : IsGoodDataNF3 (.app onNilDVal (.app (.app .C b0) nf1)) := by
        apply Or.inl
        apply And.intro _ (Or.inr (Or.inl ⟨_, rfl⟩))
        apply tagStep_onNilDVal_app_nf
        rw [tagStep_C_nf_app hb0_nf, hst1]
        rfl
      cases m with
      | zero =>
        exact ⟨5 + (2 + (1 + (k0 + k1))), .app onNilDVal (.app (.app .C b0) nf1),
          tagIter_trans (tagIter_of_spineIter hsp5N)
            (tagIter_trans (tagIter_of_spineIter hsp_ciN) (tagIter_trans ht_b ht_outer'')), hnf_res''⟩
      | succ m =>
        rcases onNilD_applyNilD_reduces m (.app (.app (.app .B (σ 0)) (σ 3)) onNilDVal) with ⟨kd, hkd⟩
        exact ⟨5 + (2 + (kd + (1 + (k0 + k1)))), .app onNilDVal (.app (.app .C b0) nf1),
          tagIter_trans (tagIter_of_spineIter hsp5N)
            (tagIter_trans (tagIter_of_spineIter hsp_ciN)
              (tagIter_trans (tagIter_of_spineIter hkd) (tagIter_trans ht_b ht_outer''))), hnf_res''⟩

theorem innerDataCont_app_const_halts {g : TagSBCI} (hg : InnerDataCont g) :
    ∀ (x : TagSBCI), (∃ kx nfx, tagIter kx x = some nfx ∧ tagStep nfx = none) →
    ∃ k nf, tagIter k (.app g x) = some nf ∧ IsSafeGoodNF nf := by
  induction hg with
  | tagh =>
    intro x ⟨kx, nfx, hkx, hnfx⟩
    have htag : IsSafeGoodNF .TAGH := ⟨by simp [tagStep, hasTagHLeft], Or.inl rfl⟩
    exact ⟨kx, .app .TAGH nfx, tagIter_appR_of_safeGoodNF htag hkx, isSafeGoodNF_app_nf htag hnfx⟩
  | @ci_nf x0 g0 hx0 hg0 ih0 =>
    intro x hx
    rcases hx with ⟨kx, nfx, hkx, hnfx⟩
    have hsp : spineIter 2 (.app (.app (.app (.app .C .I) x0) g0) x) = some (.app (.app g0 x0) x) := by
      dsimp [spineIter, spineStep]
    rcases ih0 x0 ⟨0, x0, rfl, hx0⟩ with ⟨k1, nf1, hk1, hnf1⟩
    exact ⟨2 + (k1 + kx), .app nf1 nfx,
      tagIter_trans (tagIter_of_spineIter hsp)
        (tagIter_trans (tagIter_appL_of_safeGoodNF x hk1 hnf1) (tagIter_appR_of_safeGoodNF hnf1 hkx)),
      isSafeGoodNF_app_nf hnf1 hnfx⟩

theorem isGoodDataNF3_applyNilD_step {nf : TagSBCI} (hnf : IsGoodDataNF3 nf) :
    ∃ k nf2, tagIter k (.app nf onNilDVal) = some nf2 ∧ tagStep nf2 = none := by
  rcases hnf with h2 | ⟨hst, y, rfl⟩
  · rcases isGoodDataNF2_applyNilD_step 1 h2 with ⟨k, nf2, hk, hnf2⟩
    exact ⟨k, nf2, hk, hnf2.1⟩
  · have hsp : spineIter 2 (.app (.app (.app .C .I) y) onNilDVal) = some (.app onNilDVal y) := by
      dsimp [spineIter, spineStep]
    have hyt : tagStep y = none := by
      simp [tagStep, spineStep, hasTagHLeft] at hst; exact hst
    exact ⟨2, .app onNilDVal y, tagIter_of_spineIter hsp, tagStep_onNilDVal_app_nf hyt⟩

theorem goodDataCont0_app_const_halts_1 {g : TagSBCI} (hg : GoodDataCont0 g) :
    ∀ (x : TagSBCI),
      (∃ kx nfx, tagIter kx x = some nfx ∧ tagStep nfx = none) →
      (∀ arg, ∃ k nf, tagIter k (.app x arg) = some nf ∧ IsSafeGoodNF nf) →
    ∃ k nf, tagIter k (.app g x) = some nf ∧ IsGoodDataNF3 nf := by
  induction hg with
  | inner hi =>
    intro x hx_nf _
    rcases innerDataCont_app_const_halts hi x hx_nf with ⟨k1, nf1, hk1, hnf1⟩
    exact ⟨k1, nf1, hk1, Or.inl (isSafeGoodNF_to_2 hnf1)⟩
  | @ci_b_nilD g0 _ _ =>
    intro x _ hx_app
    have hsp3 : spineIter 3 (.app (.app (.app (.app .C .I) onNilDVal) (.app (.app .B onNilDVal) g0)) x) =
        some (.app (.app onNilDVal (.app g0 onNilDVal)) x) := by
      dsimp [spineIter, spineStep]
    let τ : Nat → TagSBCI := fun m => if m = 11 then .app g0 onNilDVal else x
    have hsp2 : spineIter 2 (.app (.app onNilDVal (.app g0 onNilDVal)) x) = some (.app x (.app g0 onNilDVal)) := by
      simpa [substTag, τ] using spineIter_subst τ spine_nilD_2
    rcases hx_app (.app g0 onNilDVal) with ⟨k1, nf1, hk1, hnf1⟩
    exact ⟨(3 + 2) + k1, nf1,
      tagIter_trans (tagIter_of_spineIter (spineIter_trans hsp3 hsp2)) hk1, Or.inl (isSafeGoodNF_to_2 hnf1)⟩
  | @nilTpl σ h3 hC0 hg6 ih6 =>
    intro x hx_nf hx_app
    rcases hC0 with ⟨b, b0, k0, h0_eq, hb0, hb0_nf⟩
    rcases ih6 x hx_nf hx_app with ⟨k1, nf1, h1, hnf1⟩
    have hst1 : tagStep nf1 = none := hnf1.elim (fun h => h.1) (fun h => h.1)
    let σ' : Nat → TagSBCI := fun m => if m = 11 then x else σ m
    have hsub5 : spineIter 5 (.app (substTag σ gNilTplA) x) =
        some (.app onNilDVal (.app (.app (.app .B (σ 0)) (σ 6)) x)) := by
      have hsub := spineIter_subst σ' spine_gNilTplA_5
      simp only [substTag] at hsub ⊢
      have hsub2 : spineIter 5 (.app (.app (.app (.app (.app (.app .B (.app .C (.app (.app .B .B) .B))) .B) (σ 0)) (σ 3)) (σ 6)) x) =
          some (.app (σ 3) (.app (.app (.app .B (σ 0)) (σ 6)) x)) := by
        simpa [σ'] using hsub
      simpa [h3] using hsub2
    have hsp_b : spineIter 1 (.app (.app (.app .B (σ 0)) (σ 6)) x) =
        some (.app (σ 0) (.app (σ 6) x)) := by
      dsimp [spineIter, spineStep]
    have ht_b : tagIter 1 (.app onNilDVal (.app (.app (.app .B (σ 0)) (σ 6)) x)) =
        some (.app onNilDVal (.app (σ 0) (.app (σ 6) x))) :=
      tagIter_appR tagStep_onNilDVal_app (tagIter_of_spineIter hsp_b)
    have ht_c0 : tagIter k0 (.app (σ 0) (.app (σ 6) x)) =
        some (.app (.app .C b0) (.app (σ 6) x)) := by
      rw [h0_eq]
      exact tagIter_C_arg1 hb0 (.app (σ 6) x)
    have ht_inner : tagIter k1 (.app (.app .C b0) (.app (σ 6) x)) =
        some (.app (.app .C b0) nf1) :=
      tagIter_appR (tagStep_C_nf_app hb0_nf) h1
    have ht_outer : tagIter (k0 + k1) (.app onNilDVal (.app (σ 0) (.app (σ 6) x))) =
        some (.app onNilDVal (.app (.app .C b0) nf1)) :=
      tagIter_appR tagStep_onNilDVal_app (tagIter_trans ht_c0 ht_inner)
    have hnf_res : IsGoodDataNF3 (.app onNilDVal (.app (.app .C b0) nf1)) := by
      apply Or.inl
      apply And.intro _ (Or.inr (Or.inl ⟨_, rfl⟩))
      apply tagStep_onNilDVal_app_nf
      rw [tagStep_C_nf_app hb0_nf, hst1]
      rfl
    exact ⟨5 + (1 + (k0 + k1)), .app onNilDVal (.app (.app .C b0) nf1),
      tagIter_trans (tagIter_of_spineIter hsub5) (tagIter_trans ht_b ht_outer), hnf_res⟩
  | @rotNil σ h4 hC0 hg3 ih3 =>
    intro x hx_nf hx_app
    rcases hC0 with ⟨b, b0, k0, h0_eq, hb0, hb0_nf⟩
    rcases ih3 x hx_nf hx_app with ⟨k1, nf1, h1, hnf1⟩
    have hst1 : tagStep nf1 = none := hnf1.elim (fun h => h.1) (fun h => h.1)
    let σ' : Nat → TagSBCI := fun m => if m = 11 then x else σ m
    have hsub5 : spineIter 5 (.app (substTag σ gRotNilY) x) =
        some (.app (.app .C .I) (.app (.app (.app .B (σ 0)) (σ 3)) x)) := by
      have hsub := spineIter_subst σ' spine_gRotNilY_5
      simp only [substTag] at hsub ⊢
      have hsub2 : spineIter 5 (.app (.app (.app (.app (.app (.app .B (.app .C (.app (.app .B .B) .B))) .B) (σ 0)) (σ 4)) (σ 3)) x) =
          some (.app (σ 4) (.app (.app (.app .B (σ 0)) (σ 3)) x)) := by
        simpa [σ'] using hsub
      simpa [h4] using hsub2
    have hsp_b : spineIter 1 (.app (.app (.app .B (σ 0)) (σ 3)) x) =
        some (.app (σ 0) (.app (σ 3) x)) := by
      dsimp [spineIter, spineStep]
    have ht_b : tagIter 1 (.app (.app .C .I) (.app (.app (.app .B (σ 0)) (σ 3)) x)) =
        some (.app (.app .C .I) (.app (σ 0) (.app (σ 3) x))) :=
      tagIter_appR tagStep_CI_app (tagIter_of_spineIter hsp_b)
    have ht_c0 : tagIter k0 (.app (σ 0) (.app (σ 3) x)) =
        some (.app (.app .C b0) (.app (σ 3) x)) := by
      rw [h0_eq]
      exact tagIter_C_arg1 hb0 (.app (σ 3) x)
    have ht_inner : tagIter k1 (.app (.app .C b0) (.app (σ 3) x)) =
        some (.app (.app .C b0) nf1) :=
      tagIter_appR (tagStep_C_nf_app hb0_nf) h1
    have ht_outer : tagIter (k0 + k1) (.app (.app .C .I) (.app (σ 0) (.app (σ 3) x))) =
        some (.app (.app .C .I) (.app (.app .C b0) nf1)) :=
      tagIter_appR tagStep_CI_app (tagIter_trans ht_c0 ht_inner)
    have hnf_res : IsGoodDataNF3 (.app (.app .C .I) (.app (.app .C b0) nf1)) := by
      apply Or.inr
      apply And.intro _ ⟨_, rfl⟩
      apply tagStep_CI_app_nf
      rw [tagStep_C_nf_app hb0_nf, hst1]
      rfl
    exact ⟨5 + (1 + (k0 + k1)), .app (.app .C .I) (.app (.app .C b0) nf1),
      tagIter_trans (tagIter_of_spineIter hsub5) (tagIter_trans ht_b ht_outer), hnf_res⟩

theorem goodDataCont_halts {g : TagSBCI} (hg : GoodDataCont g) :
    ∃ k nf, tagIter k (.app g onNilDVal) = some nf ∧ tagStep nf = none := by
  cases hg with
  | base hg0 =>
    rcases goodDataCont0_halts_all hg0 0 with ⟨k, nf, hk, hnf⟩
    exact ⟨k, nf, hk, hnf.elim (fun h => h.1) (fun h => h.1)⟩
  | @ci_head_const x g0 hx_nf hx_app hg0 =>
    have hsp2 : spineIter 2 (.app (.app (.app (.app .C .I) x) g0) onNilDVal) =
        some (.app (.app g0 x) onNilDVal) := by
      dsimp [spineIter, spineStep]
    -- Step ((g0 x) onNilDVal) by cases on hg0 (eating outer onNilDVal first when nilTpl/rotNil):
    rcases hg0 with hi | @⟨g1, hg1⟩ | @⟨σ, h3, hC0, hg6⟩ | @⟨σ, h4, hC0, hg3⟩
    · rcases innerDataCont_app_const_halts hi x hx_nf with ⟨k1, nf1, hk1, hnf1⟩
      exact ⟨2 + k1, .app nf1 onNilDVal,
        tagIter_trans (tagIter_of_spineIter hsp2) (tagIter_appL_of_safeGoodNF onNilDVal hk1 hnf1),
        (isSafeGoodNF_app_nf hnf1 onNilD_nf).1⟩
    · have hsp3 : spineIter 3 (.app (.app (.app (.app .C .I) onNilDVal) (.app (.app .B onNilDVal) g1)) x) =
          some (.app (.app onNilDVal (.app g1 onNilDVal)) x) := by
        dsimp [spineIter, spineStep]
      let τ : Nat → TagSBCI := fun m => if m = 11 then .app g1 onNilDVal else x
      have hsp_nd : spineIter 2 (.app (.app onNilDVal (.app g1 onNilDVal)) x) = some (.app x (.app g1 onNilDVal)) := by
        simpa [substTag, τ] using spineIter_subst τ spine_nilD_2
      rcases hx_app (.app g1 onNilDVal) with ⟨k1, nf1, hk1, hnf1⟩
      exact ⟨(2 + (3 + 2)) + k1, .app nf1 onNilDVal,
        tagIter_trans (tagIter_of_spineIter (spineIter_trans hsp2 (spineIter_appL onNilDVal (spineIter_trans hsp3 hsp_nd))))
          (tagIter_appL_of_safeGoodNF onNilDVal hk1 hnf1),
        (isSafeGoodNF_app_nf hnf1 onNilD_nf).1⟩
    · rcases hC0 with ⟨b, b0, k0, h0_eq, hb0, hb0_nf⟩
      rcases goodDataCont0_app_const_halts_1 hg6 x hx_nf hx_app with ⟨k1, nf1, h1, hnf1⟩
      have hst1 : tagStep nf1 = none := hnf1.elim (fun h => h.1) (fun h => h.1)
      let σ' : Nat → TagSBCI := fun m => if m = 11 then x else σ m
      have hsub5 : spineIter 5 (.app (substTag σ gNilTplA) x) =
          some (.app onNilDVal (.app (.app (.app .B (σ 0)) (σ 6)) x)) := by
        have hsub := spineIter_subst σ' spine_gNilTplA_5
        simp only [substTag] at hsub ⊢
        have hsub2 : spineIter 5 (.app (.app (.app (.app (.app (.app .B (.app .C (.app (.app .B .B) .B))) .B) (σ 0)) (σ 3)) (σ 6)) x) =
            some (.app (σ 3) (.app (.app (.app .B (σ 0)) (σ 6)) x)) := by
          simpa [σ'] using hsub
        simpa [h3] using hsub2
      let τ : Nat → TagSBCI := fun m => if m = 11 then .app (.app (.app .B (σ 0)) (σ 6)) x else onNilDVal
      have hsp_nd : spineIter 2 (.app (.app onNilDVal (.app (.app (.app .B (σ 0)) (σ 6)) x)) onNilDVal) =
          some (.app onNilDVal (.app (.app (.app .B (σ 0)) (σ 6)) x)) := by
        simpa [substTag, τ] using spineIter_subst τ spine_nilD_2
      have hsp_b : spineIter 1 (.app (.app (.app .B (σ 0)) (σ 6)) x) = some (.app (σ 0) (.app (σ 6) x)) := by
        dsimp [spineIter, spineStep]
      have ht_b : tagIter 1 (.app onNilDVal (.app (.app (.app .B (σ 0)) (σ 6)) x)) =
          some (.app onNilDVal (.app (σ 0) (.app (σ 6) x))) :=
        tagIter_appR tagStep_onNilDVal_app (tagIter_of_spineIter hsp_b)
      have ht_c0 : tagIter k0 (.app (σ 0) (.app (σ 6) x)) = some (.app (.app .C b0) (.app (σ 6) x)) := by
        rw [h0_eq]; exact tagIter_C_arg1 hb0 (.app (σ 6) x)
      have ht_inner : tagIter k1 (.app (.app .C b0) (.app (σ 6) x)) = some (.app (.app .C b0) nf1) :=
        tagIter_appR (tagStep_C_nf_app hb0_nf) h1
      have ht_outer : tagIter (k0 + k1) (.app onNilDVal (.app (σ 0) (.app (σ 6) x))) =
          some (.app onNilDVal (.app (.app .C b0) nf1)) :=
        tagIter_appR tagStep_onNilDVal_app (tagIter_trans ht_c0 ht_inner)
      have hnf_res : tagStep (.app onNilDVal (.app (.app .C b0) nf1)) = none := by
        apply tagStep_onNilDVal_app_nf; rw [tagStep_C_nf_app hb0_nf, hst1]; rfl
      exact ⟨(2 + (5 + 2)) + (1 + (k0 + k1)), .app onNilDVal (.app (.app .C b0) nf1),
        tagIter_trans (tagIter_of_spineIter (spineIter_trans hsp2 (spineIter_trans (spineIter_appL onNilDVal hsub5) hsp_nd)))
          (tagIter_trans ht_b ht_outer), hnf_res⟩
    · rcases hC0 with ⟨b, b0, k0, h0_eq, hb0, hb0_nf⟩
      rcases goodDataCont0_app_const_halts_1 hg3 x hx_nf hx_app with ⟨k1, nf1, h1, hnf1⟩
      have hst1 : tagStep nf1 = none := hnf1.elim (fun h => h.1) (fun h => h.1)
      let σ' : Nat → TagSBCI := fun m => if m = 11 then x else σ m
      have hsub5 : spineIter 5 (.app (substTag σ gRotNilY) x) =
          some (.app (.app .C .I) (.app (.app (.app .B (σ 0)) (σ 3)) x)) := by
        have hsub := spineIter_subst σ' spine_gRotNilY_5
        simp only [substTag] at hsub ⊢
        have hsub2 : spineIter 5 (.app (.app (.app (.app (.app (.app .B (.app .C (.app (.app .B .B) .B))) .B) (σ 0)) (σ 4)) (σ 3)) x) =
            some (.app (σ 4) (.app (.app (.app .B (σ 0)) (σ 3)) x)) := by
          simpa [σ'] using hsub
        simpa [h4] using hsub2
      have hsp_ci2 : spineIter 2 (.app (.app (.app .C .I) (.app (.app (.app .B (σ 0)) (σ 3)) x)) onNilDVal) =
          some (.app onNilDVal (.app (.app (.app .B (σ 0)) (σ 3)) x)) := by
        dsimp [spineIter, spineStep]
      have hsp_b : spineIter 1 (.app (.app (.app .B (σ 0)) (σ 3)) x) = some (.app (σ 0) (.app (σ 3) x)) := by
        dsimp [spineIter, spineStep]
      have ht_b : tagIter 1 (.app onNilDVal (.app (.app (.app .B (σ 0)) (σ 3)) x)) =
          some (.app onNilDVal (.app (σ 0) (.app (σ 3) x))) :=
        tagIter_appR tagStep_onNilDVal_app (tagIter_of_spineIter hsp_b)
      have ht_c0 : tagIter k0 (.app (σ 0) (.app (σ 3) x)) = some (.app (.app .C b0) (.app (σ 3) x)) := by
        rw [h0_eq]; exact tagIter_C_arg1 hb0 (.app (σ 3) x)
      have ht_inner : tagIter k1 (.app (.app .C b0) (.app (σ 3) x)) = some (.app (.app .C b0) nf1) :=
        tagIter_appR (tagStep_C_nf_app hb0_nf) h1
      have ht_outer : tagIter (k0 + k1) (.app onNilDVal (.app (σ 0) (.app (σ 3) x))) =
          some (.app onNilDVal (.app (.app .C b0) nf1)) :=
        tagIter_appR tagStep_onNilDVal_app (tagIter_trans ht_c0 ht_inner)
      have hnf_res : tagStep (.app onNilDVal (.app (.app .C b0) nf1)) = none := by
        apply tagStep_onNilDVal_app_nf; rw [tagStep_C_nf_app hb0_nf, hst1]; rfl
      exact ⟨(2 + (5 + 2)) + (1 + (k0 + k1)), .app onNilDVal (.app (.app .C b0) nf1),
        tagIter_trans (tagIter_of_spineIter (spineIter_trans hsp2 (spineIter_trans (spineIter_appL onNilDVal hsub5) hsp_ci2)))
          (tagIter_trans ht_b ht_outer), hnf_res⟩
inductive AnyCICont : TagSBCI → Prop where
  | tagh : AnyCICont .TAGH
  | ci (x : TagSBCI) {g : TagSBCI} : AnyCICont g → AnyCICont (.app (.app (.app .C .I) x) g)

theorem hasTagHLeft_applyList : ∀ (xs : List TagSBCI) {t : TagSBCI},
    hasTagHLeft t = true → hasTagHLeft (applyList t xs) = true
  | [], _, ht => ht
  | x :: xs, t, ht => hasTagHLeft_applyList xs (t := .app t x) ht

theorem anyCICont_applyList_reaches_tagH {g : TagSBCI} (hg : AnyCICont g) :
    ∀ (xs : List TagSBCI), ∃ k nf, tagIter k (.app (applyList g xs) onNilDVal) = some nf ∧ hasTagHLeft nf = true := by
  induction hg with
  | tagh =>
    intro xs
    exact ⟨0, .app (applyList .TAGH xs) onNilDVal, rfl, hasTagHLeft_applyList xs (t := .TAGH) rfl⟩
  | @ci x g' _ ih =>
    intro xs
    have h2 : spineIter 2 (.app (.app (.app .C .I) x) g') = some (.app g' x) := by
      dsimp [spineIter, spineStep]
    have hpush : spineIter 2 (.app (applyList (.app (.app (.app .C .I) x) g') xs) onNilDVal) =
        some (.app (applyList g' (x :: xs)) onNilDVal) :=
      spineIter_appL onNilDVal (spineIter_applyList h2 xs)
    rcases ih (x :: xs) with ⟨k1, nf1, hk1, hnf1⟩
    exact ⟨2 + k1, nf1, tagIter_trans (tagIter_of_spineIter hpush) hk1, hnf1⟩

end SCombinator.LambdaI
