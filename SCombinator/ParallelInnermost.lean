import SCombinator.Core
import SCombinator.Impossibility

namespace SCombinator
open STerm

/-- True iff `t` contains at least one `((S @@ x) @@ y) @@ z` redex anywhere. -/
def hasRedex : STerm → Bool
  | S                     => false
  | ((S @@ _) @@ _) @@ _  => true

  | a @@ b                => hasRedex a || hasRedex b

/-- Parallel Innermost Reduction (`PIStep`): contracts every innermost redex simultaneously. -/
def PIStep : STerm → STerm
  | S => S
  | ((S @@ x) @@ y) @@ z =>
    if !hasRedex x && !hasRedex y && !hasRedex z then
      (x @@ z) @@ (y @@ z)
    else
      ((S @@ PIStep x) @@ PIStep y) @@ PIStep z
  | a @@ b => PIStep a @@ PIStep b

/-- Transitivity of `StepPlus`. -/
theorem StepPlus.trans {t u v : STerm} (h1 : StepPlus t u) (h2 : StepPlus u v) : StepPlus t v := by
  induction h1 with
  | single hs => exact StepPlus.head hs h2
  | head hs _ ih => exact StepPlus.head hs (ih h2)

/-- Contextual closure of `StepPlus` on the left of `@@`. -/
theorem StepPlus.appL {t t' : STerm} (h : StepPlus t t') (u : STerm) : StepPlus (t @@ u) (t' @@ u) := by
  induction h with
  | single hs => exact StepPlus.single (Step.appL u hs)
  | head hs _ ih => exact StepPlus.head (Step.appL u hs) ih

/-- Contextual closure of `StepPlus` on the right of `@@`. -/
theorem StepPlus.appR (t : STerm) {u u' : STerm} (h : StepPlus u u') : StepPlus (t @@ u) (t @@ u') := by
  induction h with
  | single hs => exact StepPlus.single (Step.appR t hs)
  | head hs _ ih => exact StepPlus.head (Step.appR t hs) ih

/-- Parallel closure of `StepPlus`: if `a →⁺ a'` and `b →⁺ b'`, then `a @@ b →⁺ a' @@ b'`. -/
theorem StepPlus.appBoth {a a' b b' : STerm} (ha : StepPlus a a') (hb : StepPlus b b') :
    StepPlus (a @@ b) (a' @@ b') :=
  StepPlus.trans (StepPlus.appL ha b) (StepPlus.appR a' hb)

/-- Every active `PIStep` (where `t ≠ PIStep t`) is a valid multi-step reduction `StepPlus t (PIStep t)`. -/
theorem PIStep_sound : ∀ (t : STerm), t ≠ PIStep t → StepPlus t (PIStep t)
  | S, hne => False.elim (hne rfl)
  | S @@ S, hne => False.elim (hne rfl)
  | S @@ (a @@ b), hne => by
    show StepPlus (S @@ (a @@ b)) (S @@ PIStep (a @@ b))
    have hab : a @@ b ≠ PIStep (a @@ b) := fun heq => hne (congrArg (S @@ ·) heq)
    exact StepPlus.appR S (PIStep_sound (a @@ b) hab)
  | (S @@ S) @@ b, hne => by
    show StepPlus ((S @@ S) @@ b) ((S @@ S) @@ PIStep b)
    have hb : b ≠ PIStep b := fun heq => hne (congrArg ((S @@ S) @@ ·) heq)
    exact StepPlus.appR (S @@ S) (PIStep_sound b hb)
  | (S @@ (a @@ b)) @@ c, hne => by
    show StepPlus ((S @@ (a @@ b)) @@ c) ((S @@ PIStep (a @@ b)) @@ PIStep c)
    by_cases hab : a @@ b = PIStep (a @@ b)
    · have hc : c ≠ PIStep c := fun hce => by
        apply hne
        show (S @@ (a @@ b)) @@ c = (S @@ PIStep (a @@ b)) @@ PIStep c
        rw [← hab, ← hce]
      rw [← hab]
      exact StepPlus.appR (S @@ (a @@ b)) (PIStep_sound c hc)
    · by_cases hc : c = PIStep c
      · rw [← hc]
        exact StepPlus.appL (StepPlus.appR S (PIStep_sound (a @@ b) hab)) c
      · exact StepPlus.appBoth (StepPlus.appR S (PIStep_sound (a @@ b) hab)) (PIStep_sound c hc)
  | ((S @@ x) @@ y) @@ z, hne => by
    dsimp only [PIStep] at hne ⊢
    cases hcond : (!hasRedex x && !hasRedex y && !hasRedex z)
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      have hxy : StepPlus ((S @@ x) @@ y) ((S @@ PIStep x) @@ PIStep y) ∨
                 (S @@ x) @@ y = (S @@ PIStep x) @@ PIStep y := by
        by_cases hx : x = PIStep x
        · by_cases hy : y = PIStep y
          · exact Or.inr (by rw [← hx, ← hy])
          · rw [← hx]
            exact Or.inl (StepPlus.appR (S @@ x) (PIStep_sound y hy))
        · by_cases hy : y = PIStep y
          · rw [← hy]
            exact Or.inl (StepPlus.appL (StepPlus.appR S (PIStep_sound x hx)) y)
          · exact Or.inl (StepPlus.appBoth (StepPlus.appR S (PIStep_sound x hx)) (PIStep_sound y hy))
      cases hxy with
      | inl hstep_xy =>
        by_cases hz : z = PIStep z
        · rw [← hz]
          exact StepPlus.appL hstep_xy z
        · exact StepPlus.appBoth hstep_xy (PIStep_sound z hz)
      | inr heq_xy =>
        have hz : z ≠ PIStep z := fun hze => by
          apply hne
          rw [← heq_xy, ← hze]
        rw [← heq_xy]
        exact StepPlus.appR ((S @@ x) @@ y) (PIStep_sound z hz)
    · simp only [hcond, ↓reduceIte]
      exact StepPlus.single (Step.red x y z)
  | (((a @@ b) @@ c) @@ d) @@ z, hne => by
    show StepPlus ((((a @@ b) @@ c) @@ d) @@ z) (PIStep (((a @@ b) @@ c) @@ d) @@ PIStep z)
    by_cases hL : (((a @@ b) @@ c) @@ d) = PIStep (((a @@ b) @@ c) @@ d)
    · have hz : z ≠ PIStep z := fun hze => by
        apply hne
        show (((a @@ b) @@ c) @@ d) @@ z = PIStep (((a @@ b) @@ c) @@ d) @@ PIStep z
        rw [← hL, ← hze]
      rw [← hL]
      exact StepPlus.appR (((a @@ b) @@ c) @@ d) (PIStep_sound z hz)
    · by_cases hz : z = PIStep z
      · rw [← hz]
        exact StepPlus.appL (PIStep_sound (((a @@ b) @@ c) @@ d) hL) z
      · exact StepPlus.appBoth (PIStep_sound (((a @@ b) @@ c) @@ d) hL) (PIStep_sound z hz)

end SCombinator