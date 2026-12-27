import SCombinator.Core

namespace SCombinator
open STerm

/-- leafCount S = 1;  leafCount (a @@ b) = leafCount a + leafCount b -/
def leafCount : STerm → Nat
  | S      => 1
  | a @@ b => leafCount a + leafCount b

/-- leftDepthSum S = 0;  leftDepthSum (a @@ b) = leftDepthSum a + leafCount a + leftDepthSum b -/
def leftDepthSum : STerm → Nat
  | S      => 0
  | a @@ b => leftDepthSum a + leafCount a + leftDepthSum b

/-- `Step⁺` (one or more steps). No notation is introduced. -/
inductive StepPlus : STerm → STerm → Prop where
  | single {t u : STerm}   (h : Step t u) : StepPlus t u
  | head   {t u v : STerm} (h : Step t u) (rest : StepPlus u v) : StepPlus t v

/-- Zero or more `LOStep`s. -/
inductive LOStar : STerm → STerm → Prop where
  | refl (t : STerm) : LOStar t t
  | head {t u v : STerm} (h : LOStep t = some u) (rest : LOStar u v) : LOStar t v

/-- One or more `LOStep`s. -/
inductive LOPlus : STerm → STerm → Prop where
  | single {t u : STerm}   (h : LOStep t = some u) : LOPlus t u
  | head   {t u v : STerm} (h : LOStep t = some u) (rest : LOPlus u v) : LOPlus t v

-- Item 1
theorem leafCount_pos : (t : STerm) → 0 < leafCount t
  | S      => Nat.zero_lt_one
  | a @@ _ => Nat.lt_of_lt_of_le (leafCount_pos a) (Nat.le_add_right _ _)

theorem leafCount_le_of_step {t t' : STerm} (h : Step t t') : leafCount t ≤ leafCount t' := by
  induction h with
  | red x y z =>
    show ((1 + leafCount x) + leafCount y) + leafCount z ≤
         (leafCount x + leafCount z) + (leafCount y + leafCount z)
    have h1 : 1 ≤ leafCount z := leafCount_pos z
    have h2 : 1 + leafCount x ≤ leafCount x + leafCount z := by
      rw [Nat.add_comm 1 (leafCount x)]
      exact Nat.add_le_add_left h1 (leafCount x)
    have h3 : (1 + leafCount x) + leafCount y ≤ (leafCount x + leafCount z) + leafCount y :=
      Nat.add_le_add_right h2 (leafCount y)
    have h4 : ((1 + leafCount x) + leafCount y) + leafCount z ≤
              ((leafCount x + leafCount z) + leafCount y) + leafCount z :=
      Nat.add_le_add_right h3 (leafCount z)
    rw [Nat.add_assoc (leafCount x + leafCount z) (leafCount y) (leafCount z)] at h4
    exact h4
  | appL _ _ ih =>
    exact Nat.add_le_add_right ih _
  | appR _ _ ih =>
    exact Nat.add_le_add_left ih _

-- Item 2
private theorem leafCount_eq_one_leftDepthSum : (t : STerm) → leafCount t = 1 → leftDepthSum t = 0
  | S,      _ => rfl
  | a @@ b, h => by
    have ha : 1 ≤ leafCount a := leafCount_pos a
    have hb : 1 ≤ leafCount b := leafCount_pos b
    have h2 : 2 ≤ leafCount a + leafCount b := Nat.add_le_add ha hb
    rw [leafCount] at h
    rw [h] at h2
    exact False.elim (Nat.not_succ_le_self 1 h2)

private theorem nat_add_eq_cancel_of_le {a b c d : Nat} (hac : a ≤ c) (hbd : b ≤ d)
    (heq : a + b = c + d) : a = c ∧ b = d := by
  have ha : a = c := by
    apply Nat.le_antisymm hac
    have h1 : c + d ≤ a + d := by
      rw [← heq]
      exact Nat.add_le_add_left hbd a
    exact Nat.le_of_add_le_add_right h1
  have hb : b = d := by
    rw [← ha] at heq
    exact Nat.add_left_cancel heq
  exact ⟨ha, hb⟩

theorem leftDepthSum_lt_of_step {t t' : STerm} (h : Step t t') (hl : leafCount t = leafCount t') :
    leftDepthSum t' < leftDepthSum t := by
  induction h with
  | red x y z =>
    have hle : ((1 + leafCount x) + leafCount y) + leafCount z =
               (leafCount x + leafCount z) + (leafCount y + leafCount z) := hl
    have hz1 : leafCount z = 1 := by
      have h1 : 1 + (leafCount x + leafCount y + leafCount z) =
                leafCount z + (leafCount x + leafCount y + leafCount z) := by
        calc 1 + (leafCount x + leafCount y + leafCount z)
          _ = ((1 + leafCount x) + leafCount y) + leafCount z := by
              rw [Nat.add_assoc 1 (leafCount x) (leafCount y),
                  Nat.add_assoc 1 (leafCount x + leafCount y) (leafCount z)]
          _ = (leafCount x + leafCount z) + (leafCount y + leafCount z) := hle
          _ = leafCount x + (leafCount z + (leafCount y + leafCount z)) :=
              Nat.add_assoc _ _ _
          _ = (leafCount x + leafCount z) + (leafCount y + leafCount z) := by
              rw [← Nat.add_assoc]
          _ = leafCount z + (leafCount x + leafCount y + leafCount z) := by
              rw [Nat.add_comm (leafCount x) (leafCount z),
                  Nat.add_assoc (leafCount z) (leafCount x) (leafCount y + leafCount z),
                  ← Nat.add_assoc (leafCount x) (leafCount y) (leafCount z)]
      exact (Nat.add_right_cancel h1).symm
    have hdz0 : leftDepthSum z = 0 := leafCount_eq_one_leftDepthSum z hz1
    show (leftDepthSum x + leafCount x + leftDepthSum z) + (leafCount x + leafCount z) +
         (leftDepthSum y + leafCount y + leftDepthSum z) <
         (((0 + 1 + leftDepthSum x) + (1 + leafCount x) + leftDepthSum y) +
          ((1 + leafCount x) + leafCount y) + leftDepthSum z)
    rw [hz1, hdz0]
    have hsum :
        ((0 + 1 + leftDepthSum x) + (1 + leafCount x) + leftDepthSum y) +
        ((1 + leafCount x) + leafCount y) + 0 =
        ((leftDepthSum x + leafCount x + 0) + (leafCount x + 1) +
         (leftDepthSum y + leafCount y + 0)) + 2 := by
      rw [Nat.zero_add, Nat.add_zero, Nat.add_zero, Nat.add_zero]
      rw [Nat.add_comm 1 (leafCount x)]
      calc ((1 + leftDepthSum x + (leafCount x + 1) + leftDepthSum y) + (leafCount x + 1 + leafCount y))
        _ = (1 + (leftDepthSum x + (leafCount x + 1)) + leftDepthSum y) + ((leafCount x + 1) + leafCount y) := by
            rw [Nat.add_assoc 1 (leftDepthSum x) (leafCount x + 1)]
        _ = (1 + ((leftDepthSum x + (leafCount x + 1)) + leftDepthSum y)) + ((leafCount x + 1) + leafCount y) := by
            rw [Nat.add_assoc 1 (leftDepthSum x + (leafCount x + 1)) (leftDepthSum y)]
        _ = ((leftDepthSum x + (leafCount x + 1)) + leftDepthSum y + 1) + ((leafCount x + 1) + leafCount y) := by
            rw [Nat.add_comm 1 ((leftDepthSum x + (leafCount x + 1)) + leftDepthSum y)]
        _ = ((leftDepthSum x + (leafCount x + 1)) + (leftDepthSum y + 1)) + ((leafCount x + 1) + leafCount y) := by
            rw [Nat.add_assoc (leftDepthSum x + (leafCount x + 1)) (leftDepthSum y) 1]
        _ = ((leftDepthSum x + (leafCount x + 1)) + (1 + leftDepthSum y)) + ((leafCount x + 1) + leafCount y) := by
            rw [Nat.add_comm (leftDepthSum y) 1]
        _ = (leftDepthSum x + (leafCount x + 1)) + ((1 + leftDepthSum y) + ((leafCount x + 1) + leafCount y)) := by
            rw [Nat.add_assoc]
        _ = (leftDepthSum x + (leafCount x + 1)) + ((1 + leftDepthSum y + (leafCount x + 1)) + leafCount y) := by
            rw [← Nat.add_assoc (1 + leftDepthSum y) (leafCount x + 1) (leafCount y)]
        _ = (leftDepthSum x + (leafCount x + 1)) + (((leafCount x + 1) + (1 + leftDepthSum y)) + leafCount y) := by
            rw [Nat.add_comm (1 + leftDepthSum y) (leafCount x + 1)]
        _ = (leftDepthSum x + (leafCount x + 1)) + ((leafCount x + 1) + ((1 + leftDepthSum y) + leafCount y)) := by
            rw [Nat.add_assoc (leafCount x + 1) (1 + leftDepthSum y) (leafCount y)]
        _ = ((leftDepthSum x + (leafCount x + 1)) + (leafCount x + 1)) + ((1 + leftDepthSum y) + leafCount y) := by
            rw [← Nat.add_assoc]
        _ = ((leftDepthSum x + leafCount x + 1) + (leafCount x + 1)) + ((leftDepthSum y + 1) + leafCount y) := by
            rw [← Nat.add_assoc (leftDepthSum x) (leafCount x) 1, Nat.add_comm 1 (leftDepthSum y)]
        _ = ((leftDepthSum x + leafCount x) + (1 + (leafCount x + 1))) + (leftDepthSum y + (1 + leafCount y)) := by
            rw [Nat.add_assoc (leftDepthSum x + leafCount x) 1 (leafCount x + 1),
                Nat.add_assoc (leftDepthSum y) 1 (leafCount y)]
        _ = ((leftDepthSum x + leafCount x) + ((leafCount x + 1) + 1)) + (leftDepthSum y + (leafCount y + 1)) := by
            rw [Nat.add_comm 1 (leafCount x + 1), Nat.add_comm 1 (leafCount y)]
        _ = ((leftDepthSum x + leafCount x) + (leafCount x + 1)) + 1 + (leftDepthSum y + leafCount y + 1) := by
            rw [
                ← Nat.add_assoc (leftDepthSum x + leafCount x) (leafCount x + 1) 1,
                ← Nat.add_assoc (leftDepthSum y) (leafCount y) 1]
        _ = (((leftDepthSum x + leafCount x) + (leafCount x + 1)) + 1) + ((leftDepthSum y + leafCount y) + 1) := rfl
        _ = (((leftDepthSum x + leafCount x) + (leafCount x + 1)) + (leftDepthSum y + leafCount y) + 1) + 1 := by
            rw [← Nat.add_assoc (((leftDepthSum x + leafCount x) + (leafCount x + 1)) + 1) (leftDepthSum y + leafCount y) 1,
                Nat.add_assoc ((leftDepthSum x + leafCount x) + (leafCount x + 1)) 1 (leftDepthSum y + leafCount y),
                Nat.add_comm 1 (leftDepthSum y + leafCount y),
                ← Nat.add_assoc ((leftDepthSum x + leafCount x) + (leafCount x + 1)) (leftDepthSum y + leafCount y) 1]
        _ = ((leftDepthSum x + leafCount x) + (leafCount x + 1) + (leftDepthSum y + leafCount y)) + 2 := by
            rw [Nat.add_assoc ((leftDepthSum x + leafCount x) + (leafCount x + 1) + (leftDepthSum y + leafCount y)) 1 1]
    rw [hsum]
    exact Nat.lt_add_of_pos_right (by decide : 0 < 2)
  | appL _ hs ih =>
    have hsplit := nat_add_eq_cancel_of_le (leafCount_le_of_step hs) (Nat.le_refl _) hl
    have hlt := ih hsplit.1
    show leftDepthSum _ + leafCount _ + leftDepthSum _ < leftDepthSum _ + leafCount _ + leftDepthSum _
    rw [hsplit.1]
    exact Nat.add_lt_add_right (Nat.add_lt_add_right hlt _) _
  | appR _ hs ih =>
    have hsplit := nat_add_eq_cancel_of_le (Nat.le_refl _) (leafCount_le_of_step hs) hl
    have hlt := ih hsplit.2
    show leftDepthSum _ + leafCount _ + leftDepthSum _ < leftDepthSum _ + leafCount _ + leftDepthSum _
    exact Nat.add_lt_add_left hlt _

theorem stepPlus_measure {t u : STerm} (h : StepPlus t u) :
    leafCount t < leafCount u ∨ (leafCount t = leafCount u ∧ leftDepthSum u < leftDepthSum t) := by
  induction h with
  | single hs =>
    cases Nat.lt_or_eq_of_le (leafCount_le_of_step hs) with
    | inl hlt => exact Or.inl hlt
    | inr heq => exact Or.inr ⟨heq, leftDepthSum_lt_of_step hs heq⟩
  | head hs _ ih =>
    cases Nat.lt_or_eq_of_le (leafCount_le_of_step hs) with
    | inl hlt1 =>
      cases ih with
      | inl hlt2 => exact Or.inl (Nat.lt_trans hlt1 hlt2)
      | inr heq2 =>
        rw [← heq2.1]
        exact Or.inl hlt1
    | inr heq1 =>
      cases ih with
      | inl hlt2 =>
        rw [heq1]
        exact Or.inl hlt2
      | inr heq2 =>
        exact Or.inr ⟨Eq.trans heq1 heq2.1, Nat.lt_trans heq2.2 (leftDepthSum_lt_of_step hs heq1)⟩

theorem no_step_cycle : ¬ ∃ t : STerm, StepPlus t t := by
  rintro ⟨t, hp⟩
  cases stepPlus_measure hp with
  | inl hlt => exact Nat.lt_irrefl _ hlt
  | inr heq => exact Nat.lt_irrefl _ heq.2

-- Bridge from the LO strategy to Step
theorem loPlus_stepPlus {t u : STerm} (h : LOPlus t u) : StepPlus t u := by
  induction h with
  | single hs => exact StepPlus.single (LOStep_sound hs)
  | head hs _ ih => exact StepPlus.head (LOStep_sound hs) ih

theorem loStar_leafCount_le {t u : STerm} (h : LOStar t u) : leafCount t ≤ leafCount u := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | head hs _ ih => exact Nat.le_trans (leafCount_le_of_step (LOStep_sound hs)) ih

-- Item 3, literal statement: REFUTED
def RootPinnedCapacityBound : Prop :=
  ∀ STEP_ID X Y : STerm, LOStar (STEP_ID @@ X) (STEP_ID @@ Y) → leafCount Y < leafCount STEP_ID

def RootPinnedCapacityBoundPlus : Prop :=
  ∀ STEP_ID X Y : STerm, LOPlus (STEP_ID @@ X) (STEP_ID @@ Y) → leafCount Y < leafCount STEP_ID

theorem not_rootPinnedCapacityBound : ¬ RootPinnedCapacityBound := by
  intro h
  have hlt := h S S S (LOStar.refl (S @@ S))
  exact Nat.lt_irrefl 1 hlt

theorem not_rootPinnedCapacityBoundPlus : ¬ RootPinnedCapacityBoundPlus := by
  intro h
  have hstep : LOPlus (S @@ (S @@ S @@ S @@ S)) (S @@ (S @@ S @@ (S @@ S))) :=
    LOPlus.single rfl
  have hlt := h S (S @@ S @@ S @@ S) (S @@ S @@ (S @@ S)) hstep
  exact absurd hlt (by decide)

theorem rootPinned_unbounded_witness (z : STerm) :
    LOPlus (S @@ (S @@ S @@ S @@ z)) (S @@ (S @@ z @@ (S @@ z))) :=
  LOPlus.single rfl

-- Item 3, what is actually true for a root-pinned wrapper
theorem rootPinned_leafCount_le {STEP_ID X Y : STerm}
    (h : LOStar (STEP_ID @@ X) (STEP_ID @@ Y)) : leafCount X ≤ leafCount Y := by
  have hle : leafCount (STEP_ID @@ X) ≤ leafCount (STEP_ID @@ Y) := loStar_leafCount_le h
  exact Nat.le_of_add_le_add_left hle

theorem rootPinned_measure {STEP_ID X Y : STerm}
    (h : LOPlus (STEP_ID @@ X) (STEP_ID @@ Y)) :
    leafCount X < leafCount Y ∨ (leafCount X = leafCount Y ∧ leftDepthSum Y < leftDepthSum X) := by
  have hm := stepPlus_measure (loPlus_stepPlus h)
  cases hm with
  | inl hlt =>
    exact Or.inl (Nat.lt_of_add_lt_add_left hlt)
  | inr heq =>
    have hxy : leafCount X = leafCount Y := Nat.add_left_cancel heq.1
    have hd : leftDepthSum STEP_ID + leafCount STEP_ID + leftDepthSum Y <
              leftDepthSum STEP_ID + leafCount STEP_ID + leftDepthSum X := heq.2
    exact Or.inr ⟨hxy, Nat.lt_of_add_lt_add_left hd⟩

theorem rootPinned_no_return (STEP_ID X : STerm) : ¬ LOPlus (STEP_ID @@ X) (STEP_ID @@ X) :=
  fun h => no_step_cycle ⟨STEP_ID @@ X, loPlus_stepPlus h⟩

end SCombinator