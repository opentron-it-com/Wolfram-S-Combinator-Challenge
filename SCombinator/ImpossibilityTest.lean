import SCombinator.Impossibility

open SCombinator STerm

example : leafCount S = 1 := rfl
example : leftDepthSum S = 0 := rfl
example : leafCount (S @@ S) = 2 := rfl
example : leftDepthSum (S @@ S) = 1 := rfl
example : leafCount (S @@ (S @@ S)) = 3 := rfl
example : leftDepthSum (S @@ (S @@ S)) = 2 := rfl
example : leafCount (S @@ S @@ S) = 3 := rfl
example : leftDepthSum (S @@ S @@ S) = 3 := rfl
example : leafCount (S @@ S @@ S @@ S) = 4 := rfl
example : leftDepthSum (S @@ S @@ S @@ S) = 6 := rfl
example : leafCount (S @@ S @@ (S @@ S)) = 4 := rfl
example : leftDepthSum (S @@ S @@ (S @@ S)) = 4 := rfl
example : leafCount (S @@ S @@ S @@ (S @@ S @@ S)) = 6 := rfl
example : leftDepthSum (S @@ S @@ S @@ (S @@ S @@ S)) = 9 := rfl
example : leafCount (S @@ (S @@ S @@ S) @@ (S @@ (S @@ S @@ S))) = 8 := rfl
example : leftDepthSum (S @@ (S @@ S @@ S) @@ (S @@ (S @@ S @@ S))) = 12 := rfl

example : 0 < leafCount (S @@ S @@ S) := leafCount_pos _

example : leafCount (S @@ S @@ S @@ S) ≤ leafCount (S @@ S @@ (S @@ S)) :=
  leafCount_le_of_step (Step.red S S S)

example : leftDepthSum (S @@ S @@ (S @@ S)) < leftDepthSum (S @@ S @@ S @@ S) :=
  leftDepthSum_lt_of_step (Step.red S S S) rfl

example :
    Step (S @@ S @@ S @@ (S @@ S @@ S)) (S @@ (S @@ S @@ S) @@ (S @@ (S @@ S @@ S))) :=
  Step.red S S (S @@ S @@ S)
example :
    leftDepthSum (S @@ S @@ S @@ (S @@ S @@ S))
      < leftDepthSum (S @@ (S @@ S @@ S) @@ (S @@ (S @@ S @@ S))) := by decide

example : StepPlus (S @@ S @@ S @@ S) (S @@ S @@ (S @@ S)) :=
  StepPlus.single (Step.red S S S)

example : StepPlus (S @@ S @@ S @@ S @@ S) (S @@ S @@ (S @@ S @@ S)) :=
  StepPlus.head (Step.appL S (Step.red S S S)) (StepPlus.single (Step.red S (S @@ S) S))

example :
    leafCount (S @@ S @@ S @@ S) < leafCount (S @@ S @@ (S @@ S)) ∨
      (leafCount (S @@ S @@ S @@ S) = leafCount (S @@ S @@ (S @@ S)) ∧
        leftDepthSum (S @@ S @@ (S @@ S)) < leftDepthSum (S @@ S @@ S @@ S)) :=
  stepPlus_measure (StepPlus.single (Step.red S S S))

example : ¬ ∃ t : STerm, StepPlus t t := no_step_cycle
example (t : STerm) : ¬ StepPlus t t := fun h => no_step_cycle ⟨t, h⟩

example : LOStar S S := LOStar.refl S

example : LOStar (S @@ S @@ S @@ S) (S @@ S @@ (S @@ S)) :=
  LOStar.head (u := S @@ S @@ (S @@ S)) rfl (LOStar.refl _)

example : LOPlus (S @@ S @@ S @@ S) (S @@ S @@ (S @@ S)) := LOPlus.single rfl

example : LOPlus (S @@ S @@ S @@ S @@ S) (S @@ S @@ (S @@ S @@ S)) :=
  LOPlus.head (u := S @@ S @@ (S @@ S) @@ S) rfl (LOPlus.single rfl)

example : StepPlus (S @@ S @@ S @@ S) (S @@ S @@ (S @@ S)) :=
  loPlus_stepPlus (LOPlus.single rfl)

example : leafCount (S @@ S @@ S @@ S) ≤ leafCount (S @@ S @@ (S @@ S)) :=
  loStar_leafCount_le (LOStar.head (u := S @@ S @@ (S @@ S)) rfl (LOStar.refl _))

example (t : STerm) : ¬ LOPlus t t := fun h => no_step_cycle ⟨t, loPlus_stepPlus h⟩

example : ¬ RootPinnedCapacityBound := not_rootPinnedCapacityBound
example : ¬ RootPinnedCapacityBoundPlus := not_rootPinnedCapacityBoundPlus

example : LOStep (S @@ (S @@ S @@ S @@ S)) = some (S @@ (S @@ S @@ (S @@ S))) := rfl
example : ¬ (leafCount (S @@ S @@ (S @@ S)) < leafCount S) := by decide

example : ¬ RootPinnedCapacityBoundPlus := fun h =>
  absurd (h S (S @@ S @@ S @@ S) (S @@ S @@ (S @@ S)) (LOPlus.single rfl)) (by decide)

example : ¬ RootPinnedCapacityBound := fun h =>
  absurd (h S S S (LOStar.refl _)) (by decide)

example : LOPlus (S @@ S @@ (S @@ S @@ S @@ S)) (S @@ S @@ (S @@ S @@ (S @@ S))) :=
  LOPlus.single rfl
example : ¬ (leafCount (S @@ S @@ (S @@ S)) < leafCount (S @@ S)) := by decide

example (z : STerm) :
    LOPlus (S @@ (S @@ S @@ S @@ z)) (S @@ (S @@ z @@ (S @@ z))) :=
  rootPinned_unbounded_witness z
example (z : STerm) :
    leafCount (S @@ z @@ (S @@ z)) = (1 + leafCount z) + (1 + leafCount z) := rfl
example : leafCount (S @@ (S @@ S @@ S) @@ (S @@ (S @@ S @@ S))) = 8 := rfl

example : leafCount (S @@ S @@ S @@ S) ≤ leafCount (S @@ S @@ (S @@ S)) :=
  rootPinned_leafCount_le (STEP_ID := S)
    (LOStar.head (u := S @@ (S @@ S @@ (S @@ S))) rfl (LOStar.refl _))

example :
    leafCount (S @@ S @@ S @@ S) < leafCount (S @@ S @@ (S @@ S)) ∨
      (leafCount (S @@ S @@ S @@ S) = leafCount (S @@ S @@ (S @@ S)) ∧
        leftDepthSum (S @@ S @@ (S @@ S)) < leftDepthSum (S @@ S @@ S @@ S)) :=
  rootPinned_measure (STEP_ID := S) (LOPlus.single rfl)

example (STEP_ID X : STerm) : ¬ LOPlus (STEP_ID @@ X) (STEP_ID @@ X) :=
  rootPinned_no_return STEP_ID X
example : ¬ LOPlus (S @@ S) (S @@ S) := rootPinned_no_return S S