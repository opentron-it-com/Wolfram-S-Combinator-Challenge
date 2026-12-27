import SCombinator.Core

open SCombinator STerm

/-! ## Notation: `@@` is left-associative application -/

example : S @@ S @@ S = (S @@ S) @@ S := rfl
example : S @@ S @@ S = STerm.app (STerm.app S S) S := rfl
example : S @@ S @@ S ≠ S @@ (S @@ S) := by decide

/-! ## LOStep: normal forms return `none` -/

example : LOStep S = none := rfl
example : LOStep (S @@ S) = none := rfl
example : LOStep (S @@ S @@ S) = none := rfl
example : LOStep (S @@ S @@ (S @@ S @@ S)) = none := rfl

/-! ## LOStep: root redex, context rules, strategy -/

-- Root redex: S x y z ↦ x z (y z).
example : LOStep (S @@ S @@ S @@ S) = some (S @@ S @@ (S @@ S)) := rfl
example : LOStep (S @@ S @@ S @@ S) ≠ none := by decide

-- Outermost: the root redex fires even though `x` is itself a redex; `x` is copied unreduced.
example :
    LOStep (S @@ (S @@ S @@ S @@ S) @@ S @@ S)
      = some ((S @@ S @@ S @@ S) @@ S @@ (S @@ S)) := rfl

-- Four arguments: the root is NOT a redex; the redex is the 3-argument prefix (function side).
example :
    LOStep (S @@ S @@ S @@ S @@ S) = some (S @@ S @@ (S @@ S) @@ S) := rfl

-- Argument side: only reached when the function side is normal.
example :
    LOStep (S @@ (S @@ S @@ S @@ S)) = some (S @@ (S @@ S @@ (S @@ S))) := rfl

-- Leftmost: two disjoint redexes, only the left one is contracted.
example :
    LOStep (S @@ (S @@ S @@ S @@ S) @@ (S @@ S @@ S @@ S))
      = some (S @@ (S @@ S @@ (S @@ S)) @@ (S @@ S @@ S @@ S)) := rfl

-- Two LO steps reach a normal form.
example :
    (LOStep (S @@ S @@ S @@ S @@ S)).bind LOStep
      = some (S @@ S @@ (S @@ S @@ S)) := rfl

/-! ## POStep -/

example : POStep S = S := rfl
example : POStep (S @@ S @@ S) = S @@ S @@ S := rfl
example : POStep (S @@ S @@ S @@ S) = S @@ S @@ (S @@ S) := rfl

-- Parallel: both disjoint outermost redexes fire (contrast with the leftmost test above).
example :
    POStep (S @@ (S @@ S @@ S @@ S) @@ (S @@ S @@ S @@ S))
      = S @@ (S @@ S @@ (S @@ S)) @@ (S @@ S @@ (S @@ S)) := rfl

-- Outermost only: the inner redex in `x` is NOT contracted in the same step.
example :
    POStep (S @@ (S @@ S @@ S @@ S) @@ S @@ S)
      = (S @@ S @@ S @@ S) @@ S @@ (S @@ S) := rfl

-- Three parallel steps reach the same normal form as LOStep; the third is the identity.
example :
    POStep (POStep (POStep (S @@ S @@ S @@ S @@ S)))
      = S @@ S @@ (S @@ S @@ S) := rfl

/-! ## Step constructors and the three theorems -/

example : Step (S @@ S @@ S @@ S) (S @@ S @@ (S @@ S)) := Step.red S S S

example : Step (S @@ S @@ S @@ S @@ S) (S @@ S @@ (S @@ S) @@ S) :=
  Step.appL S (Step.red S S S)

example : Step (S @@ (S @@ S @@ S @@ S)) (S @@ (S @@ S @@ (S @@ S))) :=
  Step.appR S (Step.red S S S)

example : Step (S @@ S @@ S @@ S) (S @@ S @@ (S @@ S)) :=
  LOStep_sound rfl

example : ∀ u, ¬ Step (S @@ S @@ S) u :=
  (LOStep_eq_none_iff (t := S @@ S @@ S)).mp rfl

example (t u v : STerm) (hu : LOStep t = some u) (hv : LOStep t = some v) : u = v :=
  LOStep_deterministic hu hv

example (u : STerm) (h : LOStep (S @@ S @@ S @@ S) = some u) :
    u = S @@ S @@ (S @@ S) :=
  LOStep_deterministic h rfl

/-! ## AgreeTo: depth-bounded agreement -/

example : AgreeTo 5 S S := AgreeTo.leaf 5

-- Depth 0 sees only the root constructor, not the spine length.
example : AgreeTo 0 (S @@ S) (S @@ S @@ S) := AgreeTo.cut S S (S @@ S) S

example : AgreeTo 1 (S @@ S @@ S) (S @@ S @@ S @@ S) :=
  AgreeTo.app (AgreeTo.cut S S (S @@ S) S) (AgreeTo.leaf 0)

-- A root redex and a non-root-redex agree to depth 2 (contract rule 5).
example : AgreeTo 2 (S @@ S @@ S @@ S) (S @@ S @@ S @@ S @@ S) :=
  AgreeTo.app
    (AgreeTo.app (AgreeTo.cut S S (S @@ S) S) (AgreeTo.leaf 0))
    (AgreeTo.leaf 1)

/-! ## ConstantObserver -/

example : ConstantObserver.isLeaf.k = 0 := rfl
example : ConstantObserver.isLeaf.Obs S = some true := rfl
example : ConstantObserver.isLeaf.Obs (S @@ S) = some false := rfl
example : ConstantObserver.isLeaf.Obs (S @@ S @@ S @@ S) = some false := rfl

-- `bounded` at k = 0: terms that share only the root constructor are indistinguishable.
example :
    ConstantObserver.isLeaf.Obs (S @@ S)
      = ConstantObserver.isLeaf.Obs (S @@ S @@ S @@ S) :=
  ConstantObserver.isLeaf.bounded _ _ (AgreeTo.cut S S (S @@ S @@ S) S)

-- Field shape: `bounded` is exactly "AgreeTo k → equal observations".
example (o : ConstantObserver) (t u : STerm) (h : AgreeTo o.k t u) :
    o.Obs t = o.Obs u :=
  o.bounded t u h

-- No observer with k = 2 can tell a root redex from a term whose root is not a redex.
example (obs : STerm → Option Bool)
    (hb : ∀ t u : STerm, AgreeTo 2 t u → obs t = obs u) :
    (ConstantObserver.mk 2 obs hb).Obs (S @@ S @@ S @@ S)
      = (ConstantObserver.mk 2 obs hb).Obs (S @@ S @@ S @@ S @@ S) :=
  (ConstantObserver.mk 2 obs hb).bounded _ _
    (AgreeTo.app
      (AgreeTo.app (AgreeTo.cut S S (S @@ S) S) (AgreeTo.leaf 0))
      (AgreeTo.leaf 1))