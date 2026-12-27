/-!
# S-combinator calculus: terms, reduction, strategies, bounded observers

Zero dependencies (Lean 4 core only). No `sorry`, `axiom`, `partial`, `unsafe`,
`opaque`, `native_decide`. `LOStep` and `POStep` are structurally recursive, so
closed-term facts are provable by `rfl` / `decide`.
-/

namespace SCombinator

/-- Terms over the single combinator `S`. -/
inductive STerm : Type where
  | S   : STerm
  | app : STerm → STerm → STerm
  deriving DecidableEq, Repr

infixl:70 " @@ " => STerm.app        -- left-assoc: a @@ b @@ c = (a @@ b) @@ c

open STerm

/-! ## One-step reduction -/

/-- One-step reduction in any context. -/
inductive Step : STerm → STerm → Prop where
  | red  (x y z : STerm) : Step (S @@ x @@ y @@ z) (x @@ z @@ (y @@ z))
  | appL {t t' : STerm} (u : STerm) (h : Step t t') : Step (t @@ u) (t' @@ u)
  | appR (t : STerm) {u u' : STerm} (h : Step u u') : Step (t @@ u) (t @@ u')

/-! ## Strategies -/

/-- Leftmost-outermost step; `none` iff the term is a normal form.
    First matching clause wins. -/
def LOStep : STerm → Option STerm
  | S => none
  | S @@ x @@ y @@ z => some (x @@ z @@ (y @@ z))
  | f @@ a =>
    match LOStep f with
    | some f' => some (f' @@ a)
    | none    => (LOStep a).map (fun a' => f @@ a')

/-- Parallel outermost step: contracts every outermost redex at once; identity on
    normal forms. In the redex clause `x`, `y`, `z` are NOT reduced further. -/
def POStep : STerm → STerm
  | S => S
  | S @@ x @@ y @@ z => x @@ z @@ (y @@ z)
  | f @@ a => POStep f @@ POStep a

/-! ## Unfolding lemmas for `LOStep`

The third clause overlaps the second, so we expose it through a helper that is
abstracted over the result for the head. Every lemma here is definitional. -/

/-- Third clause of `LOStep`, abstracted over the result `LOStep f`. -/
def stepCongr (f a : STerm) : Option STerm → Option STerm
  | some f' => some (f' @@ a)
  | none    => (LOStep a).map (fun a' => f @@ a')

theorem stepCongr_some (f a f' : STerm) :
    stepCongr f a (some f') = some (f' @@ a) := rfl

theorem stepCongr_none (f a : STerm) :
    stepCongr f a none = (LOStep a).map (fun a' => f @@ a') := rfl

theorem LOStep_S : LOStep S = none := rfl

theorem LOStep_redex (x y z : STerm) :
    LOStep (S @@ x @@ y @@ z) = some (x @@ z @@ (y @@ z)) := rfl

/-- Either `f @@ a` is a root redex (clause 2), or clause 3 applies. -/
theorem LOStep_app_cases (f a : STerm) :
    (∃ x y, f = S @@ x @@ y ∧ LOStep (f @@ a) = some (x @@ a @@ (y @@ a))) ∨
      LOStep (f @@ a) = stepCongr f a (LOStep f) := by
  cases f with
  | S => exact Or.inr rfl
  | app f1 b =>
    cases f1 with
    | S => exact Or.inr rfl
    | app f2 c =>
      cases f2 with
      | S => exact Or.inl ⟨c, b, rfl, rfl⟩
      | app _ _ => exact Or.inr rfl

/-! ## Determinism, soundness, completeness -/

/-- `LOStep` is deterministic (it is a function into `Option`). -/
theorem LOStep_deterministic {t u v : STerm} :
    LOStep t = some u → LOStep t = some v → u = v :=
  fun hu hv => Option.some.inj (hu.symm.trans hv)

theorem LOStep_sound_aux (t : STerm) : ∀ u : STerm, LOStep t = some u → Step t u := by
  induction t with
  | S =>
    intro u h
    rw [LOStep_S] at h
    cases h
  | app f a ihf iha =>
    intro u h
    cases LOStep_app_cases f a with
    | inl hred =>
      obtain ⟨x, y, hxy, hlo⟩ := hred
      rw [hlo] at h
      cases h
      subst hxy
      exact Step.red x y a
    | inr hc =>
      rw [hc] at h
      cases hf : LOStep f with
      | some g =>
        rw [hf, stepCongr_some] at h
        cases h
        exact Step.appL a (ihf g hf)
      | none =>
        rw [hf, stepCongr_none] at h
        cases ha : LOStep a with
        | none =>
          rw [ha] at h
          have h' : (none : Option STerm) = some u := h
          cases h'
        | some b =>
          rw [ha] at h
          have h' : some (f @@ b) = some u := h
          cases h'
          exact Step.appR f (iha b ha)

/-- Every `LOStep` is a genuine `Step`. -/
theorem LOStep_sound {t u : STerm} : LOStep t = some u → Step t u :=
  LOStep_sound_aux t u

/-- Progress: if any step exists, `LOStep` finds one. -/
theorem LOStep_ne_none_of_step {t u : STerm} (h : Step t u) : LOStep t ≠ none := by
  induction h with
  | red x y z =>
    intro hn
    rw [LOStep_redex] at hn
    cases hn
  | @appL f _ a _ ih =>
    intro hn
    cases LOStep_app_cases f a with
    | inl hred =>
      obtain ⟨x, y, _, hlo⟩ := hred
      rw [hlo] at hn
      cases hn
    | inr hc =>
      rw [hc] at hn
      cases hf : LOStep f with
      | none => exact ih hf
      | some g =>
        rw [hf, stepCongr_some] at hn
        cases hn
  | @appR f a _ _ ih =>
    intro hn
    cases LOStep_app_cases f a with
    | inl hred =>
      obtain ⟨x, y, _, hlo⟩ := hred
      rw [hlo] at hn
      cases hn
    | inr hc =>
      rw [hc] at hn
      cases hf : LOStep f with
      | some g =>
        rw [hf, stepCongr_some] at hn
        cases hn
      | none =>
        rw [hf, stepCongr_none] at hn
        cases ha : LOStep a with
        | none => exact ih ha
        | some b =>
          rw [ha] at hn
          have hn' : some (f @@ b) = (none : Option STerm) := hn
          cases hn'

/-- `LOStep` returns `none` exactly on `Step`-normal forms. -/
theorem LOStep_eq_none_iff {t : STerm} : LOStep t = none ↔ ∀ u, ¬ Step t u := by
  refine ⟨fun hn u hs => LOStep_ne_none_of_step hs hn, fun hnf => ?_⟩
  cases h : LOStep t with
  | none => rfl
  | some v => exact absurd (LOStep_sound h) (hnf v)

/-! ## Constant (bounded-depth) observers -/

/-- `AgreeTo k t u`: `t` and `u` have the same constructor at every node of depth ≤ k.
    Root has depth 0; each `app` edge (left OR right) adds 1. -/
inductive AgreeTo : Nat → STerm → STerm → Prop where
  | leaf (k : Nat)           : AgreeTo k S S
  | cut  (a b c d : STerm)   : AgreeTo 0 (a @@ b) (c @@ d)
  | app  {k : Nat} {a b c d : STerm}
         (hl : AgreeTo k a c) (hr : AgreeTo k b d) : AgreeTo (k + 1) (a @@ b) (c @@ d)

/-- Observer whose answer depends only on nodes of depth ≤ k. `none` = no pattern matched.
    `bounded` is the formal "no unbounded spine traversal" guarantee: the head of
    `S @@ x₁ @@ … @@ xₙ` sits at depth `n`, so an observer with `k < n` cannot see it. -/
structure ConstantObserver where
  k       : Nat
  Obs     : STerm → Option Bool
  bounded : ∀ t u : STerm, AgreeTo k t u → Obs t = Obs u

/-- Root-constructor test: inspects depth 0 only. -/
def isLeafObs : STerm → Option Bool
  | S      => some true
  | _ @@ _ => some false

/-- `isLeafObs` cannot distinguish terms that agree at the root (any `k`). -/
theorem isLeafObs_agree {k : Nat} {t u : STerm} (h : AgreeTo k t u) :
    isLeafObs t = isLeafObs u := by
  cases h <;> rfl

/-- Required inhabitant: k = 0, Obs S = some true, Obs (_ @@ _) = some false. -/
def ConstantObserver.isLeaf : ConstantObserver where
  k       := 0
  Obs     := isLeafObs
  bounded := fun _ _ h => isLeafObs_agree h

end SCombinator