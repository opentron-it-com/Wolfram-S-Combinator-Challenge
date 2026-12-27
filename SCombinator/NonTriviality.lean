import SCombinator.Core

namespace SCombinator
open STerm

/-- Trivial unary leaf-splitting tree system (the Wen/Alexander triviality baseline). -/
inductive LeafTerm : Type where
  | leaf : LeafTerm
  | node : LeafTerm → LeafTerm → LeafTerm
  deriving DecidableEq, Repr

/-- Parallel leaf-splitting rewrite step: every leaf splits into `node leaf leaf`. -/
def leafStep : LeafTerm → LeafTerm
  | LeafTerm.leaf     => LeafTerm.node LeafTerm.leaf LeafTerm.leaf
  | LeafTerm.node a b => LeafTerm.node (leafStep a) (leafStep b)

/-- Iterated `leafStep` for `n` steps. -/
def leafStepN : Nat → LeafTerm → LeafTerm
  | 0,     t => t
  | n + 1, t => leafStep (leafStepN n t)

/-- Canonical embedding of `LeafTerm` into pure `STerm` (`leaf ↦ S`, `node a b ↦ a @@ b`). -/
def embedLeaf : LeafTerm → STerm
  | LeafTerm.leaf     => S
  | LeafTerm.node a b => embedLeaf a @@ embedLeaf b

/-- Bounded-depth root agreement on `LeafTerm`. -/
inductive LeafAgreeTo : Nat → LeafTerm → LeafTerm → Prop where
  | leaf (k : Nat) : LeafAgreeTo k LeafTerm.leaf LeafTerm.leaf
  | cut (a b c d : LeafTerm) : LeafAgreeTo 0 (LeafTerm.node a b) (LeafTerm.node c d)
  | node {k : Nat} {a b c d : LeafTerm} :
      LeafAgreeTo k a c → LeafAgreeTo k b d →
      LeafAgreeTo (k + 1) (LeafTerm.node a b) (LeafTerm.node c d)

/-- Soundness & completeness of `embedLeaf` with respect to `AgreeTo k`. -/
theorem embedLeaf_agree_iff :
    ∀ (k : Nat) (t u : LeafTerm), AgreeTo k (embedLeaf t) (embedLeaf u) ↔ LeafAgreeTo k t u
  | k, LeafTerm.leaf, LeafTerm.leaf =>
    ⟨fun _ => LeafAgreeTo.leaf k, fun _ => AgreeTo.leaf k⟩
  | _, LeafTerm.leaf, LeafTerm.node _ _ =>
    Iff.intro (fun h => by cases h) (fun h => by cases h)
  | _, LeafTerm.node _ _, LeafTerm.leaf =>
    Iff.intro (fun h => by cases h) (fun h => by cases h)
  | 0, LeafTerm.node a b, LeafTerm.node c d =>
    ⟨fun _ => LeafAgreeTo.cut a b c d, fun _ => AgreeTo.cut _ _ _ _⟩
  | k + 1, LeafTerm.node a b, LeafTerm.node c d =>
    ⟨fun h =>
      match h with
      | AgreeTo.app ha hb =>
        LeafAgreeTo.node ((embedLeaf_agree_iff k a c).mp ha) ((embedLeaf_agree_iff k b d).mp hb),
     fun h =>
      match h with
      | LeafAgreeTo.node ha hb =>
        AgreeTo.app ((embedLeaf_agree_iff k a c).mpr ha) ((embedLeaf_agree_iff k b d).mpr hb)⟩

/-- Helper: `leafStep` commutes with `leafStepN`. -/
private theorem leafStep_leafStepN : ∀ (n : Nat) (t : LeafTerm),
    leafStep (leafStepN n t) = leafStepN n (leafStep t)
  | 0,     _ => rfl
  | n + 1, t => congrArg leafStep (leafStep_leafStepN n t)

/-- Helper: `leafStepN` distributes over `LeafTerm.node`. -/
private theorem leafStepN_node : ∀ (n : Nat) (a b : LeafTerm),
    leafStepN n (LeafTerm.node a b) = LeafTerm.node (leafStepN n a) (leafStepN n b)
  | 0,     _, _ => rfl
  | n + 1, a, b => congrArg leafStep (leafStepN_node n a b)

/-- Key Collapse Theorem: after `n ≥ k + 1` steps of `leafStep`, ANY two `LeafTerm`s
    become indistinguishable up to depth `k` from the root. -/
theorem leafStepN_collapse :
    ∀ (k n : Nat) (t u : LeafTerm), k < n → LeafAgreeTo k (leafStepN n t) (leafStepN n u)
  | 0, n + 1, t, u, _ => by
    show LeafAgreeTo 0 (leafStep (leafStepN n t)) (leafStep (leafStepN n u))
    cases leafStepN n t <;> cases leafStepN n u <;> exact LeafAgreeTo.cut _ _ _ _
  | k + 1, n + 1, t, u, hlt => by
    have hkn : k < n := Nat.lt_of_succ_lt_succ hlt
    show LeafAgreeTo (k + 1) (leafStep (leafStepN n t)) (leafStep (leafStepN n u))
    rw [leafStep_leafStepN n t, leafStep_leafStepN n u]
    cases t <;> cases u
    · simp only [leafStep, leafStepN_node]
      exact LeafAgreeTo.node (leafStepN_collapse k n _ _ hkn) (leafStepN_collapse k n _ _ hkn)
    · simp only [leafStep, leafStepN_node]
      exact LeafAgreeTo.node (leafStepN_collapse k n _ _ hkn) (leafStepN_collapse k n _ _ hkn)
    · simp only [leafStep, leafStepN_node]
      exact LeafAgreeTo.node (leafStepN_collapse k n _ _ hkn) (leafStepN_collapse k n _ _ hkn)
    · simp only [leafStep, leafStepN_node]
      exact LeafAgreeTo.node (leafStepN_collapse k n _ _ hkn) (leafStepN_collapse k n _ _ hkn)

/-- Anti-Triviality Theorem for `ConstantObserver`: for ANY bounded-depth observer `O`
    and ANY `n > O.k`, `O` yields the exact same output on every embedded `LeafTerm` input. -/
theorem constantObserver_trivial_on_leafSplit (O : ConstantObserver) (n : Nat) (hn : O.k < n)
    (t u : LeafTerm) :
    O.Obs (embedLeaf (leafStepN n t)) = O.Obs (embedLeaf (leafStepN n u)) :=
  O.bounded _ _ ((embedLeaf_agree_iff O.k _ _).mpr (leafStepN_collapse O.k n t u hn))

end SCombinator