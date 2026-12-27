# Wolfram $S$ Combinator Challenge — Lean 4 Formalization & Wolfram Language Verification

A machine-checked **Lean 4 (`v4.14.0`)** formalization and companion **Wolfram Language** verification suite investigating structural invariants, bounded-depth observer non-triviality, and synchronous parallel-innermost routing in pure $S$-combinator calculus ($S\,x\,y\,z \to x\,z\,(y\,z)$).

## Repository Structure

| File | Description |
| :--- | :--- |
| `SCombinator/Core.lean` | Pure `STerm` syntax, contextual reduction `Step`, deterministic `LOStep`, `POStep`, and bounded-depth equivalence `AgreeTo k` / `ConstantObserver`. |
| `SCombinator/Test.lean` | Executable kernel test suite for `Core.lean`. |
| `SCombinator/Impossibility.lean` | Machine-checked proofs of `leafCount` monotonicity, `leftDepthSum` strict descent on leaf-preserving steps, cycle-absence (`no_step_cycle`), and root-pinning non-return (`rootPinned_no_return`). |
| `SCombinator/ImpossibilityTest.lean` | Unit and counterexample tests for `Impossibility.lean`. |
| `SCombinator/NonTriviality.lean` | Anti-triviality proof (`constantObserver_trivial_on_leafSplit`) showing unary leaf-splitting collapses under any bounded-depth `ConstantObserver`. |
| `SCombinator/ParallelInnermost.lean` | Deterministic synchronous parallel innermost reduction (`PIStep`) and multi-step soundness (`PIStep_sound`). |
| `SCombinator/Simulation.lean` | Bounded-depth observer invariance (`rawTagObs_bounded`), kernel-checked non-erasing boolean routing (`pi_select_B0_sound`, `pi_select_B1_sound`, `pi_select_HALT_sound`), and inductive synchronous advancement (`clockStep_pi3`, `clockStep_sound`). |
| `SCombinator/Audit.lean` | Axiom audit verifying zero `sorryAx` and zero custom axioms across all 25 theorems. |
| `verify.wl` | Executable Wolfram Language script reproducing the synchronous `PIStep` reductions. |
| `paper.tex` | Publication-ready LaTeX research paper. |

## Reproducing the Verification

### 1. Lean 4 Build & Axiom Audit
```bash
lake build
lake env lean SCombinator/Audit.lean
```
All 10 build jobs complete with `-DwarningAsError=true` and zero `sorry`s.

### 2. Wolfram Language Verification
```bash
wolframscript -file verify.wl
```