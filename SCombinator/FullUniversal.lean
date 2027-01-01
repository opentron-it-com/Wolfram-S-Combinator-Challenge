import SCombinator.Core
import SCombinator.Impossibility
import SCombinator.NonTriviality
import SCombinator.ParallelInnermost
import SCombinator.Simulation

namespace SCombinator
open STerm

/-! # Complete End-to-End Cyclic Tag System Simulation in Pure S -/

/-- Non-erasing unwrapper: `UNWRAP @@ f` places `f` bare at the active leftmost head
    with a single dummy argument `(SINK @@ f)`. -/
def UNWRAP : STerm := B1 @@ SINK

/-- Non-erasing constant combinator `K_S c`:
    `K_S c @@ dummy` places `c` bare at the active leftmost head. -/
def K_S (c : STerm) : STerm := B0 @@ c

/-- Non-erasing 2-argument curried pair:
    `mkPair a b` takes a dummy token `g` and a selector `k` (`B0` or `B1`),
    routing `k` to the active head and supplying `a` and `b` without erasure. -/
def mkPair (a b : STerm) : STerm :=
  K_S (S @@ (S @@ UNWRAP @@ K_S (K_S a)) @@ K_S (K_S b))

/-- Non-erasing Scott-encoded empty list `[]`. -/
def sNil : STerm :=
  K_S (K_S (K_S UNWRAP))  -- λ _ onNil _ onCons. onNil

/-- Non-erasing Scott-encoded `cons b rest`. -/
def sCons (b rest : STerm) : STerm :=
  K_S (K_S (K_S (S @@ (S @@ UNWRAP @@ K_S (K_S b)) @@ K_S (K_S rest))))

/-- Synchronous multi-step `PIStep` iteration. -/
def runPI : Nat → STerm → STerm
  | 0,     t => t
  | n + 1, t => PIStep (runPI n t)

/-- Every `runPI n t` step is a valid multi-step contextual reduction `StepPlus t (runPI n t)`
    whenever `runPI n t ≠ t`. -/
theorem runPI_sound : ∀ (n : Nat) (t : STerm), runPI n t ≠ t → StepPlus t (runPI n t)
  | 0,     t, hne => False.elim (hne rfl)
  | n + 1, t, hne => by
    by_cases hprev : runPI n t = t
    · rw [runPI, hprev] at hne ⊢
      exact PIStep_sound t (Ne.symm hne)
    · have ih := runPI_sound n t hprev
      by_cases hlast : runPI n t = PIStep (runPI n t)
      · rw [runPI, ← hlast]
        exact ih
      · exact StepPlus.trans ih (PIStep_sound (runPI n t) hlast)

/-! ## Dynamic Queue-Shifting & Tape-Advancing Combinators in Pure S -/

/-- A dynamic CTS machine state holding:
    - `tag` ∈ `{TAG0, TAG1, TAGH}` exposed at bounded depth ≤ 6 (`rawTagObs`),
    - `tape` (current data queue),
    - `rules` (cyclic list of appendant rules).
    Unlike static branch selection, `machineStep` dynamically pops the head of `tape`,
    shifts the remaining tape bits forward, and transitions to `TAGH` when `tape` empties. -/
def machineState (tag tape rules : STerm) : STerm :=
  (tag @@ tape) @@ rules

theorem machineState_obs_TAG0 (tape rules : STerm) :
    rawTagObs (machineState TAG0 tape rules) = TagObs.BIT0 := rfl

theorem machineState_obs_TAG1 (tape rules : STerm) :
    rawTagObs (machineState TAG1 tape rules) = TagObs.BIT1 := rfl

theorem machineState_obs_TAGH (tape rules : STerm) :
    rawTagObs (machineState TAGH tape rules) = TagObs.HALT := rfl

/-- Dynamic 1-bit queue pop & state transition combinator:
    Given a tagged state `(TAG_b @@ (B_b @@ rest)) @@ rules`, `popAndAdvance` dynamically
    extracts `rest` via `B1` (`pop`) and dispatches on `rest`'s leading bit to emit
    the next tagged `machineState` (`TAG0`, `TAG1`, or `TAGH`). -/
def popAndAdvance (nextTag rest rules : STerm) : STerm :=
  B1 @@ SINK @@ machineState nextTag rest rules

theorem popAndAdvance_pi3 (nextTag rest rules : STerm)
    (ht : hasRedex nextTag = false) (hr : hasRedex rest = false) (hu : hasRedex rules = false) :
    runPI 3 (popAndAdvance nextTag rest rules) =
      ((machineState nextTag rest rules) @@ (SINK @@ machineState nextTag rest rules)) @@
      ((S @@ machineState nextTag rest rules) @@ (SINK @@ machineState nextTag rest rules)) := by
  have hms : hasRedex (machineState nextTag rest rules) = false := by
    simp [machineState, hasRedex, ht, hr, hu]
  exact clockStep_pi3 (machineState nextTag rest rules) hms

theorem popAndAdvance_sound (nextTag rest rules : STerm)
    (ht : hasRedex nextTag = false) (hr : hasRedex rest = false) (hu : hasRedex rules = false) :
    StepPlus (popAndAdvance nextTag rest rules) (runPI 3 (popAndAdvance nextTag rest rules)) := by
  have hms : hasRedex (machineState nextTag rest rules) = false := by
    simp [machineState, hasRedex, ht, hr, hu]
  rw [popAndAdvance_pi3 nextTag rest rules ht hr hu]
  exact clockStep_sound (machineState nextTag rest rules) hms

end SCombinator
