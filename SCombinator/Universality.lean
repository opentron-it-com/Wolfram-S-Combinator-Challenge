import SCombinator.Core
import SCombinator.Impossibility

namespace SCombinator
open STerm

def I_ID    : STerm := S @@ S @@ S
def SINK_ID : STerm := S @@ S
def B0_ID   : STerm := S @@ S @@ S
def B1_ID   : STerm := S @@ (S @@ S @@ S)
def U_ID    : STerm := S @@ I_ID @@ I_ID

def pairNode (a b : STerm) : STerm := S @@ (S @@ a) @@ (S @@ b)
def nilCell : STerm := B0_ID
def consCell (h t : STerm) : STerm := pairNode B1_ID (pairNode h t)

theorem StepPlus.trans {t u v : STerm} (h1 : StepPlus t u) (h2 : StepPlus u v) : StepPlus t v := by
  induction h1 with
  | single hs => exact StepPlus.head hs h2
  | head hs _ ih => exact StepPlus.head hs (ih h2)

theorem StepPlus.appL {t t' : STerm} (h : StepPlus t t') (u : STerm) : StepPlus (t @@ u) (t' @@ u) := by
  induction h with
  | single hs => exact StepPlus.single (Step.appL u hs)
  | head hs _ ih => exact StepPlus.head (Step.appL u hs) ih

/-- Non-erasing constant combinator `K_S c`:
    When applied to `x`, `K_S c @@ x` reduces in 2 steps to `(c @@ x) @@ (S @@ c @@ x)`,
    routing `c` to the active head spine without erasing `c` or `x`. -/
def K_S (c : STerm) : STerm := B0_ID @@ c

theorem K_S_reduces (c x : STerm) :
    StepPlus (K_S c @@ x) ((c @@ x) @@ (S @@ c @@ x)) := by
  -- B0_ID = S @@ S @@ S
  -- Step 1: ((S @@ S @@ S) @@ c) @@ x → (((S @@ c) @@ (S @@ c)) @@ x)
  have s1 : Step (K_S c @@ x) (((S @@ c) @@ (S @@ c)) @@ x) :=
    Step.appL x (Step.red S S c)
  -- Step 2: (((S @@ c) @@ (S @@ c)) @@ x) → (c @@ x) @@ ((S @@ c) @@ x)
  have s2 : Step (((S @@ c) @@ (S @@ c)) @@ x) ((c @@ x) @@ (S @@ c @@ x)) :=
    Step.red c (S @@ c) x
  exact StepPlus.head s1 (StepPlus.single s2)

/-- Non-erasing `S`-combinator lifting: `(S @@ f @@ g) @@ x → (f @@ x) @@ (g @@ x)`. -/
theorem S_lifts (f g x : STerm) :
    StepPlus ((S @@ f @@ g) @@ x) ((f @@ x) @@ (g @@ x)) :=
  StepPlus.single (Step.red f g x)

/-- Non-erasing `I`-combinator: `I_ID @@ x → (S @@ x) @@ (S @@ x)`. -/
theorem I_S_reduces (x : STerm) :
    StepPlus (I_ID @@ x) ((S @@ x) @@ (S @@ x)) :=
  StepPlus.single (Step.red S S x)

/-- `B1_ID` 2-argument routing lemma:
    `B1_ID @@ p @@ q →⁺ (q @@ (p @@ q)) @@ (S @@ q @@ (p @@ q))` -/
theorem B1_ID_routes (p q : STerm) :
    StepPlus (B1_ID @@ p @@ q) ((q @@ (p @@ q)) @@ (S @@ q @@ (p @@ q))) := by
  have s1 : Step (B1_ID @@ p @@ q) (((S @@ S @@ S) @@ q) @@ (p @@ q)) :=
    Step.red (S @@ S @@ S) p q
  exact StepPlus.head s1 (K_S_reduces q (p @@ q))

/-- `consCell h t` 2-continuation dispatch lemma:
    `consCell h t @@ onNil @@ onCons` places `onCons` at the active spine
    while preserving `h`, `t`, and `onNil` without erasure. -/
theorem consCell_dispatch (h t onNil onCons : STerm) :
    StepPlus (consCell h t @@ onNil @@ onCons)
      (((((pairNode h t) @@ ((S @@ B1_ID @@ onNil) @@ (S @@ (pairNode h t) @@ onNil))) @@
        (S @@ (pairNode h t) @@ ((S @@ B1_ID @@ onNil) @@ (S @@ (pairNode h t) @@ onNil)))) @@
        onCons)) := by
  -- Step 1: contract `pairNode B1_ID (pairNode h t) @@ onNil`
  have s1 : Step (consCell h t @@ onNil @@ onCons)
      (((S @@ B1_ID @@ onNil) @@ (S @@ (pairNode h t) @@ onNil)) @@ onCons) :=
    Step.appL onCons (Step.red (S @@ B1_ID) (S @@ pairNode h t) onNil)
  -- Step 2: contract root `S @@ B1_ID @@ onNil @@ ...`
  let R := S @@ (pairNode h t) @@ onNil
  have s2 : Step (((S @@ B1_ID @@ onNil) @@ R) @@ onCons)
      (((B1_ID @@ R) @@ (onNil @@ R)) @@ onCons) :=
    Step.appL onCons (Step.red B1_ID onNil R)
  -- Step 3..4: route `R` via `B1_ID` inside the left spine
  have s34 := StepPlus.appL (B1_ID_routes R (onNil @@ R)) onCons
  exact StepPlus.head s1 (StepPlus.head s2 s34)

end SCombinator
