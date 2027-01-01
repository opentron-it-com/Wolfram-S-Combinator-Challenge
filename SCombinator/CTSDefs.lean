import SCombinator.Core
import SCombinator.Impossibility

namespace SCombinator
open STerm

structure CTSConfig where
  data  : List Bool
  rules : List (List Bool)
  deriving DecidableEq, Repr

def ctsStep (c : CTSConfig) : CTSConfig :=
  match c.data, c.rules with
  | [], _ => c
  | _, [] => c
  | b :: ds, r :: rs =>
      { data := ds ++ (if b then r else []), rules := rs ++ [r] }

def ctsIter : Nat → CTSConfig → CTSConfig
  | 0, c => c
  | n + 1, c => ctsIter n (ctsStep c)

def CTSHalts (c : CTSConfig) : Prop := ∃ n, (ctsIter n c).data = []

inductive TagObs | BIT0 | BIT1 | HALT | NONE
  deriving DecidableEq, Repr

def expectedObs (c : CTSConfig) : TagObs :=
  match c.data with
  | []         => .HALT
  | false :: _ => .BIT0
  | true  :: _ => .BIT1

def SINK : STerm := S @@ S
def B0 : STerm := S @@ S @@ S
def B1 : STerm := S @@ (S @@ S @@ S)

def TAG0 : STerm := S @@ (S @@ SINK) @@ (S @@ SINK)
def TAG1 : STerm := S @@ (S @@ SINK) @@ (S @@ (S @@ SINK))
def TAGH : STerm := S @@ (S @@ (S @@ SINK)) @@ (S @@ SINK)
def HALT_NF : STerm := S @@ TAGH @@ (S @@ B0 @@ (S @@ B0))

theorem TAGH_normal_form : LOStep TAGH = none := by decide
theorem HALT_NF_normal_form : LOStep HALT_NF = none := by decide

def hasPrefix : STerm → STerm → Bool
  | S, p => decide (S = p)

  | t@(l @@ _), p => decide (t = p) || hasPrefix l p

def rawTagObs (t : STerm) : TagObs :=
  if hasPrefix t (S @@ TAGH) || hasPrefix t TAGH then .HALT
  else if hasPrefix t TAG1 then .BIT1
  else if hasPrefix t TAG0 then .BIT0
  else .NONE

theorem TAGH_obs_halt : rawTagObs TAGH = .HALT := by decide
theorem HALT_NF_obs_halt : rawTagObs HALT_NF = .HALT := by decide

inductive StepStar : STerm → STerm → Prop where
  | refl (t : STerm) : StepStar t t
  | tail {t u v : STerm} : StepStar t u → LOStep u = some v → StepStar t v

inductive LOStepPlus : STerm → STerm → Prop where
  | single {t u : STerm} : LOStep t = some u → LOStepPlus t u
  | tail {t u v : STerm} : LOStepPlus t u → LOStep u = some v → LOStepPlus t v

def EmitsHalt (t : STerm) : Prop := ∃ u, StepStar t u ∧ rawTagObs u = .HALT
def EmitsBit (t : STerm) (b : Bool) : Prop :=
  ∃ u, StepStar t u ∧ rawTagObs u = (if b then .BIT1 else .BIT0)

theorem StepStar.trans {t u v : STerm} (h1 : StepStar t u) (h2 : StepStar u v) : StepStar t v := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact StepStar.tail ih hs

theorem LOStepPlus.toStar {t u : STerm} (h : LOStepPlus t u) : StepStar t u := by
  induction h with
  | single hs => exact StepStar.tail (StepStar.refl _) hs
  | tail _ hs ih => exact StepStar.tail ih hs

theorem EmitsHalt_of_obs (t : STerm) (h : rawTagObs t = .HALT) : EmitsHalt t :=
  ⟨t, StepStar.refl t, h⟩

theorem EmitsHalt_of_step {t u : STerm} (hs : StepStar t u) (h : EmitsHalt u) : EmitsHalt t :=
  let ⟨v, hv, ho⟩ := h
  ⟨v, hs.trans hv, ho⟩

def loNF : Nat → STerm → Option STerm
  | 0, _ => none
  | n + 1, t =>
    match LOStep t with
    | none => some t
    | some u => loNF n u

theorem stepStar_of_loNF : ∀ (n : Nat) (t u : STerm),
    loNF n t = some u → StepStar t u
  | 0, _, _, h => by simp [loNF] at h
  | n + 1, t, u, h => by
    simp only [loNF] at h
    cases h1 : LOStep t with
    | none => rw [h1] at h; simp at h; rw [h]; exact StepStar.refl u
    | some v => rw [h1] at h; exact StepStar.trans (StepStar.tail (StepStar.refl t) h1) (stepStar_of_loNF n v u h)

def loIter : Nat → STerm → Option STerm
  | 0, t => some t
  | n + 1, t => (LOStep t).bind (loIter n)

theorem stepStar_of_loIter : ∀ (n : Nat) (t u : STerm),
    loIter n t = some u → StepStar t u
  | 0, t, u, h => by
    simp only [loIter, Option.some.injEq] at h
    rw [h]; exact StepStar.refl u
  | n + 1, t, u, h => by
    simp only [loIter] at h
    cases h1 : LOStep t with
    | none => rw [h1] at h; cases h
    | some v =>
      rw [h1] at h
      exact StepStar.trans (StepStar.tail (StepStar.refl t) h1) (stepStar_of_loIter n v u h)

def sampleCfg : CTSConfig := ⟨[true, false], [[false], []]⟩
def haltCfg   : CTSConfig := ⟨[], [[false], []]⟩

end SCombinator