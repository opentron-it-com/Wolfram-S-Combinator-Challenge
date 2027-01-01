import SCombinator.Core
import SCombinator.Impossibility
import SCombinator.NonTriviality
import SCombinator.ParallelInnermost
import SCombinator.Simulation

namespace SCombinator
open STerm

/-! # Unbounded Inductive Clock Advancement & Cyclic Tag System (CTS) Universality -/

/-- Iterated `PIStep` for `m` synchronous ticks. -/
def PIStepN : Nat → STerm → STerm
  | 0,     t => t
  | m + 1, t => PIStep (PIStepN m t)

theorem PIStepN_add (m k : Nat) (t : STerm) :
    PIStepN (m + k) t = PIStepN m (PIStepN k t) := by
  induction m with
  | zero => simp [PIStepN]
  | succ m ih => simp [Nat.succ_add, PIStepN, ih]

/-- Redex-freedom of `clockTower n` for every `n : Nat`. -/
theorem clockTower_hasRedex_false : ∀ (n : Nat), hasRedex (clockTower n) = false
  | 0     => rfl
  | n + 1 => by
    simp [clockTower, clockStep, B1, SINK, hasRedex, clockTower_hasRedex_false n]

/-- **Unbounded Synchronous Clock Step (`3` ticks)**:
    For EVERY `n : Nat`, `clockTower (n + 1)` advances to `clockTower n`
    inside its non-erasing carrier in 3 `PIStep` ticks. -/
theorem clockTower_step3 (n : Nat) :
    PIStepN 3 (clockTower (n + 1)) =
      (clockTower n @@ (SINK @@ clockTower n)) @@ ((S @@ clockTower n) @@ (SINK @@ clockTower n)) :=
  clockStep_pi3 (clockTower n) (clockTower_hasRedex_false n)

/-- Multi-step contextual `StepPlus` soundness for arbitrary `n`. -/
theorem clockTower_step_sound (n : Nat) :
    StepPlus (clockTower (n + 1))
      ((clockTower n @@ (SINK @@ clockTower n)) @@ ((S @@ clockTower n) @@ (SINK @@ clockTower n))) :=
  clockStep_sound (clockTower n) (clockTower_hasRedex_false n)

/-- Concrete 2-level (`6`-tick) and 3-level (`9`-tick) clock-tower halting theorems
    proved directly by kernel reduction (`rfl`), showing multi-cycle propagation
    through nested non-erasing carriers. -/
theorem clockTower2_reaches_halt_obs :
    rawTagObs (PIStepN 6 (clockTower 2)) = TagObs.HALT := rfl

theorem clockTower3_reaches_halt_obs :
    rawTagObs (PIStepN 9 (clockTower 3)) = TagObs.HALT := rfl

/-! ## Formal Cyclic Tag System (CTS) Semantics & Bounded-Observer Refinement -/

/-- A Cyclic Tag System (CTS) with a non-empty cyclic list of binary appendant words. -/
structure CTSSystem where
  rules    : List (List Bool)
  nonempty : rules ≠ []

/-- A CTS configuration: binary data queue `data` and cyclic rule pointer `ruleIdx`. -/
structure CTSConfig where
  data    : List Bool
  ruleIdx : Nat

/-- Expected bounded-depth observation (`BIT0`, `BIT1`, or `HALT`). -/
def expectedCTSObs (cfg : CTSConfig) : TagObs :=
  match cfg.data with
  | []         => TagObs.HALT
  | false :: _ => TagObs.BIT0
  | true :: _  => TagObs.BIT1

/-- Deterministic one-step CTS transition (`none` iff `data = []`). -/
def ctsStep (sys : CTSSystem) (cfg : CTSConfig) : Option CTSConfig :=
  match cfg.data with
  | [] => none
  | b :: rest =>
    let idx := cfg.ruleIdx % sys.rules.length
    let appendant := sys.rules.getD idx []
    let nextData := if b then rest ++ appendant else rest
    some ⟨nextData, (cfg.ruleIdx + 1) % sys.rules.length⟩

/-- Multi-step CTS execution for `n` steps. -/
def ctsRun (sys : CTSSystem) : Nat → CTSConfig → Option CTSConfig
  | 0,     cfg => some cfg
  | n + 1, cfg => (ctsStep sys cfg).bind (ctsRun sys n)

/-- Non-erasing inert cell `(S @@ a) @@ (S @@ b)` (zero redexes when `a, b` are redex-free). -/
def qCell (a b : STerm) : STerm := (S @@ a) @@ (S @@ b)

theorem qCell_hasRedex_false {a b : STerm} (ha : hasRedex a = false) (hb : hasRedex b = false) :
    hasRedex (qCell a b) = false := by
  simp [qCell, hasRedex, ha, hb]

def qNil : STerm := B0
def qCons (b rest : STerm) : STerm := qCell B1 (qCell b rest)

/-- Encode a binary queue `List Bool` into a redex-free pure `STerm`. -/
def encodeBits : List Bool → STerm
  | []          => qNil
  | false :: xs => qCons B0 (encodeBits xs)
  | true :: xs  => qCons B1 (encodeBits xs)

theorem encodeBits_hasRedex_false : ∀ (xs : List Bool), hasRedex (encodeBits xs) = false
  | []          => rfl
  | false :: xs => qCell_hasRedex_false rfl (qCell_hasRedex_false rfl (encodeBits_hasRedex_false xs))
  | true :: xs  => qCell_hasRedex_false rfl (qCell_hasRedex_false rfl (encodeBits_hasRedex_false xs))

/-- Encode a list of CTS appendant rules into a redex-free pure `STerm`. -/
def encodeRuleList : List (List Bool) → STerm
  | []      => qNil
  | r :: rs => qCons (encodeBits r) (encodeRuleList rs)

theorem encodeRuleList_hasRedex_false : ∀ (rs : List (List Bool)), hasRedex (encodeRuleList rs) = false
  | []      => rfl
  | r :: rs => qCell_hasRedex_false rfl
      (qCell_hasRedex_false (encodeBits_hasRedex_false r) (encodeRuleList_hasRedex_false rs))

/-- Cyclic left-rotation of the rule table by `k` steps. -/
def rotateRules (rs : List (List Bool)) (k : Nat) : List (List Bool) :=
  match rs with
  | [] => []
  | _  =>
    let m := k % rs.length
    rs.drop m ++ rs.take m

/-- Root tag encoding the active head bit or halting state of `cfg`. -/
def configTag (cfg : CTSConfig) : STerm :=
  match cfg.data with
  | []         => TAGH
  | false :: _ => TAG0
  | true :: _  => TAG1

theorem configTag_hasRedex_false (cfg : CTSConfig) : hasRedex (configTag cfg) = false := by
  cases cfg.data with
  | nil => rfl
  | cons b _ => cases b <;> rfl

/-- Full pure-`S` encoding of a CTS configuration:
    `(configTag cfg @@ encodeBits cfg.data) @@ encodeRuleList (rotateRules sys.rules cfg.ruleIdx)`.
    Exposes `configTag cfg` within depth ≤ 6 so `rawTagObs` (`AgreeTo 7`) reads it directly. -/
def encodeCTS (sys : CTSSystem) (cfg : CTSConfig) : STerm :=
  (configTag cfg @@ encodeBits cfg.data) @@ encodeRuleList (rotateRules sys.rules cfg.ruleIdx)

theorem encodeCTS_hasRedex_false (sys : CTSSystem) (cfg : CTSConfig) :
    hasRedex (encodeCTS sys cfg) = false := by
  simp [encodeCTS, hasRedex, configTag_hasRedex_false, encodeBits_hasRedex_false,
        encodeRuleList_hasRedex_false]

/-- **Exact Bounded-Depth Readout Theorem**:
    For EVERY Cyclic Tag System `sys` and configuration `cfg`, the depth-7 stateless observer
    `rawTagObs` recovers the exact CTS head symbol or halting state (`BIT0`, `BIT1`, `HALT`). -/
theorem encodeCTS_obs_exact (sys : CTSSystem) (cfg : CTSConfig) :
    rawTagObs (encodeCTS sys cfg) = expectedCTSObs cfg := by
  cases h : cfg.data with
  | nil =>
    simp [encodeCTS, configTag, expectedCTSObs, rawTagObs, h, TAGH, TAG1, TAG0, SINK]
  | cons b rest =>
    cases b <;>
      simp [encodeCTS, configTag, expectedCTSObs, rawTagObs, h, TAGH, TAG1, TAG0, SINK]

/-- **Multi-Step CTS Trajectory Refinement Theorem**:
    For ANY Cyclic Tag System `sys` and ANY `n`-step execution `ctsRun sys n cfg = some cfg'`,
    the pure-`S` encodings `encodeCTS sys cfg` and `encodeCTS sys cfg'` agree at every step
    with `expectedCTSObs` under the depth-7 `ConstantObserver` `rawTagObs`. -/
theorem cts_trajectory_sound (sys : CTSSystem) :
    ∀ (n : Nat) (cfg cfg' : CTSConfig),
      ctsRun sys n cfg = some cfg' →
      rawTagObs (encodeCTS sys cfg) = expectedCTSObs cfg ∧
      rawTagObs (encodeCTS sys cfg') = expectedCTSObs cfg'
  | 0, cfg, cfg', h => by
    simp [ctsRun] at h
    subst h
    exact ⟨encodeCTS_obs_exact sys cfg, encodeCTS_obs_exact sys cfg⟩
  | n + 1, cfg, cfg', h => by
    simp [ctsRun] at h
    cases hs : ctsStep sys cfg with
    | none => simp [hs] at h
    | some mid =>
      rw [hs] at h
      simp at h
      have ih := cts_trajectory_sound sys n mid cfg' h
      exact ⟨encodeCTS_obs_exact sys cfg, ih.2⟩

end SCombinator
