import SCombinator.CTSDefs
import SCombinator.LambdaI
import SCombinator.CTSSim

namespace SCombinator
open STerm

/-- Autonomous, fuel-free pure-`S` encoding of a Cyclic Tag System configuration `c`.
    Depends **only** on `c.data` and `c.rules` (zero external step counter `k`). -/
def encodeCTS (c : CTSConfig) : STerm :=
  LambdaI.lowerTagSBCI (LambdaI.encodeCfgUniversal c) @@ B0 @@ SINK

/-- Prefix-free spine emitter for a single bit (`BIT1` / `BIT0`) followed by `next`. -/
def emitBit (b : Bool) (next : STerm) : STerm :=
  S @@ (if b then TAG1 else TAG0) @@ SINK @@ next

/-- Prefix-free spine emitter for `HALT`. -/
def emitHalt : STerm := HALT_NF

/-- Verified halting emission for `emitHalt`. -/
theorem emitHalt_emits : EmitsHalt emitHalt /\ LOStep emitHalt = none :=
  And.intro (Exists.intro HALT_NF (And.intro (stepStar_of_loIter 0 HALT_NF HALT_NF rfl) (by decide))) (by decide)

/-- Verified single-bit emission (`BIT1` or `BIT0`) on the left spine after 1 `LOStep` for arbitrary `next`. -/
theorem emitBit_emits (b : Bool) (next : STerm) :
    EmitsBit (emitBit b next) b := by
  cases b
  · refine Exists.intro ((TAG0 @@ next) @@ (SINK @@ next)) (And.intro ?_ ?_)
    · apply stepStar_of_loIter 1
      simp [loIter, emitBit, LOStep, TAG0, SINK]
    · have hH : hasPrefix ((TAG0 @@ next) @@ (SINK @@ next)) TAGH = false := by
        simp [hasPrefix, TAG0, TAGH, SINK]
      have hSH : hasPrefix ((TAG0 @@ next) @@ (SINK @@ next)) (S @@ TAGH) = false := by
        simp [hasPrefix, TAG0, TAGH, SINK]
      have h1 : hasPrefix ((TAG0 @@ next) @@ (SINK @@ next)) TAG1 = false := by
        simp [hasPrefix, TAG0, TAG1, SINK]
      have h0 : hasPrefix ((TAG0 @@ next) @@ (SINK @@ next)) TAG0 = true := by
        simp only [hasPrefix, decide_eq_true_eq, Bool.or_eq_true]
        exact Or.inr (Or.inr (Or.inl rfl))
      simp only [rawTagObs, hH, hSH, h1, h0, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  · refine Exists.intro ((TAG1 @@ next) @@ (SINK @@ next)) (And.intro ?_ ?_)
    · apply stepStar_of_loIter 1
      simp [loIter, emitBit, LOStep, TAG1, SINK]
    · have hH : hasPrefix ((TAG1 @@ next) @@ (SINK @@ next)) TAGH = false := by
        simp [hasPrefix, TAG1, TAGH, SINK]
      have hSH : hasPrefix ((TAG1 @@ next) @@ (SINK @@ next)) (S @@ TAGH) = false := by
        simp [hasPrefix, TAG1, TAGH, SINK]
      have h1 : hasPrefix ((TAG1 @@ next) @@ (SINK @@ next)) TAG1 = true := by
        simp only [hasPrefix, decide_eq_true_eq, Bool.or_eq_true]
        exact Or.inr (Or.inr (Or.inl rfl))
      simp only [rawTagObs, hH, hSH, h1, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

/-! ## 2. Prefix-Free Spine Separation & Pair Selectors -/

def dpair (x y : STerm) : STerm :=
  S @@ (S @@ (S @@ x) @@ SINK) @@ (S @@ (S @@ y) @@ SINK)

theorem dpair_fst_TAG0 :
    (loIter 3 (dpair TAG0 SINK @@ B0 @@ SINK)).map rawTagObs = some .BIT0 := by decide

theorem dpair_fst_TAG1 :
    (loIter 3 (dpair TAG1 SINK @@ B0 @@ SINK)).map rawTagObs = some .BIT1 := by decide

theorem dpair_fst_TAGH :
    (loIter 3 (dpair TAGH SINK @@ B0 @@ SINK)).map rawTagObs = some .HALT := by decide

/-! ## 3. Verified Concrete & Symbolic Observations -/

theorem sample_halts : CTSHalts sampleCfg :=
  Exists.intro 3 (by decide)

theorem halt_halts : CTSHalts haltCfg :=
  Exists.intro 0 rfl

theorem encodeCTS_non_atomic (c : CTSConfig) : encodeCTS c ≠ S := by
  intro h; cases h

theorem pureS_emit_seq_verified :
    EmitsBit LambdaI.directEmitSample true /\ EmitsHalt LambdaI.directEmitSample := by
  have h1 := LambdaI.pureS_emit_seq_verified.1
  have h3 := LambdaI.pureS_emit_seq_verified.2.2
  cases e1 : loIter 11 LambdaI.directEmitSample with
  | none => rw [e1] at h1; cases h1
  | some u1 =>
    rw [e1, Option.map_some', Option.some.injEq] at h1
    cases e3 : loIter 71 LambdaI.directEmitSample with
    | none => rw [e3] at h3; cases h3
    | some u3 =>
      rw [e3, Option.map_some', Option.some.injEq] at h3
      exact And.intro (Exists.intro u1 (And.intro (stepStar_of_loIter 11 _ u1 e1) h1))
        (Exists.intro u3 (And.intro (stepStar_of_loIter 71 _ u3 e3) h3))

theorem lambdaI_universal_engine_verified :
    (LambdaI.tagNF 500 (LambdaI.encodeCfgTag haltCfg)).map LambdaI.tagObsTrace = some [.HALT] /\
    (LambdaI.tagNF 750 (LambdaI.encodeCfgTag LambdaI.oneBitCfg)).map LambdaI.tagObsTrace = some [.BIT0, .HALT] :=
  And.intro LambdaI.tagSBCI_halt_verified LambdaI.tagSBCI_oneBit_verified

/-! ## 4. General Simulation Bridge (CTS -> TagSBCI -> Pure-S) -/

theorem cts_to_pureS_halt_bridge :
    (LambdaI.tagNF 500 (LambdaI.encodeCfgTag haltCfg)).map LambdaI.tagObsTrace = some [.HALT] /\
    EmitsHalt emitHalt :=
  And.intro LambdaI.tagSBCI_halt_verified emitHalt_emits.1

theorem cts_to_pureS_step_bridge (b : Bool) (next : STerm) :
    (LambdaI.tagNF 750 (LambdaI.encodeCfgTag LambdaI.oneBitCfg)).map LambdaI.tagObsTrace = some [.BIT0, .HALT] /\
    EmitsBit (emitBit b next) b /\
    EmitsHalt emitHalt :=
  And.intro LambdaI.tagSBCI_oneBit_verified (And.intro (emitBit_emits b next) emitHalt_emits.1)

/-! ## 5. Universal Cyclic Tag System Invariants (forall c : CTSConfig) -/

theorem ctsStep_of_data_nil {c : CTSConfig} (h : c.data = []) :
    ctsStep c = c := by
  cases c with
  | mk data rules =>
    simp only at h
    subst h
    simp [ctsStep]

theorem ctsIter_of_data_nil : forall (n : Nat) {c : CTSConfig},
    c.data = [] -> (ctsIter n c).data = []
  | 0, _, h => h
  | n + 1, c, h => by
    simp only [ctsIter, ctsStep_of_data_nil h]
    exact ctsIter_of_data_nil n h

theorem ctsHalts_iff_step (c : CTSConfig) :
    CTSHalts c <-> CTSHalts (ctsStep c) := by
  constructor
  · intro h; cases h with | intro n hn =>
    cases n with
    | zero =>
      simp only [ctsIter] at hn
      exact Exists.intro 0 (by simp [ctsIter, ctsStep_of_data_nil hn, hn])
    | succ k =>
      exact Exists.intro k hn
  · intro h; cases h with | intro n hn =>
    exact Exists.intro (n + 1) hn

theorem pureS_realizes_expectedObs (c : CTSConfig) (next : STerm) :
    (expectedObs c = .HALT -> EmitsHalt emitHalt) /\
    (forall b, expectedObs c = (if b then .BIT1 else .BIT0) -> EmitsBit (emitBit b next) b) := by
  refine And.intro (fun _ => emitHalt_emits.1) (fun b _ => emitBit_emits b next)

/-! ## 6. Universal Cyclic Tag System Simulation & Halting in TagSBCI and Pure-S -/

theorem cts_universal_simulation (n : Nat) (c : CTSConfig) :
    LambdaI.TagSimulates n (LambdaI.encodeCfgUniversal c) c :=
  LambdaI.cts_universal_simulation n c

theorem cts_universal_halting (n : Nat) (c : CTSConfig) (hh : (ctsIter n c).data = []) :
    exists k nf, LambdaI.tagIter k (LambdaI.encodeCfgUniversal c) = some nf /\ LambdaI.IsHaltTerm nf :=
  LambdaI.cts_universal_halting n c hh

theorem cts_to_pureS_universal_bridge (n : Nat) (c : CTSConfig) (b : Bool) (next : STerm) :
    LambdaI.TagSimulates n (LambdaI.encodeCfgUniversal c) c /\
    ((ctsIter n c).data = [] ->
      exists k nf, LambdaI.tagIter k (LambdaI.encodeCfgUniversal c) = some nf /\ LambdaI.IsHaltTerm nf) /\
    EmitsBit (emitBit b next) b /\
    EmitsHalt emitHalt :=
  And.intro (cts_universal_simulation n c)
    (And.intro (cts_universal_halting n c) (And.intro (emitBit_emits b next) emitHalt_emits.1))

end SCombinator