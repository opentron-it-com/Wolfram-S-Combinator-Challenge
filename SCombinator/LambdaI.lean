import SCombinator.CTSDefs

namespace SCombinator.LambdaI
open STerm

inductive TagSBCI : Type where
  | S : TagSBCI
  | I : TagSBCI
  | B : TagSBCI
  | C : TagSBCI
  | TAG0 : TagSBCI
  | TAG1 : TagSBCI
  | TAGH : TagSBCI
  | EMIT0 : TagSBCI
  | EMIT1 : TagSBCI
  | var : Nat → TagSBCI
  | app : TagSBCI → TagSBCI → TagSBCI
  deriving DecidableEq, Repr

inductive DBLam : Type where
  | var : Nat → DBLam
  | term : STerm → DBLam
  | lam : DBLam → DBLam
  | app : DBLam → DBLam → DBLam

inductive NamedTag : Type where
  | prim : TagSBCI → NamedTag
  | var : String → NamedTag
  | lam : String → NamedTag → NamedTag
  | app : NamedTag → NamedTag → NamedTag

inductive SKI : Type where
  | S : SKI
  | K : SKI
  | I : SKI
  | term : STerm → SKI
  | var : Nat → SKI
  | app : SKI → SKI → SKI

def TagSBCI.hasZero : TagSBCI → Bool
  | .var 0 => true
  | .app f a => f.hasZero || a.hasZero
  | _ => false

def TagSBCI.dec : TagSBCI → TagSBCI
  | .var i => .var (i - 1)
  | .app f a => .app f.dec a.dec
  | t => t

def abs0Tag : TagSBCI → TagSBCI
  | .var 0 => .I
  | .var (i + 1) => .var i
  | .app f a =>
    match f.hasZero, a.hasZero with
    | true, true => .app (.app .S (abs0Tag f)) (abs0Tag a)
    | false, true =>
      if a == .var 0 then f.dec
      else .app (.app .B f.dec) (abs0Tag a)
    | true, false => .app (.app .C (abs0Tag f)) a.dec
    | false, false => .app f.dec a.dec
  | t => t

def findIdxStr (x : String) : List String → Option Nat
  | [] => none
  | y :: ys => if x == y then some 0 else Option.map (· + 1) (findIdxStr x ys)

def NamedTag.toTag (env : List String) : NamedTag → TagSBCI
  | .prim c => c
  | .var x =>
    match findIdxStr x env with
    | some i => .var i
    | none => .I
  | .lam x b => abs0Tag (b.toTag (x :: env))
  | .app f a => .app (f.toTag env) (a.toTag env)

def compileNamed (t : NamedTag) : TagSBCI := t.toTag []

infixl:70 " @# " => NamedTag.app

def nLam (xs : List String) (b : NamedTag) : NamedTag :=
  List.foldr NamedTag.lam b xs

def nI : NamedTag := .prim .I
def nTAGH : NamedTag := .prim .TAGH
def nEMIT0 : NamedTag := .prim .EMIT0
def nEMIT1 : NamedTag := .prim .EMIT1

def pairN : NamedTag :=
  nLam ["a", "b", "f"] (.var "f" @# .var "a" @# .var "b")

def sel0N : NamedTag :=
  nLam ["x", "y", "g"] (.var "x" @# (.var "y" @# nI @# nI) @# .var "g")

def sel1N : NamedTag :=
  nLam ["x", "y", "g"] (.var "y" @# (.var "x" @# nI @# nI) @# .var "g")

def nilLN : NamedTag :=
  nLam ["onNil", "onCons", "g"] (.var "onNil" @# .var "onCons" @# .var "g")

def consLN : NamedTag :=
  nLam ["h", "t", "onNil", "onCons", "g"]
    (.var "onCons" @# .var "h" @# .var "t" @# (.var "g" @# .var "onNil"))

def appendLN : NamedTag :=
  let uApp :=
    nLam ["self", "xs", "ys", "g"]
      (.var "xs" @#
        nLam ["u", "g1", "onNil", "onCons", "g2"]
          (.var "ys" @# .var "onNil" @# .var "onCons" @#
            nLam ["v"] (.var "g1" @# (.var "u" @# (.var "g2" @# .var "v")))) @#
        nLam ["xh", "xt", "g1", "onNil", "onCons", "g2"]
          (consLN @# .var "xh" @#
            (.var "self" @# .var "self" @# .var "xt" @# .var "ys") @#
            .var "onNil" @# .var "onCons" @#
            nLam ["v"] (.var "g1" @# (.var "g2" @# .var "v"))) @#
        .var "g")
  uApp @# uApp

def appendTag : TagSBCI := compileNamed appendLN

def ctsRunTag : TagSBCI :=
  compileNamed
    (let uCts :=
      nLam ["self", "data", "rules", "g"]
        (.var "data" @#
          nLam ["u", "g1"] (.var "g1" @# .var "u") @#
          nLam ["item", "ds", "g1"]
            (.var "item" @#
              nLam ["em", "sel"]
                (.var "em" @#
                  (.var "rules" @#
                    nLam ["u", "g2"]
                      (.var "self" @# .var "self" @# .var "ds" @# nilLN @#
                        (.var "g2" @# .var "u")) @#
                    nLam ["r", "rs", "g2"]
                      (.var "sel" @#
                        nLam ["u", "g3"]
                          (.var "self" @# .var "self" @# .var "ds" @#
                            (.prim appendTag @# .var "rs" @# (consLN @# .var "r" @# nilLN)) @#
                            (.var "g3" @# .var "u")) @#
                        nLam ["u", "g3"]
                          (.var "self" @# .var "self" @#
                            (.prim appendTag @# .var "ds" @# .var "r") @#
                            (.prim appendTag @# .var "rs" @# (consLN @# .var "r" @# nilLN)) @#
                            (.var "g3" @# .var "u")) @#
                        .var "g2") @#
                    .var "g1"))) @#
          .var "g")
    uCts @# uCts)

def encodeDataTag : List Bool → TagSBCI
  | [] => compileNamed nilLN
  | b :: ds =>
    let em := if b then TagSBCI.EMIT1 else TagSBCI.EMIT0
    let sl := if b then compileNamed sel1N else compileNamed sel0N
    .app (.app (compileNamed consLN) (.app (.app (compileNamed pairN) em) sl)) (encodeDataTag ds)

def encodeRulesTag : List (List Bool) → TagSBCI
  | [] => compileNamed nilLN
  | r :: rs => .app (.app (compileNamed consLN) (encodeDataTag r)) (encodeRulesTag rs)

def encodeCfgTag (c : CTSConfig) : TagSBCI :=
  .app (.app (.app ctsRunTag (encodeDataTag c.data)) (encodeRulesTag c.rules)) .TAGH

def tagStep : TagSBCI → Option TagSBCI
  | .app .I x => some x
  | .app (.app (.app .B f) g) x => some (.app f (.app g x))
  | .app (.app (.app .C f) x) y => some (.app (.app f y) x)
  | .app (.app (.app .S f) g) x => some (.app (.app f x) (.app g x))
  | .app f a =>
    match tagStep f with
    | some f' => some (.app f' a)
    | none => Option.map (.app f) (tagStep a)
  | _ => none

def tagNF : Nat → TagSBCI → Option TagSBCI
  | 0, t => some t
  | n + 1, t =>
    match tagStep t with
    | none => some t
    | some u => tagNF n u

def tagIter : Nat → TagSBCI → Option TagSBCI
  | 0, t => some t
  | n + 1, t => (tagStep t).bind (tagIter n)

def hasTagHLeft : TagSBCI → Bool
  | .TAGH => true
  | .app f _ => hasTagHLeft f
  | _ => false

def tagObsTrace : TagSBCI → List TagObs
  | .app .EMIT0 rest => .BIT0 :: tagObsTrace rest
  | .app .EMIT1 rest => .BIT1 :: tagObsTrace rest
  | t => if hasTagHLeft t then [.HALT] else []

def K_S : STerm := S @@ (S @@ SINK @@ SINK) @@ SINK
def I_S : STerm := S @@ K_S @@ K_S
def kPure (c : STerm) : STerm := S @@ (S @@ c) @@ SINK
def kApply (a : STerm) : STerm := S @@ (S @@ SINK) @@ (S @@ (S @@ a) @@ SINK)
def val (v : STerm) : STerm := S @@ (S @@ S) @@ (S @@ (S @@ v) @@ S)
def appV (f a : STerm) : STerm :=
  S @@ (S @@ (S @@ f) @@ (S @@ (S @@ kApply a) @@ SINK)) @@ (S @@ S @@ S)

infixl:70 " @~ " => appV

def makeKInto (body : STerm) : STerm :=
  S @@ kPure (S @@ (S @@ body)) @@ kPure (kPure (kPure I_S))

def mkLam1 (body : STerm) : STerm :=
  val (S @@ (S @@ SINK) @@ kPure (kPure (kPure (makeKInto body))))

def I_v : STerm := mkLam1 B0

def dbAppV (f a : DBLam) : DBLam :=
  let tS := DBLam.term S
  let tSINK := DBLam.term SINK
  DBLam.app (DBLam.app (DBLam.app tS (DBLam.app tS f))
    (DBLam.app (DBLam.app tS (DBLam.app (DBLam.app tS (DBLam.app (DBLam.app tS tSINK) (DBLam.app (DBLam.app tS a) tSINK))) tSINK)) tSINK))
    (DBLam.term (S @@ S @@ S))

def dbVal (v : DBLam) : DBLam :=
  let tS := DBLam.term S
  DBLam.app (DBLam.app tS (DBLam.term (S @@ SINK))) (DBLam.app (DBLam.app tS (DBLam.app tS v)) tS)

def dbMkLam1 (body : DBLam) : DBLam :=
  let tS := DBLam.term S
  let tSINK := DBLam.term SINK
  let kInto :=
    DBLam.app (DBLam.app tS (DBLam.app (DBLam.app tS (DBLam.app (DBLam.app tS (DBLam.app (DBLam.app tS body) tSINK)) tSINK)) tSINK))
      (DBLam.term (kPure (kPure (kPure I_S))))
  dbVal (DBLam.app (DBLam.app tS tSINK) (DBLam.app (DBLam.app tS (DBLam.app (DBLam.app tS (DBLam.app (DBLam.app tS kInto) tSINK)) tSINK)) tSINK))

def SKI.has0 : SKI → Bool
  | .var 0 => true
  | .app f a => f.has0 || a.has0
  | _ => false

def SKI.dec : SKI → SKI
  | .var (i + 1) => .var i
  | .app f a => .app f.dec a.dec
  | t => t

def abs0SKI : SKI → SKI
  | .var 0 => .I
  | .app f a =>
    match f.has0, a.has0 with
    | false, false => .app .K (.app f.dec a.dec)
    | true, false => .app (.app .S (abs0SKI f)) (.app .K a.dec)
    | false, true => .app (.app .S (.app .K f.dec)) (abs0SKI a)
    | true, true => .app (.app .S (abs0SKI f)) (abs0SKI a)
  | x => .app .K x.dec

def DBLam.toSKI : DBLam → SKI
  | .var n => .var n
  | .term t => .term t
  | .lam b => abs0SKI b.toSKI
  | .app f a => .app f.toSKI a.toSKI

def SKI.toS : SKI → STerm
  | .S => STerm.S
  | .K => K_S
  | .I => I_S
  | .term t => t
  | .var _ => I_S
  | .app f a => f.toS @@ a.toS

def compileDB (t : DBLam) : STerm := t.toSKI.toS

def C_v : STerm :=
  let cInner := DBLam.lam (DBLam.lam (DBLam.app (DBLam.app (dbAppV (dbAppV (.var 3) (.var 1)) (.var 2)) (.var 0)) (.term SINK)))
  let cMid := DBLam.lam (DBLam.lam (DBLam.app (DBLam.app (.var 0) (dbMkLam1 cInner)) (.term SINK)))
  mkLam1 (compileDB (DBLam.lam (DBLam.lam (DBLam.app (DBLam.app (.var 0) (dbMkLam1 cMid)) (.term SINK)))))

def S_v : STerm :=
  let sInner := DBLam.lam (DBLam.lam (DBLam.app (DBLam.app (dbAppV (dbAppV (.var 3) (.var 1)) (dbAppV (.var 2) (.var 1))) (.var 0)) (.term SINK)))
  let sMid := DBLam.lam (DBLam.lam (DBLam.app (DBLam.app (.var 0) (dbMkLam1 sInner)) (.term SINK)))
  mkLam1 (compileDB (DBLam.lam (DBLam.lam (DBLam.app (DBLam.app (.var 0) (dbMkLam1 sMid)) (.term SINK)))))

def B_v : STerm :=
  let bInner := DBLam.lam (DBLam.lam (DBLam.app (DBLam.app (dbAppV (.var 3) (dbAppV (.var 2) (.var 1))) (.var 0)) (.term SINK)))
  let bMid := DBLam.lam (DBLam.lam (DBLam.app (DBLam.app (.var 0) (dbMkLam1 bInner)) (.term SINK)))
  mkLam1 (compileDB (DBLam.lam (DBLam.lam (DBLam.app (DBLam.app (.var 0) (dbMkLam1 bMid)) (.term SINK)))))

def emitBitCombinator (b : Bool) : STerm :=
  let tag := if b then TAG1 else TAG0
  val (S @@ (S @@ (S @@ tag @@ SINK)) @@ (S @@ (S @@ B0) @@ SINK))

def emitHaltV : STerm :=
  val (S @@ (S @@ (S @@ TAGH) @@ SINK))

def lowerTagSBCI : TagSBCI → STerm
  | .S => S_v
  | .I => I_v
  | .B => B_v
  | .C => C_v
  | .TAG0 => val (S @@ TAG0 @@ SINK)
  | .TAG1 => val (S @@ TAG1 @@ SINK)
  | .TAGH => emitHaltV
  | .EMIT0 => emitBitCombinator false
  | .EMIT1 => emitBitCombinator true
  | .var _ => I_v
  | .app f a => appV (lowerTagSBCI f) (lowerTagSBCI a)
def directEmitSample : STerm :=
lowerTagSBCI (.app .EMIT1 (.app .EMIT0 .TAGH)) @@ B0 @@ SINK
def oneBitCfg : CTSConfig :=
{ data := [false], rules := [[], []] }
theorem val_app_two_steps (v k : STerm) :
StepStar (val v @@ k)
(S @@ (S @@ (S @@ v) @@ S @@ k) @@ (k @@ (S @@ (S @@ v) @@ S @@ k))) :=
stepStar_of_loIter 2 _ _ rfl
theorem appV_app_three_steps (f a k : STerm) :
let k1 := S @@ (S @@ kApply a) @@ SINK @@ k
StepStar (appV f a @@ k)
(f @@ k1 @@ (k @@ k1) @@ (S @@ S @@ S @@ k)) :=
stepStar_of_loIter 3 _ _ rfl
theorem kPure_app_one_step (c x : STerm) :
StepStar (kPure c @@ x) (S @@ c @@ x @@ (SINK @@ x)) :=
stepStar_of_loIter 1 _ _ rfl
theorem kApply_app_two_steps (a vf k : STerm) :
let w := S @@ (S @@ a) @@ SINK @@ vf
StepStar (kApply a @@ vf @@ k) (SINK @@ w @@ (vf @@ w) @@ k) :=
stepStar_of_loIter 2 _ _ rfl
theorem makeKInto_app_three_steps (body x : STerm) :
let rest := kPure (kPure (kPure I_S)) @@ x
StepStar (makeKInto body @@ x)
(S @@ (S @@ body) @@ (SINK @@ x) @@ (x @@ (SINK @@ x)) @@ rest) :=
stepStar_of_loIter 3 _ _ rfl
theorem stepStar_appR_of_nf {f a a' : STerm} (hf : LOStep f = none) (hnr : ∀ x y, f ≠ S @@ x @@ y) (ha : StepStar a a') : StepStar (f @@ a) (f @@ a') := by { induction ha with | refl => exact StepStar.refl _ | @tail u v _ hstep ih => have hlo : LOStep (f @@ u) = some (f @@ v) := by { cases LOStep_app_cases f u with | inl h => rcases h with ⟨x, y, hxy, _⟩; exact absurd hxy (hnr x y) | inr hc => rw [hc, hf, stepCongr_none, hstep]; rfl }; exact StepStar.tail ih hlo }
theorem mkLam1_is_val (body : STerm) : ∃ v, mkLam1 body = val v := ⟨_, rfl⟩
theorem lowerTagSBCI_prim_is_val : ∀ (t : TagSBCI), (∀ f a, t ≠ .app f a) → ∃ v, lowerTagSBCI t = val v | .S, _ => ⟨_, rfl⟩ | .I, _ => ⟨_, rfl⟩ | .B, _ => ⟨_, rfl⟩ | .C, _ => ⟨_, rfl⟩ | .TAG0, _ => ⟨_, rfl⟩ | .TAG1, _ => ⟨_, rfl⟩ | .TAGH, _ => ⟨_, rfl⟩ | .EMIT0, _ => ⟨_, rfl⟩ | .EMIT1, _ => ⟨_, rfl⟩ | .var _, _ => ⟨_, rfl⟩ | .app f a, h => False.elim (h f a rfl)
theorem tagStep_deterministic {t u v : TagSBCI} (hu : tagStep t = some u) (hv : tagStep t = some v) : u = v := by { rw [hu] at hv; exact Option.some.inj hv }
theorem tagNF_of_step_none (n : Nat) {t : TagSBCI} (h : tagStep t = none) : tagNF n t = some t := by { cases n <;> simp [tagNF, h] }
theorem tagNF_add : ∀ (m n : Nat) (t : TagSBCI), tagNF (m + n) t = (tagNF m t).bind (tagNF n) | 0, n, t => by simp [tagNF] | m + 1, n, t => by { simp only [Nat.succ_add, tagNF]; cases hs : tagStep t with | none => simp [tagNF_of_step_none n hs] | some u => simp [tagNF_add m n u] }
theorem encodeDataTag_nil : encodeDataTag [] = compileNamed nilLN := rfl
theorem encodeDataTag_cons (b : Bool) (bs : List Bool) : encodeDataTag (b :: bs) = .app (.app (compileNamed consLN) (.app (.app (compileNamed pairN) (if b then .EMIT1 else .EMIT0)) (if b then compileNamed sel1N else compileNamed sel0N))) (encodeDataTag bs) := rfl
theorem encodeRulesTag_nil : encodeRulesTag [] = compileNamed nilLN := rfl
theorem encodeRulesTag_cons (r : List Bool) (rs : List (List Bool)) : encodeRulesTag (r :: rs) = .app (.app (compileNamed consLN) (encodeDataTag r)) (encodeRulesTag rs) := rfl
theorem tagStep_I (x : TagSBCI) : tagStep (.app .I x) = some x := rfl
theorem tagStep_B (f g x : TagSBCI) : tagStep (.app (.app (.app .B f) g) x) = some (.app f (.app g x)) := rfl
theorem tagStep_C (f x y : TagSBCI) : tagStep (.app (.app (.app .C f) x) y) = some (.app (.app f y) x) := rfl
theorem tagStep_S (f g x : TagSBCI) : tagStep (.app (.app (.app .S f) g) x) = some (.app (.app f x) (.app g x)) := rfl
theorem hasTagHLeft_app (f a : TagSBCI) : hasTagHLeft (.app f a) = hasTagHLeft f := rfl
theorem tagObsTrace_emit0 (rest : TagSBCI) : tagObsTrace (.app .EMIT0 rest) = TagObs.BIT0 :: tagObsTrace rest := by simp [tagObsTrace, hasTagHLeft]
theorem tagObsTrace_emit1 (rest : TagSBCI) : tagObsTrace (.app .EMIT1 rest) = TagObs.BIT1 :: tagObsTrace rest := by simp [tagObsTrace, hasTagHLeft]
theorem tagH_terminal (n : Nat) : tagNF n .TAGH = some .TAGH := tagNF_of_step_none n rfl
theorem tagStep_emit0 (rest : TagSBCI) : tagStep (.app .EMIT0 rest) = Option.map (.app .EMIT0) (tagStep rest) := rfl
theorem tagStep_emit1 (rest : TagSBCI) : tagStep (.app .EMIT1 rest) = Option.map (.app .EMIT1) (tagStep rest) := rfl
theorem tagNF_emit0 : ∀ (n : Nat) (rest : TagSBCI), tagNF n (.app .EMIT0 rest) = Option.map (.app .EMIT0) (tagNF n rest) | 0, rest => rfl | n + 1, rest => by { simp only [tagNF, tagStep_emit0]; cases hs : tagStep rest with | none => simp [tagNF, hs] | some u => simp [tagNF_emit0 n u] }
theorem tagNF_emit1 : ∀ (n : Nat) (rest : TagSBCI), tagNF n (.app .EMIT1 rest) = Option.map (.app .EMIT1) (tagNF n rest) | 0, rest => rfl | n + 1, rest => by { simp only [tagNF, tagStep_emit1]; cases hs : tagStep rest with | none => simp [tagNF, hs] | some u => simp [tagNF_emit1 n u] }
theorem pairN_spec (a b f : TagSBCI) : tagIter 4 (.app (.app (.app (compileNamed pairN) a) b) f) = some (.app (.app f a) b) := rfl
theorem nilLN_spec (onNil onCons g : TagSBCI) : tagIter 1 (.app (.app (.app (compileNamed nilLN) onNil) onCons) g) = some (.app (.app onNil onCons) g) := rfl
private theorem tagStep_appL_none {f a : TagSBCI} (h : tagStep (.app f a) = none) :
    tagStep f = none := by
  rw [tagStep.eq_def] at h
  split at h <;> try simp_all
  cases h1 : tagStep _ <;> simp_all

private theorem tagStep_app1_eq {x u : TagSBCI} (hx : tagStep x = none) (hI : x ≠ .I)
    (hB2 : ∀ a b, x ≠ .app (.app .B a) b) (hC2 : ∀ a b, x ≠ .app (.app .C a) b) (hS2 : ∀ a b, x ≠ .app (.app .S a) b) :
    tagStep (.app x u) = Option.map (.app x) (tagStep u) := by
  (conv => lhs; rw [tagStep.eq_def])
  simp only
  split <;> simp_all [eq_comm]

private theorem tagStep_app2_eq {x u v : TagSBCI} (hx : tagStep x = none) (hu : tagStep u = none) (hI : x ≠ .I)
    (hB1 : ∀ a, x ≠ .app .B a) (hC1 : ∀ a, x ≠ .app .C a) (hS1 : ∀ a, x ≠ .app .S a)
    (hB2 : ∀ a b, x ≠ .app (.app .B a) b) (hC2 : ∀ a b, x ≠ .app (.app .C a) b) (hS2 : ∀ a b, x ≠ .app (.app .S a) b) :
    tagStep (.app (.app x u) v) = Option.map (.app (.app x u)) (tagStep v) := by
  have h1 := tagStep_app1_eq (u := u) hx hI hB2 hC2 hS2
  rw [hu] at h1
  (conv => lhs; rw [tagStep.eq_def])
  split <;> simp_all

private theorem tagStep_app2_step {x u u' v : TagSBCI} (hx : tagStep x = none) (hu : tagStep u = some u') (hI : x ≠ .I)
    (hB1 : ∀ a, x ≠ .app .B a) (hC1 : ∀ a, x ≠ .app .C a) (hS1 : ∀ a, x ≠ .app .S a)
    (hB2 : ∀ a b, x ≠ .app (.app .B a) b) (hC2 : ∀ a b, x ≠ .app (.app .C a) b) (hS2 : ∀ a b, x ≠ .app (.app .S a) b) :
    tagStep (.app (.app x u) v) = some (.app (.app x u') v) := by
  have h1 := tagStep_app1_eq (u := u) hx hI hB2 hC2 hS2
  rw [hu] at h1
  (conv => lhs; rw [tagStep.eq_def])
  split <;> simp_all

private theorem tagStep_app3_eq {x u v w : TagSBCI} (hx : tagStep x = none) (hu : tagStep u = none) (hv : tagStep v = none)
    (hI : x ≠ .I) (hB0 : x ≠ .B) (hC0 : x ≠ .C) (hS0 : x ≠ .S)
    (hB1 : ∀ a, x ≠ .app .B a) (hC1 : ∀ a, x ≠ .app .C a) (hS1 : ∀ a, x ≠ .app .S a)
    (hB2 : ∀ a b, x ≠ .app (.app .B a) b) (hC2 : ∀ a b, x ≠ .app (.app .C a) b) (hS2 : ∀ a b, x ≠ .app (.app .S a) b) :
    tagStep (.app (.app (.app x u) v) w) = Option.map (.app (.app (.app x u) v)) (tagStep w) := by
  have h2 := tagStep_app2_eq (u := u) (v := v) hx hu hI hB1 hC1 hS1 hB2 hC2 hS2
  rw [hv] at h2
  (conv => lhs; rw [tagStep.eq_def])
  split <;> simp_all

theorem sel0N_spec (x y g : TagSBCI) (hx : tagStep x = none) (hxI : x ≠ .I)
    (hxB1 : ∀ u, x ≠ TagSBCI.app .B u) (hxC1 : ∀ u, x ≠ TagSBCI.app .C u) (hxS1 : ∀ u, x ≠ TagSBCI.app .S u)
    (hxB2 : ∀ u v, x ≠ TagSBCI.app (TagSBCI.app .B u) v) (hxC2 : ∀ u v, x ≠ TagSBCI.app (TagSBCI.app .C u) v) (hxS2 : ∀ u v, x ≠ TagSBCI.app (TagSBCI.app .S u) v) :
    tagIter 5 (.app (.app (.app (compileNamed sel0N) x) y) g) = some (.app (.app x (.app (.app y .I) .I)) g) := by
  have hs1 : tagStep (.app (.app (.app .C (.app (.app .C .I) .I)) .I) y) = some (.app (.app (.app (.app .C .I) .I) y) .I) := rfl
  have hs2 : tagStep (.app (.app (.app (.app .C .I) .I) y) .I) = some (.app (.app (.app .I y) .I) .I) := rfl
  have hs3 : tagStep (.app (.app (.app .I y) .I) .I) = some (.app (.app y .I) .I) := rfl
  simp [sel0N, compileNamed, NamedTag.toTag, abs0Tag, findIdxStr, nLam, nI,
    Nat.reduceAdd, Nat.reduceSub, TagSBCI.hasZero, TagSBCI.dec, tagIter, tagStep,
    tagStep_app2_step hx hs1 hxI hxB1 hxC1 hxS1 hxB2 hxC2 hxS2,
    tagStep_app2_step hx hs2 hxI hxB1 hxC1 hxS1 hxB2 hxC2 hxS2,
    tagStep_app2_step hx hs3 hxI hxB1 hxC1 hxS1 hxB2 hxC2 hxS2]

theorem sel1N_spec (x y g : TagSBCI) (hy : tagStep y = none) (hyI : y ≠ .I)
    (hyB1 : ∀ u, y ≠ TagSBCI.app .B u) (hyC1 : ∀ u, y ≠ TagSBCI.app .C u) (hyS1 : ∀ u, y ≠ TagSBCI.app .S u)
    (hyB2 : ∀ u v, y ≠ TagSBCI.app (TagSBCI.app .B u) v) (hyC2 : ∀ u v, y ≠ TagSBCI.app (TagSBCI.app .C u) v) (hyS2 : ∀ u v, y ≠ TagSBCI.app (TagSBCI.app .S u) v) :
    tagIter 6 (.app (.app (.app (compileNamed sel1N) x) y) g) = some (.app (.app y (.app (.app x .I) .I)) g) := by
  have hs1 : tagStep (.app (.app (.app .C (.app (.app .C .I) .I)) .I) x) = some (.app (.app (.app (.app .C .I) .I) x) .I) := rfl
  have hs2 : tagStep (.app (.app (.app (.app .C .I) .I) x) .I) = some (.app (.app (.app .I x) .I) .I) := rfl
  have hs3 : tagStep (.app (.app (.app .I x) .I) .I) = some (.app (.app x .I) .I) := rfl
  simp [sel1N, compileNamed, NamedTag.toTag, abs0Tag, findIdxStr, nLam, nI,
    Nat.reduceAdd, Nat.reduceSub, TagSBCI.hasZero, TagSBCI.dec, tagIter, tagStep,
    tagStep_app2_step hy hs1 hyI hyB1 hyC1 hyS1 hyB2 hyC2 hyS2,
    tagStep_app2_step hy hs2 hyI hyB1 hyC1 hyS1 hyB2 hyC2 hyS2,
    tagStep_app2_step hy hs3 hyI hyB1 hyC1 hyS1 hyB2 hyC2 hyS2]

theorem consLN_spec (h t onNil onCons g : TagSBCI) (hc : tagStep (.app (.app onCons h) t) = none)
    (hcB2 : ∀ u v, TagSBCI.app (TagSBCI.app onCons h) t ≠ TagSBCI.app (TagSBCI.app .B u) v)
    (hcC2 : ∀ u v, TagSBCI.app (TagSBCI.app onCons h) t ≠ TagSBCI.app (TagSBCI.app .C u) v)
    (hcS2 : ∀ u v, TagSBCI.app (TagSBCI.app onCons h) t ≠ TagSBCI.app (TagSBCI.app .S u) v) :
    tagIter 19 (.app (.app (.app (.app (.app (compileNamed consLN) h) t) onNil) onCons) g) =
      some (.app (.app (.app onCons h) t) (.app g onNil)) := by
  have hstep_da := tagStep_appL_none hc
  have hstep_d := tagStep_appL_none hstep_da
  have hnotI : onCons ≠ .I := by intro hi; subst onCons; simp [tagStep] at hc
  have hnotB0 : onCons ≠ .B := by intro hb; subst onCons; exact hcB2 h t rfl
  have hnotC0 : onCons ≠ .C := by intro hc0; subst onCons; exact hcC2 h t rfl
  have hnotS0 : onCons ≠ .S := by intro hs; subst onCons; exact hcS2 h t rfl
  have hnotB1 : ∀ u, onCons ≠ .app .B u := by intro u hu; subst onCons; simp [tagStep] at hc
  have hnotC1 : ∀ u, onCons ≠ .app .C u := by intro u hu; subst onCons; simp [tagStep] at hc
  have hnotS1 : ∀ u, onCons ≠ .app .S u := by intro u hu; subst onCons; simp [tagStep] at hc
  have hnotB2 : ∀ u v, onCons ≠ .app (.app .B u) v := by intro u v huv; subst onCons; simp [tagStep] at hc
  have hnotC2 : ∀ u v, onCons ≠ .app (.app .C u) v := by intro u v huv; subst onCons; simp [tagStep] at hc
  have hnotS2 : ∀ u v, onCons ≠ .app (.app .S u) v := by intro u v huv; subst onCons; simp [tagStep] at hc
  simp [consLN, compileNamed, NamedTag.toTag, abs0Tag, findIdxStr, nLam, nI,
    Nat.reduceAdd, Nat.reduceSub, TagSBCI.hasZero, TagSBCI.dec, tagIter, tagStep, hc,
    tagStep_app1_eq hstep_d hnotI hnotB2 hnotC2 hnotS2,
    tagStep_app2_eq hstep_d hstep_da hnotI hnotB1 hnotC1 hnotS1 hnotB2 hnotC2 hnotS2,
    tagStep_app3_eq hstep_d hstep_da hc hnotI hnotB0 hnotC0 hnotS0 hnotB1 hnotC1 hnotS1 hnotB2 hnotC2 hnotS2]

theorem pureS_emit_seq_verified :
    (loIter 11 directEmitSample).map rawTagObs = some TagObs.BIT1 ∧
    (loIter 43 directEmitSample).map rawTagObs = some TagObs.BIT0 ∧
    (loIter 71 directEmitSample).map rawTagObs = some TagObs.HALT := by decide

set_option maxRecDepth 200000 in
theorem tagSBCI_halt_verified :
    (tagNF 500 (encodeCfgTag haltCfg)).map tagObsTrace = some [TagObs.HALT] := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
theorem tagSBCI_oneBit_verified :
    (tagNF 750 (encodeCfgTag oneBitCfg)).map tagObsTrace = some [TagObs.BIT0, TagObs.HALT] := by decide

end SCombinator.LambdaI