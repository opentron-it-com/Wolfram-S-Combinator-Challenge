import SCombinator.Core
import SCombinator.Impossibility
import SCombinator.NonTriviality
import SCombinator.ParallelInnermost

namespace SCombinator
open STerm

def SINK : STerm := S @@ S
def TAG0 : STerm := S @@ SINK
def TAG1 : STerm := S @@ TAG0
def TAGH : STerm := S @@ TAG1

def B0 : STerm := S @@ S @@ S
def B1 : STerm := S @@ (S @@ S @@ S)

inductive TagObs : Type where

  | BIT0 | BIT1 | HALT | NONE
  deriving DecidableEq, Repr

def rawTagObs : STerm → TagObs
  | (t @@ _) @@ _ =>
    if t == TAG0 then TagObs.BIT0
    else if t == TAG1 then TagObs.BIT1
    else if t == TAGH then TagObs.HALT
    else TagObs.NONE
  | _ => TagObs.NONE

private theorem tag_agree_eq : ∀ (k : Nat) (a c : STerm),
    (a = TAG0 ∨ a = TAG1 ∨ a = TAGH) → AgreeTo (k + 4) a c → a = c := by
  intro k a c htag hag
  rcases htag with rfl | rfl | rfl
  · cases c with
    | S => cases hag
    | app c1 c2 =>
      cases hag with
      | app h1 h2 =>
        cases c1 with
        | S =>
          cases c2 with
          | S => cases h2
          | app c21 c22 =>
            cases h2 with
            | app h21 h22 =>
              cases c21 <;> cases h21
              cases c22 <;> cases h22
              rfl
        | app _ _ => cases h1
  · cases c with
    | S => cases hag
    | app c1 c2 =>
      cases hag with
      | app h1 h2 =>
        cases c1 with
        | S =>
          cases c2 with
          | S => cases h2
          | app c21 c22 =>
            cases h2 with
            | app h21 h22 =>
              cases c21 <;> cases h21
              cases c22 with
              | S => cases h22
              | app c221 c222 =>
                cases h22 with
                | app h221 h222 =>
                  cases c221 <;> cases h221
                  cases c222 <;> cases h222
                  rfl
        | app _ _ => cases h1
  · cases c with
    | S => cases hag
    | app c1 c2 =>
      cases hag with
      | app h1 h2 =>
        cases c1 with
        | S =>
          cases c2 with
          | S => cases h2
          | app c21 c22 =>
            cases h2 with
            | app h21 h22 =>
              cases c21 <;> cases h21
              cases c22 with
              | S => cases h22
              | app c221 c222 =>
                cases h22 with
                | app h221 h222 =>
                  cases c221 <;> cases h221
                  cases c222 with
                  | S => cases h222
                  | app c2221 c2222 =>
                    cases h222 with
                    | app h2221 h2222 =>
                      cases c2221 <;> cases h2221
                      cases c2222 <;> cases h2222
                      rfl
        | app _ _ => cases h1

private theorem agreeTo_symm : ∀ (k : Nat) (t u : STerm), AgreeTo k t u → AgreeTo k u t
  | k, S, S, _ => AgreeTo.leaf k
  | _, S, _ @@ _, h => by cases h
  | _, _ @@ _, S, h => by cases h
  | 0, _ @@ _, _ @@ _, _ => AgreeTo.cut _ _ _ _
  | k + 1, a @@ b, c @@ d, AgreeTo.app ha hb =>
    AgreeTo.app (agreeTo_symm k a c ha) (agreeTo_symm k b d hb)

theorem rawTagObs_bounded (t u : STerm) (h : AgreeTo 7 t u) : rawTagObs t = rawTagObs u := by
  cases t with
  | S => cases h; rfl
  | app a b =>
    cases u with
    | S => cases h
    | app c d =>
      cases h with
      | app ha _ =>
        cases a with
        | S => cases ha; rfl
        | app a1 a2 =>
          cases c with
          | S => cases ha
          | app c1 c2 =>
            cases ha with
            | app ha1 _ =>
              by_cases ha0 : a1 = TAG0
              · have hc0 : c1 = TAG0 := (tag_agree_eq 1 a1 c1 (Or.inl ha0) ha1).symm.trans ha0
                simp only [rawTagObs, ha0, hc0]
              · by_cases ha1t : a1 = TAG1
                · have hc1 : c1 = TAG1 := (tag_agree_eq 1 a1 c1 (Or.inr (Or.inl ha1t)) ha1).symm.trans ha1t
                  simp only [rawTagObs, ha1t, hc1]
                · by_cases hah : a1 = TAGH
                  · have hch : c1 = TAGH := (tag_agree_eq 1 a1 c1 (Or.inr (Or.inr hah)) ha1).symm.trans hah
                    simp only [rawTagObs, hah, hch]
                  · have hc0 : c1 ≠ TAG0 := fun h0 => ha0 ((tag_agree_eq 1 c1 a1 (Or.inl h0) (agreeTo_symm 5 a1 c1 ha1)).symm.trans h0)
                    have hc1 : c1 ≠ TAG1 := fun h1 => ha1t ((tag_agree_eq 1 c1 a1 (Or.inr (Or.inl h1)) (agreeTo_symm 5 a1 c1 ha1)).symm.trans h1)
                    have hch : c1 ≠ TAGH := fun hh => hah ((tag_agree_eq 1 c1 a1 (Or.inr (Or.inr hh)) (agreeTo_symm 5 a1 c1 ha1)).symm.trans hh)
                    have hleft : rawTagObs ((a1 @@ a2) @@ b) = TagObs.NONE := by
                      simp [rawTagObs, ha0, ha1t, hah]
                    have hright : rawTagObs ((c1 @@ c2) @@ d) = TagObs.NONE := by
                      simp [rawTagObs, hc0, hc1, hch]
                    rw [hleft, hright]

theorem pi_select_B0 :
    PIStep (PIStep (B0 @@ TAG0 @@ TAG1)) =
      (TAG0 @@ TAG1) @@ ((S @@ TAG0) @@ TAG1) := rfl

theorem pi_select_B0_obs :
    rawTagObs (PIStep (PIStep (B0 @@ TAG0 @@ TAG1))) = TagObs.BIT0 := rfl

theorem pi_select_B1 :
    PIStep (PIStep (PIStep (B1 @@ TAG0 @@ TAG1))) =
      (TAG1 @@ (TAG0 @@ TAG1)) @@ ((S @@ TAG1) @@ (TAG0 @@ TAG1)) := rfl

theorem pi_select_B1_obs :
    rawTagObs (PIStep (PIStep (PIStep (B1 @@ TAG0 @@ TAG1)))) = TagObs.BIT1 := rfl

theorem pi_select_HALT :
    PIStep (PIStep (PIStep (B1 @@ TAG0 @@ TAGH))) =
      (TAGH @@ (TAG0 @@ TAGH)) @@ ((S @@ TAGH) @@ (TAG0 @@ TAGH)) := rfl

theorem pi_select_HALT_obs :
    rawTagObs (PIStep (PIStep (PIStep (B1 @@ TAG0 @@ TAGH)))) = TagObs.HALT := rfl

theorem pi_select_B0_sound :
    StepPlus (B0 @@ TAG0 @@ TAG1) ((TAG0 @@ TAG1) @@ ((S @@ TAG0) @@ TAG1)) :=
  StepPlus.trans (PIStep_sound _ (by decide)) (PIStep_sound _ (by decide))

theorem pi_select_B1_sound :
    StepPlus (B1 @@ TAG0 @@ TAG1) ((TAG1 @@ (TAG0 @@ TAG1)) @@ ((S @@ TAG1) @@ (TAG0 @@ TAG1))) :=
  StepPlus.trans (PIStep_sound _ (by decide))
    (StepPlus.trans (PIStep_sound _ (by decide)) (PIStep_sound _ (by decide)))

theorem pi_select_HALT_sound :
    StepPlus (B1 @@ TAG0 @@ TAGH) ((TAGH @@ (TAG0 @@ TAGH)) @@ ((S @@ TAGH) @@ (TAG0 @@ TAGH))) :=
  StepPlus.trans (PIStep_sound _ (by decide))
    (StepPlus.trans (PIStep_sound _ (by decide)) (PIStep_sound _ (by decide)))

def clockStep (next : STerm) : STerm :=
  B1 @@ SINK @@ next

def clockTower : Nat → STerm
  | 0     => TAGH
  | n + 1 => clockStep (clockTower n)

private theorem piStep_eq_of_hasRedex_false : ∀ (t : STerm), hasRedex t = false → PIStep t = t
  | S, _ => rfl
  | S @@ S, _ => rfl
  | S @@ (a @@ b), h => by
    simp only [hasRedex] at h
    simp only [PIStep, piStep_eq_of_hasRedex_false (a @@ b) h]
  | (S @@ S) @@ b, h => by
    simp only [hasRedex, Bool.false_or] at h
    simp only [PIStep, piStep_eq_of_hasRedex_false b h]
  | (S @@ (a @@ b)) @@ c, h => by
    simp only [hasRedex, Bool.false_or, Bool.or_eq_false_iff] at h
    have hab : PIStep (a @@ b) = a @@ b := piStep_eq_of_hasRedex_false (a @@ b) h.1
    have hc : PIStep c = c := piStep_eq_of_hasRedex_false c h.2
    simp only [PIStep, hab, hc]
  | ((S @@ _) @@ _) @@ _, h => by simp [hasRedex] at h
  | (((a @@ b) @@ c) @@ d) @@ z, h => by
    simp only [hasRedex, Bool.or_eq_false_iff] at h
    have hL : PIStep (((a @@ b) @@ c) @@ d) = ((a @@ b) @@ c) @@ d :=
      piStep_eq_of_hasRedex_false (((a @@ b) @@ c) @@ d) h.1
    have hz : PIStep z = z := piStep_eq_of_hasRedex_false z h.2
    simp only [PIStep, hL, hz]

theorem clockStep_pi1 (next : STerm) (hn : hasRedex next = false) :
    PIStep (clockStep next) = ((S @@ S @@ S) @@ next) @@ (SINK @@ next) := by
  simp [clockStep, B1, PIStep, hasRedex, hn, SINK]

theorem clockStep_pi2 (next : STerm) (hn : hasRedex next = false) :
    PIStep (((S @@ S @@ S) @@ next) @@ (SINK @@ next)) =
      ((S @@ next) @@ (S @@ next)) @@ (SINK @@ next) := by
  simp [PIStep, hasRedex, hn, SINK, piStep_eq_of_hasRedex_false next hn]

theorem clockStep_pi3_step (next : STerm) (hn : hasRedex next = false) :
    PIStep (((S @@ next) @@ (S @@ next)) @@ (SINK @@ next)) =
      (next @@ (SINK @@ next)) @@ ((S @@ next) @@ (SINK @@ next)) := by
  simp [PIStep, hasRedex, hn, SINK]

theorem clockStep_pi3 (next : STerm) (hn : hasRedex next = false) :
    PIStep (PIStep (PIStep (clockStep next))) =
      (next @@ (SINK @@ next)) @@ ((S @@ next) @@ (SINK @@ next)) := by
  rw [clockStep_pi1 next hn, clockStep_pi2 next hn, clockStep_pi3_step next hn]

theorem clockTower1_reaches_halt_obs :
    rawTagObs (PIStep (PIStep (PIStep (clockTower 1)))) = TagObs.HALT := rfl

theorem clockStep_sound (next : STerm) (hn : hasRedex next = false) :
    StepPlus (clockStep next)
      ((next @@ (SINK @@ next)) @@ ((S @@ next) @@ (SINK @@ next))) := by
  have hpi1 := clockStep_pi1 next hn
  have hpi2 := clockStep_pi2 next hn
  have hpi3 := clockStep_pi3_step next hn
  have h1 : clockStep next ≠ PIStep (clockStep next) := by
    intro heq; rw [hpi1] at heq; cases heq
  have h2 : (((S @@ S @@ S) @@ next) @@ (SINK @@ next)) ≠
      PIStep (((S @@ S @@ S) @@ next) @@ (SINK @@ next)) := by
    intro heq; rw [hpi2] at heq; cases heq
  have h3 : (((S @@ next) @@ (S @@ next)) @@ (SINK @@ next)) ≠
      PIStep (((S @@ next) @@ (S @@ next)) @@ (SINK @@ next)) := by
    intro heq; rw [hpi3] at heq; cases heq
  have hs1 := PIStep_sound (clockStep next) h1
  have hs2 := PIStep_sound _ h2
  have hs3 := PIStep_sound _ h3
  rw [hpi1] at hs1
  rw [hpi2] at hs2
  rw [hpi3] at hs3
  exact StepPlus.trans hs1 (StepPlus.trans hs2 hs3)

end SCombinator