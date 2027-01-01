import SCombinator.LambdaI

namespace SCombinator.LambdaI

def spineStep : TagSBCI → Option TagSBCI
  | .app .I x => some x
  | .app (.app (.app .B f) g) x => some (.app f (.app g x))
  | .app (.app (.app .C f) g) x => some (.app (.app f x) g)
  | .app (.app (.app .S f) g) x => some (.app (.app f x) (.app g x))

  | .app f a => match spineStep f with | some f1 => some (.app f1 a) | none => none
  | _ => none

def spineIter : Nat → TagSBCI → Option TagSBCI
  | 0, s => some s
  | n + 1, s => spineStep s >>= spineIter n

def substTag (σ : Nat → TagSBCI) : TagSBCI → TagSBCI
  | .var n => σ n
  | .app f a => .app (substTag σ f) (substTag σ a)
  | x => x

theorem spineStep_app_of_not_redex {f a : TagSBCI} (hI : f ≠ .I)
    (hB : ∀ u v, f ≠ .app (.app .B u) v) (hC : ∀ u v, f ≠ .app (.app .C u) v) (hS : ∀ u v, f ≠ .app (.app .S u) v) :
    spineStep (.app f a) = Option.map (fun f1 => .app f1 a) (spineStep f) := by
  cases f with
  | I => exact absurd rfl hI
  | app f1 f2 => cases f1 with
    | app g1 g2 => cases g1 with
      | B => exact absurd rfl (hB g2 f2)
      | C => exact absurd rfl (hC g2 f2)
      | S => exact absurd rfl (hS g2 f2)
      | app a1 a2 => dsimp only [spineStep]; cases spineStep (((a1.app a2).app g2).app f2) <;> rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem tagStep_app_of_not_redex {f a f1 : TagSBCI} (hI : f ≠ .I)
    (hB : ∀ u v, f ≠ .app (.app .B u) v) (hC : ∀ u v, f ≠ .app (.app .C u) v) (hS : ∀ u v, f ≠ .app (.app .S u) v)
    (hf : tagStep f = some f1) :
    tagStep (.app f a) = some (.app f1 a) := by
  cases f with
  | I => exact absurd rfl hI
  | app g1 g2 => cases g1 with
    | app h1 h2 => cases h1 with
      | B => exact absurd rfl (hB h2 g2)
      | C => exact absurd rfl (hC h2 g2)
      | S => exact absurd rfl (hS h2 g2)
      | I => dsimp only [tagStep] at hf ⊢; cases hf; rfl
      | _ => dsimp only [tagStep] at hf ⊢; rw [hf]
    | I => dsimp only [tagStep] at hf ⊢; cases hf; rfl
    | _ => dsimp only [tagStep] at hf ⊢; rw [hf]
  | _ => dsimp only [tagStep] at hf ⊢; cases hf

theorem spineStep_subst (σ : Nat → TagSBCI) : ∀ {s s1 : TagSBCI}, spineStep s = some s1 → spineStep (substTag σ s) = some (substTag σ s1)

  | .I, _, h | .S, _, h | .B, _, h | .C, _, h | .TAG0, _, h | .TAG1, _, h
  | .TAGH, _, h | .EMIT0, _, h | .EMIT1, _, h | .var _, _, h => by simp [spineStep] at h
  | .app f a, s1, h => by
    by_cases hI : f = .I
    · subst hI; simp only [spineStep, Option.some.injEq] at h; subst h; rfl
    by_cases hB : ∃ u v, f = .app (.app .B u) v
    · obtain ⟨u, v, rfl⟩ := hB; simp only [spineStep, Option.some.injEq] at h; subst h; rfl
    by_cases hC : ∃ u v, f = .app (.app .C u) v
    · obtain ⟨u, v, rfl⟩ := hC; simp only [spineStep, Option.some.injEq] at h; subst h; rfl
    by_cases hS : ∃ u v, f = .app (.app .S u) v
    · obtain ⟨u, v, rfl⟩ := hS; simp only [spineStep, Option.some.injEq] at h; subst h; rfl
    have hnB : ∀ u v, f ≠ .app (.app .B u) v := fun u v c => hB ⟨u, v, c⟩
    have hnC : ∀ u v, f ≠ .app (.app .C u) v := fun u v c => hC ⟨u, v, c⟩
    have hnS : ∀ u v, f ≠ .app (.app .S u) v := fun u v c => hS ⟨u, v, c⟩
    rw [spineStep_app_of_not_redex hI hnB hnC hnS] at h
    cases hsf : spineStep f with
    | none => rw [hsf] at h; cases h
    | some f1 =>
      rw [hsf] at h; dsimp only [Option.map] at h; simp only [Option.some.injEq] at h; subst h
      have ih := spineStep_subst σ hsf
      have hI2 : substTag σ f ≠ .I := by cases f <;> simp [spineStep, substTag] at hsf hI ⊢
      have hnB2 : ∀ u v, substTag σ f ≠ .app (.app .B u) v := by intro u v c; cases f with | app x y => { cases x with | app z w => { cases z <;> simp [spineStep, substTag] at hsf c hnB } | _ => simp [spineStep, substTag] at hsf c } | _ => simp [spineStep] at hsf
      have hnC2 : ∀ u v, substTag σ f ≠ .app (.app .C u) v := by intro u v c; cases f with | app x y => { cases x with | app z w => { cases z <;> simp [spineStep, substTag] at hsf c hnC } | _ => simp [spineStep, substTag] at hsf c } | _ => simp [spineStep] at hsf
      have hnS2 : ∀ u v, substTag σ f ≠ .app (.app .S u) v := by intro u v c; cases f with | app x y => { cases x with | app z w => { cases z <;> simp [spineStep, substTag] at hsf c hnS } | _ => simp [spineStep, substTag] at hsf c } | _ => simp [spineStep] at hsf
      dsimp only [substTag]; rw [spineStep_app_of_not_redex hI2 hnB2 hnC2 hnS2, ih]; rfl

theorem spineIter_subst (σ : Nat → TagSBCI) : ∀ {n : Nat} {s s1 : TagSBCI}, spineIter n s = some s1 → spineIter n (substTag σ s) = some (substTag σ s1)
  | 0, _, _, h => by dsimp only [spineIter] at h ⊢; simp only [Option.some.injEq] at h; rw [h]
  | n + 1, s, s1, h => by
    dsimp only [spineIter] at h ⊢
    cases hs : spineStep s with
    | none => rw [hs] at h; cases h
    | some s2 => rw [hs] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h; rw [spineStep_subst σ hs]; simp only [Option.bind_eq_bind, Option.bind_some]; exact spineIter_subst σ h

theorem tagStep_of_spineStep : ∀ {s s1 : TagSBCI}, spineStep s = some s1 → tagStep s = some s1

  | .I, _, h | .S, _, h | .B, _, h | .C, _, h | .TAG0, _, h | .TAG1, _, h
  | .TAGH, _, h | .EMIT0, _, h | .EMIT1, _, h | .var _, _, h => by simp [spineStep] at h
  | .app f a, s1, h => by
    by_cases hI : f = .I
    · subst hI; simp only [spineStep, Option.some.injEq] at h; subst h; rfl
    by_cases hB : ∃ u v, f = .app (.app .B u) v
    · obtain ⟨u, v, rfl⟩ := hB; simp only [spineStep, Option.some.injEq] at h; subst h; rfl
    by_cases hC : ∃ u v, f = .app (.app .C u) v
    · obtain ⟨u, v, rfl⟩ := hC; simp only [spineStep, Option.some.injEq] at h; subst h; rfl
    by_cases hS : ∃ u v, f = .app (.app .S u) v
    · obtain ⟨u, v, rfl⟩ := hS; simp only [spineStep, Option.some.injEq] at h; subst h; rfl
    have hnB : ∀ u v, f ≠ .app (.app .B u) v := fun u v c => hB ⟨u, v, c⟩
    have hnC : ∀ u v, f ≠ .app (.app .C u) v := fun u v c => hC ⟨u, v, c⟩
    have hnS : ∀ u v, f ≠ .app (.app .S u) v := fun u v c => hS ⟨u, v, c⟩
    rw [spineStep_app_of_not_redex hI hnB hnC hnS] at h
    cases hsf : spineStep f with
    | none => rw [hsf] at h; cases h
    | some f1 => rw [hsf] at h; dsimp only [Option.map] at h; simp only [Option.some.injEq] at h; subst h; exact tagStep_app_of_not_redex hI hnB hnC hnS (tagStep_of_spineStep hsf)

theorem tagIter_of_spineIter : ∀ {n : Nat} {s s1 : TagSBCI}, spineIter n s = some s1 → tagIter n s = some s1
  | 0, _, _, h => h
  | n + 1, s, s1, h => by
    dsimp only [spineIter] at h; cases hs : spineStep s with
    | none => rw [hs] at h; cases h
    | some s2 => rw [hs] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h; simp only [tagIter, tagStep_of_spineStep hs, Option.bind_some]; exact tagIter_of_spineIter h

theorem tagIter_of_closed_spineIter (σ : Nat → TagSBCI) {n : Nat} {s s1 : TagSBCI} (h : spineIter n s = some s1) :
    tagIter n (substTag σ s) = some (substTag σ s1) :=
  tagIter_of_spineIter (spineIter_subst σ h)

end SCombinator.LambdaI
