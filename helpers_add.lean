theorem onNilDVal_app_not_IBS (y : TagSBCI) :
    Ne (TagSBCI.app onNilDVal y) .I ∧
    (∀ u v, Ne (TagSBCI.app onNilDVal y) (.app (.app .B u) v)) ∧
    (∀ u v, Ne (TagSBCI.app onNilDVal y) (.app (.app .S u) v)) := by
  have h := onNilDVal_isCApp
  cases h0 : onNilDVal with
  | app f1 f2 =>
    rw [h0] at h
    cases f1 <;> simp [isCApp] at h <;> simp
  | _ =>
    rw [h0] at h
    cases h

theorem tagStep_app_not_redex_none {f : TagSBCI}
    (hI : Ne f .I)
    (hB : ∀ u v, Ne f (.app (.app .B u) v))
    (hC : ∀ u v, Ne f (.app (.app .C u) v))
    (hS : ∀ u v, Ne f (.app (.app .S u) v))
    (hf : tagStep f = none) (y : TagSBCI) :
    tagStep (.app f y) = Option.map (.app f) (tagStep y) := by
  cases f with
  | I => exact absurd rfl hI
  | app g1 g2 => cases g1 with
    | app h1 h2 => cases h1 with
      | B => exact absurd rfl (hB h2 g2)
      | C => exact absurd rfl (hC h2 g2)
      | S => exact absurd rfl (hS h2 g2)
      | I => dsimp only [tagStep] at hf ⊢; cases hf
      | _ => dsimp only [tagStep] at hf ⊢; rw [hf]
    | I => dsimp only [tagStep] at hf ⊢; cases hf
    | _ => dsimp only [tagStep] at hf ⊢; rw [hf]
  | _ => dsimp only [tagStep] at hf ⊢

theorem tagStep_safeHead_app {f : TagSBCI} (hf : isSafeHead f = true) (hft : tagStep f = none) (y : TagSBCI) :
    tagStep (.app f y) = Option.map (.app f) (tagStep y) := by
  have hnr := isSafeHead_not_redex hf
  exact tagStep_app_not_redex_none hnr.1 hnr.2.1 hnr.2.2.1 hnr.2.2.2 hft y

theorem tagStep_safeHead_app_nf {f y : TagSBCI} (hf : isSafeHead f = true) (hft : tagStep f = none) (hyt : tagStep y = none) :
    tagStep (.app f y) = none := by
  rw [tagStep_safeHead_app hf hft y, hyt]
  rfl

theorem tagStep_CI_app (x : TagSBCI) :
    tagStep (.app (.app .C .I) x) = Option.map (.app (.app .C .I)) (tagStep x) := by
  simp [tagStep, spineStep, hasTagHLeft]

theorem tagStep_CI_app_nf {x : TagSBCI} (hx : tagStep x = none) :
    tagStep (.app (.app .C .I) x) = none := by
  rw [tagStep_CI_app, hx]
  rfl

theorem tagStep_B_preserves {u v w : TagSBCI} (h : tagStep (.app (.app .B u) v) = some w) :
    ∃ u' v', w = .app (.app .B u') v' := by
  simp [tagStep] at h
  cases hu : tagStep u with
  | some u1 => rw [hu] at h; simp at h; exact ⟨u1, v, h.symm⟩
  | none =>
    rw [hu] at h
    cases hv : tagStep v with
    | none => rw [hv] at h; cases h
    | some v1 => rw [hv] at h; simp at h; exact ⟨u, v1, h.symm⟩

theorem tagStep_C_preserves {u v w : TagSBCI} (h : tagStep (.app (.app .C u) v) = some w) :
    ∃ u' v', w = .app (.app .C u') v' := by
  simp [tagStep] at h
  cases hu : tagStep u with
  | some u1 => rw [hu] at h; simp at h; exact ⟨u1, v, h.symm⟩
  | none =>
    rw [hu] at h
    cases hv : tagStep v with
    | none => rw [hv] at h; cases h
    | some v1 => rw [hv] at h; simp at h; exact ⟨u, v1, h.symm⟩

theorem tagStep_S_preserves {u v w : TagSBCI} (h : tagStep (.app (.app .S u) v) = some w) :
    ∃ u' v', w = .app (.app .S u') v' := by
  simp [tagStep] at h
  cases hu : tagStep u with
  | some u1 => rw [hu] at h; simp at h; exact ⟨u1, v, h.symm⟩
  | none =>
    rw [hu] at h
    cases hv : tagStep v with
    | none => rw [hv] at h; cases h
    | some v1 => rw [hv] at h; simp at h; exact ⟨u, v1, h.symm⟩

theorem tagIter_B_preserves : ∀ {k : Nat} {u v a' : TagSBCI},
    tagIter k (.app (.app .B u) v) = some a' → ∃ u' v', a' = .app (.app .B u') v'
  | 0, u, v, _, h => by simp [tagIter] at h; exact ⟨u, v, h.symm⟩
  | k + 1, u, v, a', h => by
    simp only [tagIter] at h
    cases hs : tagStep (.app (.app .B u) v) with
    | none => rw [hs] at h; cases h
    | some w =>
      rw [hs] at h
      rcases tagStep_B_preserves hs with ⟨u1, v1, rfl⟩
      exact tagIter_B_preserves h

theorem tagIter_C_preserves : ∀ {k : Nat} {u v a' : TagSBCI},
    tagIter k (.app (.app .C u) v) = some a' → ∃ u' v', a' = .app (.app .C u') v'
  | 0, u, v, _, h => by simp [tagIter] at h; exact ⟨u, v, h.symm⟩
  | k + 1, u, v, a', h => by
    simp only [tagIter] at h
    cases hs : tagStep (.app (.app .C u) v) with
    | none => rw [hs] at h; cases h
    | some w =>
      rw [hs] at h
      rcases tagStep_C_preserves hs with ⟨u1, v1, rfl⟩
      exact tagIter_C_preserves h

theorem tagIter_S_preserves : ∀ {k : Nat} {u v a' : TagSBCI},
    tagIter k (.app (.app .S u) v) = some a' → ∃ u' v', a' = .app (.app .S u') v'
  | 0, u, v, _, h => by simp [tagIter] at h; exact ⟨u, v, h.symm⟩
  | k + 1, u, v, a', h => by
    simp only [tagIter] at h
    cases hs : tagStep (.app (.app .S u) v) with
    | none => rw [hs] at h; cases h
    | some w =>
      rw [hs] at h
      rcases tagStep_S_preserves hs with ⟨u1, v1, rfl⟩
      exact tagIter_S_preserves h

theorem tagIter_appL_of_not_redex_target {k : Nat} {a a' : TagSBCI} (x : TagSBCI)
    (ha : tagIter k a = some a')
    (hnI : Ne a' .I)
    (hnB : ∀ u v, Ne a' (.app (.app .B u) v))
    (hnC : ∀ u v, Ne a' (.app (.app .C u) v))
    (hnS : ∀ u v, Ne a' (.app (.app .S u) v)) :
    tagIter k (.app a x) = some (.app a' x) := by
  induction k generalizing a with
  | zero => simp [tagIter] at ha ⊢; rw [ha]
  | succ k ih =>
    simp only [tagIter] at ha ⊢
    cases hs : tagStep a with
    | none => rw [hs] at ha; cases ha
    | some w =>
      rw [hs] at ha
      have haI : Ne a .I := by intro eq; rw [eq] at hs; simp [tagStep] at hs
      have haB : ∀ u v, Ne a (.app (.app .B u) v) := by
        intro u v eq; rw [eq] at hs
        rcases tagStep_B_preserves hs with ⟨u1, v1, rfl⟩
        rcases tagIter_B_preserves ha with ⟨u2, v2, rfl⟩
        exact hnB u2 v2 rfl
      have haC : ∀ u v, Ne a (.app (.app .C u) v) := by
        intro u v eq; rw [eq] at hs
        rcases tagStep_C_preserves hs with ⟨u1, v1, rfl⟩
        rcases tagIter_C_preserves ha with ⟨u2, v2, rfl⟩
        exact hnC u2 v2 rfl
      have haS : ∀ u v, Ne a (.app (.app .S u) v) := by
        intro u v eq; rw [eq] at hs
        rcases tagStep_S_preserves hs with ⟨u1, v1, rfl⟩
        rcases tagIter_S_preserves ha with ⟨u2, v2, rfl⟩
        exact hnS u2 v2 rfl
      have hst' := tagStep_app_of_not_redex (a := x) haI haB haC haS hs
      rw [hst']
      simp only [Option.bind]
      exact ih ha

end SCombinator.LambdaI
