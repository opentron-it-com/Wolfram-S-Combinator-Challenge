$utf8 = New-Object System.Text.UTF8Encoding($false)
$helpersFile = "C:\Users\ermis\Downloads\wolfram\SCombinator\CTSHelpers.lean"
$helpersText = [System.IO.File]::ReadAllText($helpersFile, $utf8)
$pos = $helpersText.IndexOf("def IsSafeHead")
$kept = $helpersText.Substring(0, $pos).TrimEnd()

$chunk = @'

def IsSafeHead : TagSBCI → Prop
  | .I => False
  | .app (.app .B _) _ => False
  | .app (.app .C _) _ => False
  | .app (.app .S _) _ => False
  | _ => True

theorem isSafeHead_app {f y : TagSBCI} (hf : IsSafeHead f) : IsSafeHead (.app f y) := by
  have hB : ∀ u v, f ≠ .app (.app .B u) v := by intro u v h; subst h; exact hf
  have hC : ∀ u v, f ≠ .app (.app .C u) v := by intro u v h; subst h; exact hf
  have hS : ∀ u v, f ≠ .app (.app .S u) v := by intro u v h; subst h; exact hf
  refine ⟨nofun, ?_, ?_, ?_⟩
  · intro u v h; cases h; exact hB _ _ rfl
  · intro u v h; cases h; exact hC _ _ rfl
  · intro u v h; cases h; exact hS _ _ rfl

theorem isSafeHead_onNilDVal : IsSafeHead onNilDVal := by
  intro h; cases h

theorem tagStep_safeHead_app {f : TagSBCI} (hf : IsSafeHead f) (hft : tagStep f = none) (y : TagSBCI) :
    tagStep (.app f y) = Option.map (.app f) (tagStep y) := by
  have hI : f ≠ .I := by intro h; subst h; exact hf
  have hB : ∀ u v, f ≠ .app (.app .B u) v := by intro u v h; subst h; exact hf
  have hC : ∀ u v, f ≠ .app (.app .C u) v := by intro u v h; subst h; exact hf
  have hS : ∀ u v, f ≠ .app (.app .S u) v := by intro u v h; subst h; exact hf
  by_cases hh : hasTagHLeft f = true
  · cases f with
    | TAGH => simp [tagStep, hasTagHLeft]
    | app a b => simp [tagStep, hh, hft]
    | _ => simp [hasTagHLeft] at hh
  · have hnotH : hasTagHLeft f = false := Bool.eq_false_iff.mpr hh
    have hsp0 : spineStep f = none := by
      cases f with
      | TAGH => simp [hasTagHLeft] at hh
      | app a b =>
        simp [tagStep, hnotH] at hft
        cases hs : spineStep (.app a b) with
        | none => rfl
        | some w => rw [hs] at hft; cases hft
      | _ => rfl
    have hsp : spineStep (.app f y) = none := by
      rw [spineStep_app_of_not_redex hI hB hC hS, hsp0]
      rfl
    cases f with
    | TAGH => simp [hasTagHLeft] at hh
    | app a b => simp [tagStep, hnotH, hsp, hft]
    | _ => simp [tagStep]

theorem tagStep_safeHead_app_nf {f y : TagSBCI} (hf : IsSafeHead f) (hft : tagStep f = none) (hyt : tagStep y = none) :
    tagStep (.app f y) = none := by
  rw [tagStep_safeHead_app hf hft y, hyt]
  rfl

theorem tagStep_CI_app (x : TagSBCI) :
    tagStep (.app (.app .C .I) x) = Option.map (.app (.app .C .I)) (tagStep x) := by
  simp [tagStep, spineStep, hasTagHLeft]

theorem tagStep_CI_app_nf {x : TagSBCI} (hx : tagStep x = none) :
    tagStep (.app (.app .C .I) x) = none := by
  rw [tagStep_CI_app, hx]; rfl

def IsGoodDataNF (nf : TagSBCI) : Prop :=
  tagStep nf = none ∧
  (hasTagHLeft nf = true ∨
   (∃ y, nf = .app onNilDVal y) ∨
   (∃ y, nf = .app (.app .C .I) y) ∨
   (∃ f y, nf = .app f y ∧ IsSafeHead f))

theorem isGoodDataNF_not_redex {nf : TagSBCI} (hnf : IsGoodDataNF nf) :
    nf ≠ .I ∧
    (∀ u v, nf ≠ .app (.app .B u) v) ∧
    (∀ u v, nf ≠ .app (.app .C u) v) ∧
    (∀ u v, nf ≠ .app (.app .S u) v) := by
  rcases hnf with ⟨_, hh | ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨f, y, rfl, hfs⟩⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; subst h; simp [hasTagHLeft] at hh
    · intro u v h; subst h; simp [hasTagHLeft] at hh
    · intro u v h; subst h; simp [hasTagHLeft] at hh
    · intro u v h; subst h; simp [hasTagHLeft] at hh
  · refine ⟨nofun, ?_, ?_, ?_⟩ <;> intro u v h <;> cases h
  · refine ⟨nofun, ?_, ?_, ?_⟩ <;> intro u v h <;> cases h
  · refine ⟨nofun, ?_, ?_, ?_⟩
    · intro u v h; cases h; exact hfs
    · intro u v h; cases h; exact hfs
    · intro u v h; cases h; exact hfs

theorem tagIter_appL_of_goodNF {k : Nat} {a a' : TagSBCI} (x : TagSBCI)
    (ha : tagIter k a = some a') (ha' : IsGoodDataNF a') :
    tagIter k (.app a x) = some (.app a' x) := by
  obtain ⟨hnI, hnB, hnC, hnS⟩ := isGoodDataNF_not_redex ha'
  induction k generalizing a with
  | zero => simp [tagIter] at ha ⊢; rw [ha]
  | succ k ih =>
    simp only [tagIter] at ha ⊢
    cases hs : tagStep a with
    | none => rw [hs] at ha; cases ha
    | some w =>
      rw [hs] at ha
      have hnotI : a ≠ .I := by
        intro h; subst h; simp [tagIter] at ha; cases ha; exact hnI rfl
      have hnotB : ∀ u v, a ≠ .app (.app .B u) v := by
        intro u v h; subst h
        have h1 : tagStep (.app (.app .B u) v) = none := by simp [tagStep, spineStep, hasTagHLeft]
        rw [h1] at hs; cases hs
      have hnotC : ∀ u v, a ≠ .app (.app .C u) v := by
        intro u v h; subst h
        have h1 : tagStep (.app (.app .C u) v) = none := by simp [tagStep, spineStep, hasTagHLeft]
        rw [h1] at hs; cases hs
      have hnotS : ∀ u v, a ≠ .app (.app .S u) v := by
        intro u v h; subst h
        have h1 : tagStep (.app (.app .S u) v) = none := by simp [tagStep, spineStep, hasTagHLeft]
        rw [h1] at hs; cases hs
      by_cases hh : hasTagHLeft a = true
      · have hst' : tagStep (.app a x) = some (.app w x) := by
          cases a with
          | TAGH => simp [tagStep] at hs
          | app f b => simp [tagStep, hh, hs]
          | _ => simp [hasTagHLeft] at hh
        rw [hst']; simp only [Option.bind]; exact ih ha
      · have hnotH : hasTagHLeft a = false := Bool.eq_false_iff.mpr hh
        have hsp : spineStep a = some w := by
          cases a with
          | TAGH => simp [hasTagHLeft] at hh
          | app f b =>
            simp [tagStep, hnotH] at hs
            cases hsp0 : spineStep (.app f b) with
            | none => rw [hsp0] at hs; cases hs
            | some w0 => rw [hsp0] at hs; cases hs; rfl
          | _ => simp [tagStep] at hs
        have hsp' : spineStep (.app a x) = some (.app w x) := spineStep_appL hsp
        have hst' : tagStep (.app a x) = some (.app w x) := by
          cases a with
          | TAGH => simp [hasTagHLeft] at hh
          | app f b => simp [tagStep, hnotH, hsp']
          | _ => simp [spineStep] at hsp
        rw [hst']; simp only [Option.bind]; exact ih ha

theorem tagIter_appR_of_goodNF {k : Nat} {a x x' : TagSBCI} (ha : IsGoodDataNF a)
    (hx : tagIter k x = some x') :
    tagIter k (.app a x) = some (.app a x') := by
  apply tagIter_appR _ hx
  intro z
  rcases ha with ⟨hst, hh | ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨f, y, rfl, hfs⟩⟩
  · cases a with
    | TAGH => simp [tagStep, spineStep, hasTagHLeft]
    | app f b => simp [tagStep, hh, hst]
    | _ => simp [hasTagHLeft] at hh
  · exact tagStep_onNilDVal_app z
  · exact tagStep_CI_app z
  · exact tagStep_safeHead_app (isSafeHead_app hfs) hst z

inductive GoodDataCont : TagSBCI → Prop where
  | tagh : GoodDataCont .TAGH
  | ci_safe {x g : TagSBCI} :
      (∃ kx nfx, tagIter kx x = some nfx ∧ tagStep nfx = none ∧ IsSafeHead nfx) →
      GoodDataCont g → GoodDataCont (.app (.app (.app .C .I) x) g)
  | ci_b_nilD {g : TagSBCI} :
      GoodDataCont g → GoodDataCont (.app (.app (.app .C .I) onNilDVal) (.app (.app .B onNilDVal) g))
  | ci_b_ci {onNil g : TagSBCI} :
      (∃ kn, tagIter kn onNil = some (.app .C .I)) →
      GoodDataCont g → GoodDataCont (.app (.app (.app .C .I) onNil) (.app (.app .B onNil) g))
  | nilTpl (σ : Nat → TagSBCI) :
      σ 3 = onNilDVal →
      (∃ b b0 k0, σ 0 = .app .C b ∧ tagIter k0 b = some b0 ∧ tagStep b0 = none) →
      GoodDataCont (σ 6) →
      GoodDataCont (substTag σ gNilTplA)
  | rotNil (σ : Nat → TagSBCI) :
      (∃ kn, tagIter kn (σ 4) = some (.app .C .I)) →
      (∃ b b0 k0, σ 0 = .app .C b ∧ tagIter k0 b = some b0 ∧ tagStep b0 = none) →
      GoodDataCont (σ 3) →
      GoodDataCont (substTag σ gRotNilY)

theorem goodDataCont_ci_nilD {g : TagSBCI} (hg : GoodDataCont g) :
    GoodDataCont (.app (.app (.app .C .I) onNilDVal) g) :=
  GoodDataCont.ci_safe ⟨0, onNilDVal, rfl, onNilD_nf, isSafeHead_onNilDVal⟩ hg

theorem isGoodDataNF_applyNilD_tagh (n : Nat) :
    IsGoodDataNF (applyNilD (n + 1) .TAGH) :=
  ⟨tagStep_applyNilD_tagh n, Or.inl (hasTagHLeft_applyNilD_tagh n)⟩

theorem isGoodDataNF_app_safe {nf' nfx : TagSBCI} (hnf' : IsGoodDataNF nf')
    (hnfx : tagStep nfx = none) (hsafe : IsSafeHead nfx) :
    ∃ k nf, tagIter k (.app nf' nfx) = some nf ∧ IsGoodDataNF nf := by
  rcases hnf' with ⟨hst', hh | ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨f, y, rfl, hfs⟩⟩
  · refine ⟨0, .app nf' nfx, rfl, ?_, Or.inl hh⟩
    cases nf' with
    | TAGH => simp [tagStep, hasTagHLeft, hnfx]
    | app a b => simp [tagStep, hh, hst', hnfx]
    | _ => simp [hasTagHLeft] at hh
  · let τ : Nat → TagSBCI := fun m => if m = 11 then nfx else y
    have hsp : spineIter 2 (.app (.app onNilDVal y) nfx) = some (.app nfx y) := by
      simpa [substTag, τ] using spineIter_subst τ spine_nilD_2
    have hyt : tagStep y = none := by
      have h1 := tagStep_onNilDVal_app y
      rw [hst'] at h1
      cases hy0 : tagStep y with
      | none => rfl
      | some w => rw [hy0] at h1; cases h1
    exact ⟨2, .app nfx y, tagIter_of_spineIter hsp, tagStep_safeHead_app_nf hsafe hnfx hyt,
      Or.inr (Or.inr (Or.inr ⟨nfx, y, rfl, hsafe⟩))⟩
  · have hsp : spineIter 2 (.app (.app (.app .C .I) y) nfx) = some (.app nfx y) := by
      dsimp [spineIter, spineStep]
    have hyt : tagStep y = none := by
      simp [tagStep, spineStep, hasTagHLeft] at hst'
      exact hst'
    exact ⟨2, .app nfx y, tagIter_of_spineIter hsp, tagStep_safeHead_app_nf hsafe hnfx hyt,
      Or.inr (Or.inr (Or.inr ⟨nfx, y, rfl, hsafe⟩))⟩
  · refine ⟨0, .app (.app f y) nfx, rfl,
      tagStep_safeHead_app_nf (isSafeHead_app hfs) hst' hnfx,
      Or.inr (Or.inr (Or.inr ⟨.app f y, nfx, rfl, isSafeHead_app hfs⟩))⟩

theorem isGoodDataNF_applyNilD_step : ∀ (n : Nat) {nf : TagSBCI},
    IsGoodDataNF nf → ∃ k nf2, tagIter k (applyNilD n nf) = some nf2 ∧ IsGoodDataNF nf2
  | 0, nf, hnf => ⟨0, nf, rfl, hnf⟩
  | n + 1, nf, hnf => by
    rcases isGoodDataNF_applyNilD_step n hnf with ⟨k1, nf1, h1, hnf1⟩
rcases isGoodDataNF_app_safe hnf1 onNilD_nf isSafeHead_onNilDVal with ⟨k2, nf2, h2, hnf2⟩
exact ⟨k1 + k2, nf2, tagIter_trans (tagIter_appL_of_goodNF onNilDVal h1 hnf1) h2, hnf2⟩
theorem goodDataCont_halts_all {g : TagSBCI} (hg : GoodDataCont g) :
∀ n, ∃ k, ∃ nf, tagIter k (applyNilD (n + 1) g) = some nf ∧ IsGoodDataNF nf := by
induction hg with
| tagh =>
intro n
exact ⟨0, applyNilD (n + 1) .TAGH, rfl, isGoodDataNF_applyNilD_tagh n⟩
| @ci_safe x g' ⟨kx, nfx, hkx, hnfx, hsafe⟩ hg' ih =>
intro n
rcases ih 0 with ⟨k, nf', hk, hnf'⟩
have hsp : spineIter 2 (.app (.app (.app (.app .C .I) x) g') onNilDVal) =
some (.app (.app g' onNilDVal) x) := by
dsimp [spineIter, spineStep]
have hspN : spineIter 2 (applyNilD (n + 1) (.app (.app (.app .C .I) x) g')) =
some (applyNilD n (.app (.app g' onNilDVal) x)) := by
rw [← applyNilD_app_inside n]
exact spineIter_applyNilD n hsp
have ht_left : tagIter k (.app (.app g' onNilDVal) x) = some (.app nf' x) :=
tagIter_appL_of_goodNF x hk hnf'
have ht_right : tagIter kx (.app nf' x) = some (.app nf' nfx) :=
tagIter_appR_of_goodNF hnf' hkx
rcases isGoodDataNF_app_safe hnf' hnfx hsafe with ⟨k2, nf2, h2, hnf2⟩
have hinner : tagIter (k + (kx + k2)) (.app (.app g' onNilDVal) x) = some nf2 :=
tagIter_trans ht_left (tagIter_trans ht_right h2)
have houter : tagIter (k + (kx + k2)) (applyNilD n (.app (.app g' onNilDVal) x)) =
some (applyNilD n nf2) := by
induction n with
| zero => exact hinner
| succ m ihm => exact tagIter_appL_of_goodNF onNilDVal ihm hnf2
rcases isGoodDataNF_applyNilD_step n hnf2 with ⟨k3, nf3, h3, hnf3⟩
exact ⟨2 + ((k + (kx + k2)) + k3), nf3,
tagIter_trans (tagIter_of_spineIter hspN) (tagIter_trans houter h3), hnf3⟩
| @ci_b_nilD g' hg' ih =>
intro n
rcases ih 0 with ⟨k, nf, hk, hnf⟩
have hsp : spineIter 2 (.app (.app (.app (.app .C .I) onNilDVal) (.app (.app .B onNilDVal) g')) onNilDVal) =
some (.app (.app (.app (.app .B onNilDVal) g') onNilDVal) onNilDVal) := by
dsimp [spineIter, spineStep]
have hsp_b : spineIter 1 (.app (.app (.app .B onNilDVal) g') onNilDVal) =
some (.app onNilDVal (.app g' onNilDVal)) := by
dsimp [spineIter, spineStep]
have hsp3 : spineIter 3 (.app (.app (.app (.app .C .I) onNilDVal) (.app (.app .B onNilDVal) g')) onNilDVal) =
some (.app (.app onNilDVal (.app g' onNilDVal)) onNilDVal) :=
spineIter_trans hsp (spineIter_appL onNilDVal hsp_b)
have hspN : spineIter 3 (applyNilD (n + 1) (.app (.app (.app .C .I) onNilDVal) (.app (.app .B onNilDVal) g'))) =
some (applyNilD (n + 1) (.app onNilDVal (.app g' onNilDVal))) := by
rw [← applyNilD_app_inside n, ← applyNilD_app_inside n]
exact spineIter_applyNilD n hsp3
rcases onNilD_applyNilD_reduces n (.app g' onNilDVal) with ⟨kd, hkd⟩
have ht_inner : tagIter k (.app onNilDVal (.app g' onNilDVal)) =
some (.app onNilDVal nf) :=
tagIter_appR tagStep_onNilDVal_app hk
have hnf_res : IsGoodDataNF (.app onNilDVal nf) :=
⟨tagStep_onNilDVal_app_nf hnf.1, Or.inr (Or.inl ⟨nf, rfl⟩)⟩
exact ⟨3 + (kd + k), .app onNilDVal nf,
tagIter_trans (tagIter_of_spineIter hspN) (tagIter_trans (tagIter_of_spineIter hkd) ht_inner),
hnf_res⟩
| @ci_b_ci onNil g' ⟨kn, hkn⟩ hg' ih =>
intro n
rcases ih 0 with ⟨k, nf, hk, hnf⟩
have hsp : spineIter 2 (.app (.app (.app (.app .C .I) onNil) (.app (.app .B onNil) g')) onNilDVal) =
some (.app (.app (.app (.app .B onNil) g') onNilDVal) onNil) := by
dsimp [spineIter, spineStep]
have hsp_b : spineIter 1 (.app (.app (.app .B onNil) g') onNilDVal) =
some (.app onNil (.app g' onNilDVal)) := by
dsimp [spineIter, spineStep]
have hsp3 : spineIter 3 (.app (.app (.app (.app .C .I) onNil) (.app (.app .B onNil) g')) onNilDVal) =
some (.app (.app onNil (.app g' onNilDVal)) onNil) :=
spineIter_trans hsp (spineIter_appL onNil hsp_b)
have hspN : spineIter 3 (applyNilD (n + 1) (.app (.app (.app .C .I) onNil) (.app (.app .B onNil) g'))) =
some (applyNilD n (.app (.app onNil (.app g' onNilDVal)) onNil)) := by
rw [← applyNilD_app_inside n]
exact spineIter_applyNilD n hsp3
have ht_onNil_r : tagIter kn (.app (.app onNil (.app g' onNilDVal)) onNil) =
some (.app (.app onNil (.app g' onNilDVal)) (.app .C .I)) := by
apply tagIter_appR _ hkn
intro z
simp [tagStep, spineStep, hasTagHLeft]
have hci_nf : IsGoodDataNF (.app (.app .C .I) (.app g' onNilDVal)) :=
⟨by simp [tagStep, spineStep, hasTagHLeft], Or.inr (Or.inr ⟨, rfl⟩)⟩
have ht_onNil_l : tagIter kn (.app (.app onNil (.app g' onNilDVal)) (.app .C .I)) =
some (.app (.app (.app .C .I) (.app g' onNilDVal)) (.app .C .I)) := by
have h1 : tagIter kn (.app onNil (.app g' onNilDVal)) =
some (.app (.app .C .I) (.app g' onNilDVal)) := by
induction kn generalizing onNil with
| zero => simp [tagIter] at hkn ⊢; rw [hkn]
| succ k' ihk =>
simp only [tagIter] at hkn ⊢
cases hs : tagStep onNil with
| none => rw [hs] at hkn; cases hkn
| some w =>
rw [hs] at hkn
have hstep : tagStep (.app onNil (.app g' onNilDVal)) = some (.app w (.app g' onNilDVal)) := by
cases onNil with
| TAGH => simp [tagStep] at hs
| app f b =>
by_cases hh : hasTagHLeft (.app f b) = true
· simp [tagStep, hh, hs]
· have hnotH : hasTagHLeft (.app f b) = false := Bool.eq_false_iff.mpr hh
have hsp0 : spineStep (.app f b) = some w := by
simp [tagStep, hnotH] at hs
cases hsp1 : spineStep (.app f b) with
| none => rw [hsp1] at hs; cases hs
| some w0 => rw [hsp1] at hs; cases hs; rfl
have hsp' : spineStep (.app (.app f b) (.app g' onNilDVal)) = some (.app w (.app g' onNilDVal)) :=
spineStep_appL hsp0
simp [tagStep, hnotH, hsp']
| _ => simp [tagStep] at hs
rw [hstep]
simp only [Option.bind]
exact ihk hkn
exact tagIter_appL_of_goodNF (.app .C .I) h1 hci_nf
have hsp_ci2 : spineIter 2 (.app (.app (.app .C .I) (.app g' onNilDVal)) (.app .C .I)) =
some (.app (.app .C .I) (.app g' onNilDVal)) := by
dsimp [spineIter, spineStep]
have ht_inner : tagIter k (.app (.app .C .I) (.app g' onNilDVal)) =
some (.app (.app .C .I) nf) :=
tagIter_appR tagStep_CI_app hk
have hnf_res : IsGoodDataNF (.app (.app .C .I) nf) :=
⟨tagStep_CI_app_nf hnf.1, Or.inr (Or.inr ⟨nf, rfl⟩)⟩
have hcore : tagIter (kn + (kn + (2 + k))) (.app (.app onNil (.app g' onNilDVal)) onNil) =
some (.app (.app .C .I) nf) :=
tagIter_trans ht_onNil_r (tagIter_trans ht_onNil_l (tagIter_trans (tagIter_of_spineIter hsp_ci2) ht_inner))
have houter : tagIter (kn + (kn + (2 + k))) (applyNilD n (.app (.app onNil (.app g' onNilDVal)) onNil)) =
some (applyNilD n (.app (.app .C .I) nf)) := by
induction n with
| zero => exact hcore
| succ m ihm => exact tagIter_appL_of_goodNF onNilDVal ihm hnf_res
rcases isGoodDataNF_applyNilD_step n hnf_res with ⟨k3, nf3, h3, hnf3⟩
exact ⟨3 + ((kn + (kn + (2 + k))) + k3), nf3,
tagIter_trans (tagIter_of_spineIter hspN) (tagIter_trans houter h3), hnf3⟩
| @nilTpl σ h3 ⟨b, b0, k0, h0_eq, hb0, hb0_nf⟩ hg6 ih6 =>
intro n
rcases ih6 0 with ⟨k1, nf1, h1, hnf1⟩
let σ' : Nat → TagSBCI := fun m => if m = 11 then onNilDVal else σ m
have hsub5 : spineIter 5 (.app (substTag σ gNilTplA) onNilDVal) =
some (.app onNilDVal (.app (.app (.app .B (σ 0)) (σ 6)) onNilDVal)) := by
have hsub := spineIter_subst σ' spine_gNilTplA_5
simp only [substTag] at hsub ⊢
have h0 : σ' 0 = σ 0 := rfl
have h3' : σ' 3 = onNilDVal := h3
have h6 : σ' 6 = σ 6 := rfl
have h11 : σ' 11 = onNilDVal := rfl
rw [h3]
simpa [h0, h3', h6, h11] using hsub
have hsp_b : spineIter 1 (.app (.app (.app .B (σ 0)) (σ 6)) onNilDVal) =
some (.app (σ 0) (.app (σ 6) onNilDVal)) := by
dsimp [spineIter, spineStep]
have ht_b : tagIter 1 (.app onNilDVal (.app (.app (.app .B (σ 0)) (σ 6)) onNilDVal)) =
some (.app onNilDVal (.app (σ 0) (.app (σ 6) onNilDVal))) :=
tagIter_appR tagStep_onNilDVal_app (tagIter_of_spineIter hsp_b)
have ht_c0 : tagIter k0 (.app (σ 0) (.app (σ 6) onNilDVal)) =
some (.app (.app .C b0) (.app (σ 6) onNilDVal)) := by
rw [h0_eq]
exact tagIter_C_arg1 hb0 (.app (σ 6) onNilDVal)
have ht_inner : tagIter k1 (.app (.app .C b0) (.app (σ 6) onNilDVal)) =
some (.app (.app .C b0) nf1) :=
tagIter_appR (tagStep_C_nf_app hb0_nf) h1
have ht_mid : tagIter (k0 + k1) (.app (σ 0) (.app (σ 6) onNilDVal)) =
some (.app (.app .C b0) nf1) :=
tagIter_trans ht_c0 ht_inner
have ht_outer : tagIter (k0 + k1) (.app onNilDVal (.app (σ 0) (.app (σ 6) onNilDVal))) =
some (.app onNilDVal (.app (.app .C b0) nf1)) :=
tagIter_appR tagStep_onNilDVal_app ht_mid
have hnf_res : IsGoodDataNF (.app onNilDVal (.app (.app .C b0) nf1)) := by
refine ⟨?, Or.inr (Or.inl ⟨, rfl⟩)⟩
apply tagStep_onNilDVal_app_nf
rw [tagStep_C_nf_app hb0_nf, hnf1.1]
rfl
cases n with
| zero =>
refine ⟨5 + (1 + (k0 + k1)), .app onNilDVal (.app (.app .C b0) nf1), ?, hnf_res⟩
exact tagIter_trans (tagIter_of_spineIter hsub5) (tagIter_trans ht_b ht_outer)
| succ m =>
have hsp5N : spineIter 5 (applyNilD (m + 2) (substTag σ gNilTplA)) =
some (applyNilD (m + 1) (.app onNilDVal (.app (.app (.app .B (σ 0)) (σ 6)) onNilDVal))) := by
rw [← applyNilD_app_inside (m + 1)]
exact spineIter_applyNilD (m + 1) hsub5
rcases onNilD_applyNilD_reduces m (.app (.app (.app .B (σ 0)) (σ 6)) onNilDVal) with ⟨kd, hkd⟩
refine ⟨5 + (kd + (1 + (k0 + k1))), .app onNilDVal (.app (.app .C b0) nf1), ?, hnf_res⟩
exact tagIter_trans (tagIter_of_spineIter hsp5N)
(tagIter_trans (tagIter_of_spineIter hkd) (tagIter_trans ht_b ht_outer))
| @rotNil σ ⟨kn, hkn⟩ ⟨b, b0, k0, h0_eq, hb0, hb0_nf⟩ hg3 ih3 =>
intro n
rcases ih3 0 with ⟨k1, nf1, h1, hnf1⟩
let σ' : Nat → TagSBCI := fun m => if m = 11 then onNilDVal else σ m
have hsub5 : spineIter 5 (.app (substTag σ gRotNilY) onNilDVal) =
some (.app (σ 4) (.app (.app (.app .B (σ 0)) (σ 3)) onNilDVal)) := by
have hsub := spineIter_subst σ' spine_gRotNilY_5
simp only [substTag] at hsub ⊢
have h0 : σ' 0 = σ 0 := rfl
have h3 : σ' 3 = σ 3 := rfl
have h4 : σ' 4 = σ 4 := rfl
have h11 : σ' 11 = onNilDVal := rfl
simpa [h0, h3, h4, h11] using hsub
have hsp_b : spineIter 1 (.app (.app (.app .B (σ 0)) (σ 3)) onNilDVal) =
some (.app (σ 0) (.app (σ 3) onNilDVal)) := by
dsimp [spineIter, spineStep]
have ht_b : tagIter 1 (.app (.app .C .I) (.app (.app (.app .B (σ 0)) (σ 3)) onNilDVal)) =
some (.app (.app .C .I) (.app (σ 0) (.app (σ 3) onNilDVal))) :=
tagIter_appR tagStep_CI_app (tagIter_of_spineIter hsp_b)
have ht_c0 : tagIter k0 (.app (σ 0) (.app (σ 3) onNilDVal)) =
some (.app (.app .C b0) (.app (σ 3) onNilDVal)) := by
rw [h0_eq]
exact tagIter_C_arg1 hb0 (.app (σ 3) onNilDVal)
have ht_inner : tagIter k1 (.app (.app .C b0) (.app (σ 3) onNilDVal)) =
some (.app (.app .C b0) nf1) :=
tagIter_appR (tagStep_C_nf_app hb0_nf) h1
have ht_mid : tagIter (k0 + k1) (.app (σ 0) (.app (σ 3) onNilDVal)) =
some (.app (.app .C b0) nf1) :=
tagIter_trans ht_c0 ht_inner
have ht_outer : tagIter (k0 + k1) (.app (.app .C .I) (.app (σ 0) (.app (σ 3) onNilDVal))) =
some (.app (.app .C .I) (.app (.app .C b0) nf1)) :=
tagIter_appR tagStep_CI_app ht_mid
have hnf_res : IsGoodDataNF (.app (.app .C .I) (.app (.app .C b0) nf1)) := by
refine ⟨?, Or.inr (Or.inr ⟨, rfl⟩)⟩
apply tagStep_CI_app_nf
rw [tagStep_C_nf_app hb0_nf, hnf1.1]
rfl
have hci_b : IsGoodDataNF (.app (.app .C .I) (.app (.app (.app .B (σ 0)) (σ 3)) onNilDVal)) :=
⟨by simp [tagStep, spineStep, hasTagHLeft], Or.inr (Or.inr ⟨, rfl⟩)⟩
have h_s4 : tagIter kn (.app (σ 4) (.app (.app (.app .B (σ 0)) (σ 3)) onNilDVal)) =
some (.app (.app .C .I) (.app (.app (.app .B (σ 0)) (σ 3)) onNilDVal)) :=
tagIter_appL_of_goodNF _ hkn hci_b
cases n with
| zero =>
refine ⟨5 + (kn + (1 + (k0 + k1))), .app (.app .C .I) (.app (.app .C b0) nf1), ?, hnf_res⟩
exact tagIter_trans (tagIter_of_spineIter hsub5) (tagIter_trans h_s4 (tagIter_trans ht_b ht_outer))
| succ m =>
have hsp5N : spineIter 5 (applyNilD (m + 2) (substTag σ gRotNilY)) =
some (applyNilD (m + 1) (.app (σ 4) (.app (.app (.app .B (σ 0)) (σ 3)) onNilDVal))) := by
rw [← applyNilD_app_inside (m + 1)]
exact spineIter_applyNilD (m + 1) hsub5
have h_s4N : tagIter kn (applyNilD (m + 1) (.app (σ 4) (.app (.app (.app .B (σ 0)) (σ 3)) onNilDVal))) =
some (applyNilD (m + 1) (.app (.app .C .I) (.app (.app (.app .B (σ 0)) (σ 3)) onNilDVal))) := by
induction (m + 1) with
| zero => exact h_s4
| succ j ihj => exact tagIter_appL_of_goodNF onNilDVal ihj hci_b
have hsp_ci2 : spineIter 2 (.app (.app (.app .C .I) (.app (.app (.app .B (σ 0)) (σ 3)) onNilDVal)) onNilDVal) =
some (.app onNilDVal (.app (.app (.app .B (σ 0)) (σ 3)) onNilDVal)) := by
dsimp [spineIter, spineStep]
have hsp_ciN : spineIter 2 (applyNilD (m + 1) (.app (.app .C .I) (.app (.app (.app .B (σ 0)) (σ 3)) onNilDVal))) =
some (applyNilD (m + 1) (.app onNilDVal (.app (.app (.app .B (σ 0)) (σ 3)) onNilDVal))) := by
rw [← applyNilD_app_inside m, ← applyNilD_app_inside m]
exact spineIter_applyNilD m hsp_ci2
rcases onNilD_applyNilD_reduces m (.app (.app (.app .B (σ 0)) (σ 3)) onNilDVal) with ⟨kd, hkd⟩
have ht_outer' : tagIter (k0 + k1) (.app onNilDVal (.app (σ 0) (.app (σ 3) onNilDVal))) =
some (.app onNilDVal (.app (.app .C b0) nf1)) :=
tagIter_appR tagStep_onNilDVal_app ht_mid
have hnf_res' : IsGoodDataNF (.app onNilDVal (.app (.app .C b0) nf1)) := by
refine ⟨?, Or.inr (Or.inl ⟨, rfl⟩)⟩
apply tagStep_onNilDVal_app_nf
rw [tagStep_C_nf_app hb0_nf, hnf1.1]
rfl
refine ⟨5 + (kn + (2 + (kd + (1 + (k0 + k1))))), .app onNilDVal (.app (.app .C b0) nf1), ?, hnf_res'⟩
exact tagIter_trans (tagIter_of_spineIter hsp5N)
(tagIter_trans h_s4N (tagIter_trans (tagIter_of_spineIter hsp_ciN)
(tagIter_trans (tagIter_of_spineIter hkd) (tagIter_trans ht_b ht_outer'))))
theorem goodDataCont_halts {g : TagSBCI} (hg : GoodDataCont g) :
∃ k, ∃ nf, tagIter k (.app g onNilDVal) = some nf ∧ tagStep nf = none := by
rcases goodDataCont_halts_all hg 0 with ⟨k, nf, hk, hnf⟩
exact ⟨k, nf, hk, hnf.1⟩
end SCombinator.LambdaI
