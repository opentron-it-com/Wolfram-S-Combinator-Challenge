import SCombinator.AppendCerts

namespace SCombinator.LambdaI

theorem tagIter_add : ∀ (m n : Nat) (t : TagSBCI),
    tagIter (m + n) t = tagIter m t >>= tagIter n
  | 0, n, t => by rw [Nat.zero_add]; rfl
  | m + 1, n, t => by
    rw [Nat.succ_add]
    dsimp only [tagIter]
    cases tagStep t with
    | none => rfl
    | some t' =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      exact tagIter_add m n t'

def noVar : TagSBCI → Bool
  | .var _ => false
  | .app f a => noVar f && noVar a
  | _ => true

theorem substTag_eq_of_noVar (σ : Nat → TagSBCI) : ∀ {t : TagSBCI}, noVar t = true → substTag σ t = t
  | .var _, h => by simp [noVar] at h
  | .app f a, h => by
    simp only [noVar, Bool.and_eq_true] at h
    simp only [substTag, substTag_eq_of_noVar σ h.1, substTag_eq_of_noVar σ h.2]

  | .I, _ | .S, _ | .B, _ | .C, _ | .TAG0, _ | .TAG1, _ | .TAGH, _ | .EMIT0, _ | .EMIT1, _ => rfl

theorem tagIter_mkAppRec_to_mkRecApp (n : Nat) (t y g onNil onCons g2 : TagSBCI) :
    tagIter 4 (.app (.app (.app (.app (mkAppRec n t y) g) onNil) onCons) g2) =
      some (.app (.app (.app (.app (mkRecApp (iterI n tplBody) (iterI (n + 1) tplBody) t y) g) onNil) onCons) g2) := by
  cases n with
  | zero => exact tagIter_of_spineIter (n := 4) rfl
  | succ k => exact tagIter_of_spineIter (n := 4) rfl

theorem tagStep_mkRecApp_succ (self arg t y g onNil onCons g2 : TagSBCI) :
    tagStep (.app (.app (.app (.app (mkRecApp (.app .I self) arg t y) g) onNil) onCons) g2) =
      some (.app (.app (.app (.app (mkRecApp self arg t y) g) onNil) onCons) g2) :=
  tagStep_of_spineStep rfl

private def mkSubst (h t y g onNil onCons g2 arg : TagSBCI) (n : Nat) : TagSBCI :=
  [h, t, y, g, onNil, onCons, g2, arg].getD n (.var n)

private theorem mkSubst_0 (h t y g onNil onCons g2 arg : TagSBCI) : mkSubst h t y g onNil onCons g2 arg 0 = h := rfl
private theorem mkSubst_1 (h t y g onNil onCons g2 arg : TagSBCI) : mkSubst h t y g onNil onCons g2 arg 1 = t := rfl
private theorem mkSubst_2 (h t y g onNil onCons g2 arg : TagSBCI) : mkSubst h t y g onNil onCons g2 arg 2 = y := rfl
private theorem mkSubst_3 (h t y g onNil onCons g2 arg : TagSBCI) : mkSubst h t y g onNil onCons g2 arg 3 = g := rfl
private theorem mkSubst_4 (h t y g onNil onCons g2 arg : TagSBCI) : mkSubst h t y g onNil onCons g2 arg 4 = onNil := rfl
private theorem mkSubst_5 (h t y g onNil onCons g2 arg : TagSBCI) : mkSubst h t y g onNil onCons g2 arg 5 = onCons := rfl
private theorem mkSubst_6 (h t y g onNil onCons g2 arg : TagSBCI) : mkSubst h t y g onNil onCons g2 arg 6 = g2 := rfl
private theorem mkSubst_7 (h t y g onNil onCons g2 arg : TagSBCI) : mkSubst h t y g onNil onCons g2 arg 7 = arg := rfl
attribute [irreducible] mkSubst

private theorem substTag_tplBody (σ : Nat → TagSBCI) : substTag σ tplBody = tplBody := substTag_eq_of_noVar σ (by decide)
private theorem substTag_consLN (σ : Nat → TagSBCI) : substTag σ (compileNamed consLN) = compileNamed consLN := substTag_eq_of_noVar σ (by decide)
private theorem substTag_appendTag (σ : Nat → TagSBCI) : substTag σ appendTag = appendTag := substTag_eq_of_noVar σ (by decide)
private theorem substTag_nilData (σ : Nat → TagSBCI) : substTag σ (encodeDataTag []) = encodeDataTag [] := substTag_eq_of_noVar σ (by decide)
private theorem substTag_mkAppRec0 (σ : Nat → TagSBCI) (x y : TagSBCI) : substTag σ (mkAppRec 0 x y) = mkAppRec 0 (substTag σ x) (substTag σ y) := rfl
private theorem substTag_app (σ : Nat → TagSBCI) (f a : TagSBCI) : substTag σ (.app f a) = .app (substTag σ f) (substTag σ a) := rfl
private theorem substTag_var (σ : Nat → TagSBCI) (n : Nat) : substTag σ (.var n) = σ n := rfl
private theorem substTag_I (σ : Nat → TagSBCI) : substTag σ .I = .I := rfl
private theorem substTag_B (σ : Nat → TagSBCI) : substTag σ .B = .B := rfl
private theorem substTag_C (σ : Nat → TagSBCI) : substTag σ .C = .C := rfl
private theorem substTag_S (σ : Nat → TagSBCI) : substTag σ .S = .S := rfl
private theorem iterI_zero (u : TagSBCI) : iterI 0 u = u := rfl
private theorem iterI_succ (n : Nat) (u : TagSBCI) : iterI (n + 1) u = .app .I (iterI n u) := rfl
attribute [irreducible] tplBody g78_cons g20_nil iterI
private theorem tagIter_step_cons (n : Nat) {t t1 : TagSBCI} (hs : tagStep t = some t1) : tagIter (n + 1) t = tagIter n t1 := by dsimp only [tagIter]; rw [hs]; rfl
attribute [local irreducible] appendTag compileNamed tagIter encodeDataTag

theorem appendTag_cons_step (h t y g onNil onCons g2 : TagSBCI) :
    ∃ g2_out, tagIter 78 (.app (.app (.app (.app (.app (.app appendTag (.app (.app (compileNamed consLN) h) t)) y) g) onNil) onCons) g2) =
      some (.app (.app (.app onCons h) (mkAppRec 0 t y)) g2_out) := by
  have h0 := tagIter_of_closed_spineIter (mkSubst h t y g onNil onCons g2 .I) spine_cons_78
  have hl : substTag (mkSubst h t y g onNil onCons g2 .I) (.app (.app (.app (.app (.app (.app appendTag (.app (.app (compileNamed consLN) (.var 0)) (.var 1))) (.var 2)) (.var 3)) (.var 4)) (.var 5)) (.var 6)) =
      .app (.app (.app (.app (.app (.app appendTag (.app (.app (compileNamed consLN) h) t)) y) g) onNil) onCons) g2 := by
    simp only [substTag_app, substTag_var, substTag_appendTag, substTag_consLN, mkSubst_0, mkSubst_1, mkSubst_2, mkSubst_3, mkSubst_4, mkSubst_5, mkSubst_6, mkSubst_7]
have hr : substTag (mkSubst h t y g onNil onCons g2 .I) (.app (.app (.app (.var 5) (.var 0)) (mkAppRec 0 (.var 1) (.var 2))) g78_cons) =
.app (.app (.app onCons h) (mkAppRec 0 t y)) (substTag (mkSubst h t y g onNil onCons g2 .I) g78_cons) := by
simp only [substTag_app, substTag_var, substTag_mkAppRec0, mkSubst_0, mkSubst_1, mkSubst_2, mkSubst_3, mkSubst_4, mkSubst_5, mkSubst_6, mkSubst_7]
rw [hl, hr] at h0
exact ⟨_, h0⟩
theorem mkRecApp_nil_base (arg y g onNil onCons g2 : TagSBCI) :
∃ g_out, tagIter 20 (.app (.app (.app (.app (mkRecApp tplBody arg (encodeDataTag []) y) g) onNil) onCons) g2) =
some (.app (.app (.app y onNil) onCons) g_out) := by
have h0 := tagIter_of_closed_spineIter (mkSubst .I .I y g onNil onCons g2 arg) spine_nil_20
have hl : substTag (mkSubst .I .I y g onNil onCons g2 arg) (.app (.app (.app (.app (mkRecApp tplBody (.var 7) (encodeDataTag []) (.var 2)) (.var 3)) (.var 4)) (.var 5)) (.var 6)) =
.app (.app (.app (.app (mkRecApp tplBody arg (encodeDataTag []) y) g) onNil) onCons) g2 := by
dsimp only [mkRecApp]; simp only [substTag_app, substTag_var, substTag_tplBody, substTag_nilData, mkSubst_0, mkSubst_1, mkSubst_2, mkSubst_3, mkSubst_4, mkSubst_5, mkSubst_6, mkSubst_7]
have hr : substTag (mkSubst .I .I y g onNil onCons g2 arg) (.app (.app (.app (.var 2) (.var 4)) (.var 5)) g20_nil) =
.app (.app (.app y onNil) onCons) (substTag (mkSubst .I .I y g onNil onCons g2 arg) g20_nil) := by
simp only [substTag_app, substTag_var, mkSubst_0, mkSubst_1, mkSubst_2, mkSubst_3, mkSubst_4, mkSubst_5, mkSubst_6, mkSubst_7]
rw [hl, hr] at h0
exact ⟨_, h0⟩
theorem mkRecApp_cons_base (arg h t y g onNil onCons g2 : TagSBCI) :
∃ g_out, tagIter 78 (.app (.app (.app (.app (mkRecApp tplBody arg (.app (.app (compileNamed consLN) h) t) y) g) onNil) onCons) g2) =
some (.app (.app (.app onCons h) (.app (.app (.app (.app (.app .B .C) (.app (.app .S .I) .I)) arg) y) t)) g_out) := by
have h0 := tagIter_of_closed_spineIter (mkSubst h t y g onNil onCons g2 arg) spine_cons_rec_78
have hl : substTag (mkSubst h t y g onNil onCons g2 arg) (.app (.app (.app (.app (mkRecApp tplBody (.var 7) (.app (.app (compileNamed consLN) (.var 0)) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.var 5)) (.var 6)) =
.app (.app (.app (.app (mkRecApp tplBody arg (.app (.app (compileNamed consLN) h) t) y) g) onNil) onCons) g2 := by
dsimp only [mkRecApp]; simp only [substTag_app, substTag_var, substTag_tplBody, substTag_consLN, mkSubst_0, mkSubst_1, mkSubst_2, mkSubst_3, mkSubst_4, mkSubst_5, mkSubst_6, mkSubst_7]
have hr : substTag (mkSubst h t y g onNil onCons g2 arg) (.app (.app (.app (.var 5) (.var 0)) (.app (.app (.app (.app (.app .B .C) (.app (.app .S .I) .I)) (.var 7)) (.var 2)) (.var 1))) g78_cons) =
.app (.app (.app onCons h) (.app (.app (.app (.app (.app .B .C) (.app (.app .S .I) .I)) arg) y) t)) (substTag (mkSubst h t y g onNil onCons g2 arg) g78_cons) := by
simp only [substTag_app, substTag_var, substTag_I, substTag_B, substTag_C, substTag_S, mkSubst_0, mkSubst_1, mkSubst_2, mkSubst_3, mkSubst_4, mkSubst_5, mkSubst_6, mkSubst_7]
rw [hl, hr] at h0
exact ⟨_, h0⟩
theorem mkRecApp_nil (n : Nat) (arg y g onNil onCons g2 : TagSBCI) :
∃ g_out, tagIter (n + 20) (.app (.app (.app (.app (mkRecApp (iterI n tplBody) arg (encodeDataTag []) y) g) onNil) onCons) g2) =
some (.app (.app (.app y onNil) onCons) g_out) := by
induction n with
| zero => rw [Nat.zero_add, iterI_zero]; exact mkRecApp_nil_base arg y g onNil onCons g2
| succ k ih =>
obtain ⟨g1, hg1⟩ := ih; refine ⟨g1, ?_⟩
have hadd : k + 1 + 20 = (k + 20) + 1 := Nat.succ_add k 20
have hstep : tagStep (.app (.app (.app (.app (mkRecApp (iterI (k + 1) tplBody) arg (encodeDataTag []) y) g) onNil) onCons) g2) =
some (.app (.app (.app (.app (mkRecApp (iterI k tplBody) arg (encodeDataTag []) y) g) onNil) onCons) g2) := by
rw [iterI_succ]; exact tagStep_mkRecApp_succ _ _ _ _ _ _ _ _
rw [hadd, tagIter_step_cons _ hstep]; exact hg1
theorem mkRecApp_cons (n : Nat) (arg h t y g onNil onCons g2 : TagSBCI) :
∃ g_out, tagIter (n + 78) (.app (.app (.app (.app (mkRecApp (iterI n tplBody) arg (.app (.app (compileNamed consLN) h) t) y) g) onNil) onCons) g2) =
some (.app (.app (.app onCons h) (.app (.app (.app (.app (.app .B .C) (.app (.app .S .I) .I)) arg) y) t)) g_out) := by
induction n with
| zero => rw [Nat.zero_add, iterI_zero]; exact mkRecApp_cons_base arg h t y g onNil onCons g2
| succ k ih =>
obtain ⟨g1, hg1⟩ := ih; refine ⟨g1, ?_⟩
have hadd : k + 1 + 78 = (k + 78) + 1 := Nat.succ_add k 78
have hstep : tagStep (.app (.app (.app (.app (mkRecApp (iterI (k + 1) tplBody) arg (.app (.app (compileNamed consLN) h) t) y) g) onNil) onCons) g2) =
some (.app (.app (.app (.app (mkRecApp (iterI k tplBody) arg (.app (.app (compileNamed consLN) h) t) y) g) onNil) onCons) g2) := by
rw [iterI_succ]; exact tagStep_mkRecApp_succ _ _ _ _ _ _ _ _
rw [hadd, tagIter_step_cons _ hstep]; exact hg1
theorem mkAppRec_nil (n : Nat) (y g onNil onCons g2 : TagSBCI) :
∃ g_out, tagIter (4 + (n + 20)) (.app (.app (.app (.app (mkAppRec n (encodeDataTag []) y) g) onNil) onCons) g2) =
some (.app (.app (.app y onNil) onCons) g_out) := by
obtain ⟨g1, hg1⟩ := mkRecApp_nil n (iterI (n + 1) tplBody) y g onNil onCons g2
refine ⟨g1, ?_⟩; rw [tagIter_add 4 (n + 20), tagIter_mkAppRec_to_mkRecApp]; exact hg1
theorem mkAppRec_cons (n : Nat) (h t y g onNil onCons g2 : TagSBCI) :
∃ g_out, tagIter (4 + (n + 78)) (.app (.app (.app (.app (mkAppRec n (.app (.app (compileNamed consLN) h) t) y) g) onNil) onCons) g2) =
some (.app (.app (.app onCons h) (mkAppRec (n + 1) t y)) g_out) := by
obtain ⟨g1, hg1⟩ := mkRecApp_cons n (iterI (n + 1) tplBody) h t y g onNil onCons g2
refine ⟨g1, ?_⟩
calc
tagIter (4 + (n + 78)) (.app (.app (.app (.app (mkAppRec n (.app (.app (compileNamed consLN) h) t) y) g) onNil) onCons) g2)
= tagIter 4 (.app (.app (.app (.app (mkAppRec n (.app (.app (compileNamed consLN) h) t) y) g) onNil) onCons) g2) >>= tagIter (n + 78) :=
tagIter_add 4 (n + 78) _
_ = some (.app (.app (.app (.app (mkRecApp (iterI n tplBody) (iterI (n + 1) tplBody) (.app (.app (compileNamed consLN) h) t) y) g) onNil) onCons) g2) >>= tagIter (n + 78) :=
congrArg (· >>= tagIter (n + 78)) (tagIter_mkAppRec_to_mkRecApp n (.app (.app (compileNamed consLN) h) t) y g onNil onCons g2)
_ = tagIter (n + 78) (.app (.app (.app (.app (mkRecApp (iterI n tplBody) (iterI (n + 1) tplBody) (.app (.app (compileNamed consLN) h) t) y) g) onNil) onCons) g2) :=
rfl
_ = some (.app (.app (.app onCons h) (mkAppRec (n + 1) t y)) g1) := hg1
end SCombinator.LambdaI