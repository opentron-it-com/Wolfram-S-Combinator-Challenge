import SCombinator.CTSHelpers

namespace SCombinator.LambdaI
open SCombinator

inductive IsHaltTerm : TagSBCI -> Prop where
  | emit0 {rest : TagSBCI} (more : List TagSBCI) : IsHaltTerm rest -> IsHaltTerm (applyList (.app .EMIT0 rest) more)
  | emit1 {rest : TagSBCI} (more : List TagSBCI) : IsHaltTerm rest -> IsHaltTerm (applyList (.app .EMIT1 rest) more)
  | tagH {nf : TagSBCI} : hasTagHLeft nf = true -> IsHaltTerm nf
  | stuck {nf : TagSBCI} : tagStep nf = none -> IsHaltTerm nf

theorem spine_gConsR0X_52 :
    isSafeAppHead (getSpine 52 gConsR0X) = true /\ spineIter 52 gConsR0X = some (getSpine 52 gConsR0X) := by
  decide

theorem spine_gConsR1X_40 :
    isSafeAppHead (getSpine 40 gConsR1X) = true /\ spineIter 40 gConsR1X = some (getSpine 40 gConsR1X) := by
  decide

theorem spine_gR0W_40 :
    isSafeAppHead (getSpine 40 gR0W) = true /\ spineIter 40 gR0W = some (getSpine 40 gR0W) := by
  decide

theorem spine_gR1W_34 :
    isSafeAppHead (getSpine 34 gR1W) = true /\ spineIter 34 gR1W = some (getSpine 34 gR1W) := by
  decide

theorem substTag_app (s : Nat -> TagSBCI) (f a : TagSBCI) :
    substTag s (.app f a) = .app (substTag s f) (substTag s a) := rfl

theorem substTag_var (s : Nat -> TagSBCI) (n : Nat) :
    substTag s (.var n) = s n := rfl

theorem applyList_append (t : TagSBCI) (xs ys : List TagSBCI) :
    applyList t (xs ++ ys) = applyList (applyList t xs) ys := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => simp [applyList, ih]

theorem spine_nilLN_app (a b c : TagSBCI) :
    spineIter 1 (.app (.app (.app (encodeDataTag []) a) b) c) = some (.app (.app a b) c) := by
  dsimp [spineIter, spineStep, encodeDataTag, nilLN, compileNamed, NamedTag.toTag, abs0Tag, findIdxStr, nLam]

theorem spine_nilD_app (a b : TagSBCI) :
    spineIter 2 (.app (.app onNilDVal a) b) = some (.app b a) := by
  dsimp [spineIter, spineStep]

theorem uCtsVal_data_nil (rulesTerm g : TagSBCI) :
    exists d2, tagIter 10 (.app (.app (.app uCtsVal (encodeDataTag [])) rulesTerm) g) = some (.app g d2) := by
  let s0 : Nat -> TagSBCI := fun m =>
    match m with
    | 0 => encodeDataTag []
    | 1 => rulesTerm
    | 2 => g
    | _ => .I
  have h7 : spineIter 7 (.app (.app (.app uCtsVal (encodeDataTag [])) rulesTerm) g) =
      some (.app (.app (.app (encodeDataTag []) onNilDVal) (substTag s0 onConsD2)) g) := by
    have h := spineIter_subst s0 spine_uCts_7
    rw [uCtsS0_eq, onNilD2_eq] at h
    simp only [substTag_app, substTag_var, substTag_of_noVar s0 noVar_uCtsVal,
      substTag_of_noVar s0 noVar_onNilDVal] at h
    exact h
  exact Exists.intro (substTag s0 onConsD2)
    (tagIter_of_spineIter (spineIter_trans h7 (spineIter_trans (spine_nilLN_app _ _ _) (spine_nilD_app _ _))))

theorem isHaltTerm_of_hasTagHLeft {t : TagSBCI} (ht : hasTagHLeft t = true) :
    IsHaltTerm t :=
  IsHaltTerm.tagH ht

inductive AnyCont : TagSBCI -> Prop where
  | tagh : AnyCont .TAGH
  | ci (x : TagSBCI) {g : TagSBCI} : AnyCont g -> AnyCont (.app (.app (.app .C .I) x) g)
  | app (x : TagSBCI) {g : TagSBCI} : AnyCont g -> AnyCont (.app g x)
  | leftI {g : TagSBCI} : AnyCont g -> AnyCont (.app .I g)

theorem anyCont_applyList_reaches_tagH {g : TagSBCI} (hg : AnyCont g)
    (xs : List TagSBCI) (v : TagSBCI) :
    exists k nf, tagIter k (.app (applyList g xs) v) = some nf /\ IsHaltTerm nf := by
  induction hg generalizing xs v with
  | tagh =>
    refine Exists.intro 0 (Exists.intro (.app (applyList .TAGH xs) v) (And.intro rfl ?_))
    exact isHaltTerm_of_hasTagHLeft (hasTagHLeft_applyList xs (t := .TAGH) rfl)
  | @ci x g' _ ih =>
    have h2 : spineIter 2 (.app (.app (.app .C .I) x) g') = some (.app g' x) := by
      dsimp [spineIter, spineStep]
    have hpush : spineIter 2 (.app (applyList (.app (.app (.app .C .I) x) g') xs) v) =
        some (.app (applyList g' (x :: xs)) v) :=
      spineIter_appL v (spineIter_applyList h2 xs)
    cases ih (x :: xs) v with
    | intro k1 hex1 =>
      cases hex1 with
      | intro nf1 hand1 =>
        exact Exists.intro (2 + k1) (Exists.intro nf1
          (And.intro (tagIter_trans (tagIter_of_spineIter hpush) hand1.1) hand1.2))
  | @app x g' _ ih =>
    have happ : applyList (.app g' x) xs = applyList g' (x :: xs) := rfl
    rw [happ]
    exact ih (x :: xs) v
  | @leftI g' _ ih =>
    have h1 : spineIter 1 (.app .I g') = some g' := by
      dsimp [spineIter, spineStep]
    have hpush : spineIter 1 (.app (applyList (.app .I g') xs) v) =
        some (.app (applyList g' xs) v) :=
      spineIter_appL v (spineIter_applyList h1 xs)
    cases ih xs v with
    | intro k1 hex1 =>
      cases hex1 with
      | intro nf1 hand1 =>
        exact Exists.intro (1 + k1) (Exists.intro nf1
          (And.intro (tagIter_trans (tagIter_of_spineIter hpush) hand1.1) hand1.2))

theorem tagIter_wrapEmits_halt (bs : List Bool) {k : Nat} {t nf : TagSBCI}
    (hk : tagIter k t = some nf) (hh : IsHaltTerm nf) :
    tagIter k (wrapEmits bs t) = some (wrapEmits bs nf) /\ IsHaltTerm (wrapEmits bs nf) := by
  refine And.intro (tagIter_wrapEmits bs hk) ?_
  induction bs with
  | nil => exact hh
  | cons b bs ih =>
    cases b with
    | false => exact IsHaltTerm.emit0 List.nil ih
    | true => exact IsHaltTerm.emit1 List.nil ih

def appendListLN : NamedTag :=
  let uApp :=
    nLam ["self", "xs", "ys", "onNil", "onCons", "g"]
      (.var "xs" @#
        nLam ["u", "g1"] (.var "ys" @# .var "onNil" @# .var "onCons" @# .var "g") @#
        nLam ["xh", "xt", "g1"]
          (.var "onCons" @# .var "xh" @#
            (.var "self" @# .var "self" @# .var "xt" @# .var "ys") @#
            (.var "g" @# .var "onNil")) @#
        .var "g")
  uApp @# uApp

def appendListTag : TagSBCI := compileNamed appendListLN

def ctsRecLN : NamedTag :=
  nLam ["app", "self", "data", "rules", "g"]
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
                        ((nI @# .var "app") @# .var "rs" @# (consLN @# .var "r" @# nilLN)) @#
                        (.var "g3" @# .var "u")) @#
                    nLam ["u", "g3"]
                      (.var "self" @# .var "self" @#
                        ((nI @# .var "app") @# .var "ds" @# .var "r") @#
                        ((nI @# .var "app") @# .var "rs" @# (consLN @# .var "r" @# nilLN)) @#
                        (.var "g3" @# .var "u")) @#
                    .var "g2") @#
                .var "g1"))) @#
      .var "g")

def ctsRecBody : TagSBCI := compileNamed (ctsRecLN @# appendListLN)
def ctsUniversalTag : TagSBCI := .app ctsRecBody ctsRecBody

def encodeCfgUniversal (c : CTSConfig) : TagSBCI :=
  .app (.app (.app ctsUniversalTag (encodeDataTag c.data)) (encodeRulesTag c.rules)) .TAGH

theorem noVar_appendListTag : noVar appendListTag = true := by decide
theorem noVar_ctsRecBody : noVar ctsRecBody = true := by decide
theorem noVar_ctsUniversalTag : noVar ctsUniversalTag = true := by decide
def appRecBody : TagSBCI :=
  match appendListTag with | .app f _ => f | _ => .I

def uAppSpine42 : TagSBCI :=
  getSpine 42 (.app (.app (.app (.app (.app (.app appRecBody (.var 0)) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.var 5))

def uAppConsB : TagSBCI :=
  match uAppSpine42 with | .app (.app (.app _ _) b) _ => b | _ => .I

theorem appendListTag_eq : appendListTag = .app appRecBody appRecBody := by decide
theorem noVar_appRecBody : noVar appRecBody = true := by decide
theorem vars_uAppConsB : onlyVarsIn [0, 2, 3, 4, 5] uAppConsB = true := by decide

theorem spine_uApp_head_42 :
    spineIter 42 (.app (.app (.app (.app (.app (.app appRecBody (.var 0)) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.var 5)) =
      some (.app (.app (.app (.var 1) (.app (.app (.app (.var 2) (.var 3)) (.var 4)) (.var 5))) uAppConsB) (.app .I (.var 5))) := by
  decide
def uAppSpine29 : TagSBCI :=
  getSpine 29 (.app (.app (.app uAppConsB (.var 6)) (.var 7)) (.var 8))

def uAppRecTerm : TagSBCI :=
  match uAppSpine29 with | .app (.app (.app (.app _ _) r) _) _ => r | _ => .I

theorem spine_uApp_cons_29 :
    spineIter 29 (.app (.app (.app uAppConsB (.var 6)) (.var 7)) (.var 8)) =
      some (.app (.app (.app (.app (.var 4) (.var 6)) uAppRecTerm)
        (.app (.app (.app .C .I) (.var 3)) (.var 5))) (.var 8)) := by
  decide

theorem spine_uAppRecTerm_4 :
    spineIter 4 (.app (.app (.app uAppRecTerm (.var 3)) (.var 4)) (.var 5)) =
      some (.app (.app (.app (.app (.app (.app (.var 0) (.app .I (.var 0))) (.var 7)) (.var 2)) (.var 3)) (.var 4)) (.var 5)) := by
  decide

theorem vars02345_elim {n : Nat} (hn : ([0, 2, 3, 4, 5] : List Nat).contains n = true) :
    n = 0 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n =>
    cases n with
    | zero => simp at hn
    | succ n =>
      cases n with
      | zero => exact Or.inr (Or.inl rfl)
      | succ n =>
        cases n with
        | zero => exact Or.inr (Or.inr (Or.inl rfl))
        | succ n =>
          cases n with
          | zero => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          | succ n =>
            cases n with
            | zero => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
            | succ n => simp at hn

def IsCPSList (t : TagSBCI) (xs : List TagSBCI) : Prop :=
  match xs with
  | [] =>
    forall (extra : List TagSBCI) (onNil onCons g : TagSBCI),
      exists k, exists more : List TagSBCI, exists g',
        tagIter k (applyList (.app (.app (.app t onNil) onCons) g) extra) =
          some (applyList (.app (.app onNil onCons) g') (more ++ extra)) /\
        (AnyCont g -> AnyCont g')
  | x :: xs' =>
    forall (extra : List TagSBCI) (onNil onCons g : TagSBCI),
      exists k, exists more : List TagSBCI, exists q' g',
        tagIter k (applyList (.app (.app (.app t onNil) onCons) g) extra) =
          some (applyList (.app (.app (.app onCons x) q') g') (more ++ extra)) /\
        IsCPSList q' xs' /\
        (AnyCont g -> AnyCont g')

theorem isCPSList_nil : IsCPSList (encodeDataTag []) [] := by
intro extra onNil onCons g
refine Exists.intro 1 (Exists.intro [] (Exists.intro g (And.intro ?_ (fun hg => hg))))
simpa using tagIter_of_spineIter (spineIter_applyList (spine_nilLN_app onNil onCons g) extra)
theorem isCPSList_cons {x : TagSBCI} {xs : List TagSBCI} {q : TagSBCI}
  (hq : IsCPSList q xs) :
  IsCPSList (.app (.app (compileNamed consLN) x) q) (x :: xs) := by
  intro extra onNil onCons g
  let sCons : Nat -> TagSBCI := fun m =>
  match m with | 10 => x | 11 => q | 13 => onNil | 14 => onCons | 12 => g | _ => .I
  have h17 : spineIter 17 (.app (.app (.app (.app (.app (compileNamed consLN) x) q) onNil) onCons) g) =
  some (.app (.app (.app onCons x) q) (.app (.app (.app .C .I) onNil) g)) := by
    have h := spineIter_subst sCons spine_consLN_17
    simp only [substTag_app, substTag_var, substTag_of_noVar sCons noVar_consLN] at h
    exact h
  refine Exists.intro 17 (Exists.intro [] (Exists.intro q (Exists.intro (.app (.app (.app .C .I) onNil) g)
  (And.intro ?_ (And.intro hq (fun hg => AnyCont.ci onNil hg))))))
  simpa using tagIter_of_spineIter (spineIter_applyList h17 extra)
inductive GoodSelf : Nat -> TagSBCI -> Prop where
  | base : GoodSelf 0 appRecBody
  | step {n : Nat} {s : TagSBCI} : GoodSelf n s -> GoodSelf (n + 1) (.app .I s)
theorem spine_goodSelf {n : Nat} {s : TagSBCI} (hs : GoodSelf n s) (a b c d e f : TagSBCI) :
  spineIter n (.app (.app (.app (.app (.app (.app s a) b) c) d) e) f) =
  some (.app (.app (.app (.app (.app (.app appRecBody a) b) c) d) e) f) := by
  induction hs with
  | base => rfl
  | @step m s' _ ih =>
  have h1 : spineIter 1 (.app (.app (.app (.app (.app (.app (.app .I s') a) b) c) d) e) f) =
  some (.app (.app (.app (.app (.app (.app s' a) b) c) d) e) f) := by
    dsimp [spineIter, spineStep]
  have hstep := spineIter_trans h1 ih
  simpa [Nat.add_comm] using hstep
theorem spine_uApp_self {n : Nat} {s : TagSBCI} (hs : GoodSelf n s) (xt ys onNil onCons g : TagSBCI) :
  spineIter (n + 42) (.app (.app (.app (.app (.app (.app s (.app .I s)) xt) ys) onNil) onCons) g) =
  some (.app (.app (.app xt (.app (.app (.app ys onNil) onCons) g))
  (substTag (fun m => match m with | 0 => .app .I s | 1 => xt | 2 => ys | 3 => onNil | 4 => onCons | 5 => g | _ => .I) uAppConsB)) (.app .I g)) := by
  let sub : Nat -> TagSBCI := fun m => match m with | 0 => .app .I s | 1 => xt | 2 => ys | 3 => onNil | 4 => onCons | 5 => g | _ => .I
  have h42 := spineIter_subst sub spine_uApp_head_42
  simp only [substTag_app, substTag_var, substTag_of_noVar sub noVar_appRecBody] at h42
  exact spineIter_trans (spine_goodSelf hs (.app .I s) xt ys onNil onCons g) h42
theorem spine_mkTplRec_good {n : Nat} {s : TagSBCI} (hs : GoodSelf n s) (xt ys onNil onCons g : TagSBCI) : spineIter (4 + (n + 42)) (.app (.app (.app (substTag (fun m => match m with | 0 => s | 7 => xt | 2 => ys | _ => .var m) uAppRecTerm) onNil) onCons) g) =
  some (.app (.app (.app xt (.app (.app (.app ys onNil) onCons) g))
  (substTag (fun m => match m with | 0 => .app .I s | 1 => xt | 2 => ys | 3 => onNil | 4 => onCons | 5 => g | _ => .I) uAppConsB)) (.app .I g)) :=
  spineIter_trans (by
    let s4 : Nat -> TagSBCI := fun m => match m with | 0 => s | 7 => xt | 2 => ys | 3 => onNil | 4 => onCons | 5 => g | _ => .I
    have h4 := spineIter_subst s4 spine_uAppRecTerm_4
    simp only [substTag_app, substTag_var] at h4
    exact h4) (spine_uApp_self hs xt ys onNil onCons g)
theorem isCPSList_mkTplRec_good : forall {xs ys : List TagSBCI} {n : Nat} {s q1 q2 : TagSBCI},
  GoodSelf n s -> IsCPSList q1 xs -> IsCPSList q2 ys -> IsCPSList (substTag (fun m => match m with | 0 => s | 7 => q1 | 2 => q2 | _ => .var m) uAppRecTerm) (xs ++ ys)
  | [], ys, n, s, q1, q2, hs, hq1, hq2 => by
    simp only [List.nil_append]
    cases ys with
    | nil =>
      intro extra onNil onCons g
      have hrec := spine_mkTplRec_good hs q1 q2 onNil onCons g
      let bCons := substTag (fun m => match m with | 0 => .app .I s | 1 => q1 | 2 => q2 | 3 => onNil | 4 => onCons | 5 => g | _ => .I) uAppConsB
      cases hq1 extra (.app (.app (.app q2 onNil) onCons) g) bCons (.app .I g) with
      | intro k1 hex1 =>
      cases hex1 with
      | intro more1 hex2 =>
      cases hex2 with
      | intro g1 hand1 =>
      have h1_eq : applyList (.app (.app (.app (.app (.app q2 onNil) onCons) g) bCons) g1) (more1 ++ extra) =
      applyList (.app (.app (.app q2 onNil) onCons) g) ([bCons, g1] ++ (more1 ++ extra)) := by { rw [applyList_append _ [bCons, g1]]; rfl }
      cases hq2 ([bCons, g1] ++ (more1 ++ extra)) onNil onCons g with
      | intro k2 hex3 =>
      cases hex3 with
      | intro more2 hex4 =>
      cases hex4 with
      | intro g2 hand2 =>
      refine Exists.intro ((4 + (n + 42)) + (k1 + k2))
        (Exists.intro (more2 ++ ([bCons, g1] ++ more1))
        (Exists.intro g2 (And.intro ?_ hand2.2)))
      have hstep1 := tagIter_of_spineIter (spineIter_applyList hrec extra)
      have hstep2 := hand1.1
      rw [h1_eq] at hstep2
      have hstep3 := hand2.1
      have happ : more2 ++ (([bCons, g1] ++ more1) ++ extra) =
      more2 ++ ([bCons, g1] ++ (more1 ++ extra)) := by simp [List.append_assoc]
      simpa [List.append_assoc] using tagIter_trans hstep1 (tagIter_trans hstep2 hstep3)
    | cons y0 ys' =>
      intro extra onNil onCons g
      have hrec := spine_mkTplRec_good hs q1 q2 onNil onCons g
      let bCons := substTag (fun m => match m with | 0 => .app .I s | 1 => q1 | 2 => q2 | 3 => onNil | 4 => onCons | 5 => g | _ => .I) uAppConsB
      cases hq1 extra (.app (.app (.app q2 onNil) onCons) g) bCons (.app .I g) with
      | intro k1 hex1 =>
      cases hex1 with
      | intro more1 hex2 =>
      cases hex2 with
      | intro g1 hand1 =>
      have h1_eq : applyList (.app (.app (.app (.app (.app q2 onNil) onCons) g) bCons) g1) (more1 ++ extra) =
      applyList (.app (.app (.app q2 onNil) onCons) g) ([bCons, g1] ++ (more1 ++ extra)) := by { rw [applyList_append _ [bCons, g1]]; rfl }
      cases hq2 ([bCons, g1] ++ (more1 ++ extra)) onNil onCons g with
      | intro k2 hex3 =>
      cases hex3 with
      | intro more2 hex4 =>
      cases hex4 with
      | intro q2' hex5 =>
      cases hex5 with
      | intro g2 hand2 =>
      refine Exists.intro ((4 + (n + 42)) + (k1 + k2))
        (Exists.intro (more2 ++ ([bCons, g1] ++ more1))
        (Exists.intro q2' (Exists.intro g2 (And.intro ?_ hand2.2))))
      have hstep1 := tagIter_of_spineIter (spineIter_applyList hrec extra)
      have hstep2 := hand1.1
      rw [h1_eq] at hstep2
      have hstep3 := hand2.1
      have happ : more2 ++ (([bCons, g1] ++ more1) ++ extra) =
      more2 ++ ([bCons, g1] ++ (more1 ++ extra)) := by simp [List.append_assoc]
      simpa [List.append_assoc] using tagIter_trans hstep1 (tagIter_trans hstep2 hstep3)
  | x :: xs', ys, n, s, q1, q2, hs, hq1, hq2 => by
    simp only [List.cons_append]
    intro extra onNil onCons g
    have hrec := spine_mkTplRec_good hs q1 q2 onNil onCons g
    let bCons := substTag (fun m => match m with | 0 => .app .I s | 1 => q1 | 2 => q2 | 3 => onNil | 4 => onCons | 5 => g | _ => .I) uAppConsB
    cases hq1 extra (.app (.app (.app q2 onNil) onCons) g) bCons (.app .I g) with
    | intro k1 hex1 =>
    cases hex1 with
    | intro more1 hex2 =>
    cases hex2 with
    | intro q1' hex3 =>
    cases hex3 with
    | intro g1 hand1 =>
    let sCons : Nat -> TagSBCI := fun m =>
    match m with | 0 => .app .I s | 6 => x | 7 => q1' | 8 => g1 | 2 => q2 | 3 => onNil | 4 => onCons | 5 => g | _ => .I
    have h29 : spineIter 29 (.app (.app (.app bCons x) q1') g1) =
      some (.app (.app (.app (.app onCons x) (substTag (fun m => match m with | 0 => .app .I s | 7 => q1' | 2 => q2 | _ => .var m) uAppRecTerm))
        (.app (.app (.app .C .I) onNil) g)) g1) := by
      have h := spineIter_subst sCons spine_uApp_cons_29
      have hcongr : substTag sCons uAppConsB = bCons := by
        apply substTag_congr_vars _ vars_uAppConsB
        intro m hm
        rcases vars02345_elim hm with rfl | rfl | rfl | rfl | rfl <;> rfl
      simp only [substTag_app, substTag_var, hcongr] at h
      exact h
    refine Exists.intro ((4 + (n + 42)) + (k1 + 29)) (Exists.intro (g1 :: more1) (Exists.intro _ (Exists.intro (.app (.app (.app .C .I) onNil) g) (And.intro ?_ (And.intro (isCPSList_mkTplRec_good (GoodSelf.step hs) hand1.2.1 hq2) (fun hg => AnyCont.ci onNil hg))))))
    exact tagIter_trans (tagIter_of_spineIter (spineIter_applyList hrec extra))
      (tagIter_trans hand1.1 (tagIter_of_spineIter (spineIter_applyList h29 (more1 ++ extra))))
theorem isCPSList_append {xs ys : List TagSBCI} {q1 q2 : TagSBCI}
    (hq1 : IsCPSList q1 xs) (hq2 : IsCPSList q2 ys) :
    IsCPSList (.app (.app appendListTag q1) q2) (xs ++ ys) := by
    rw [appendListTag_eq]
    cases xs with
    | nil =>
      simp only [List.nil_append]
      cases ys with
      | nil =>
        intro extra onNil onCons g
        let sub : Nat -> TagSBCI := fun m => match m with | 0 => appRecBody | 1 => q1 | 2 => q2 | 3 => onNil | 4 => onCons | 5 => g | _ => .I
        have h42 := spineIter_subst sub spine_uApp_head_42
        simp only [substTag_app, substTag_var, substTag_of_noVar sub noVar_appRecBody] at h42
        let bCons := substTag sub uAppConsB
        cases hq1 extra (.app (.app (.app q2 onNil) onCons) g) bCons (.app .I g) with
        | intro k1 hex1 =>
        cases hex1 with
        | intro more1 hex2 =>
        cases hex2 with
        | intro g1 hand1 =>
        have h1_eq : applyList (.app (.app (.app (.app (.app q2 onNil) onCons) g) bCons) g1) (more1 ++ extra) =
        applyList (.app (.app (.app q2 onNil) onCons) g) ([bCons, g1] ++ (more1 ++ extra)) := by { rw [applyList_append _ [bCons, g1]]; rfl }
        cases hq2 ([bCons, g1] ++ (more1 ++ extra)) onNil onCons g with
        | intro k2 hex3 =>
        cases hex3 with
        | intro more2 hex4 =>
        cases hex4 with
        | intro g2 hand2 =>
        refine Exists.intro (42 + (k1 + k2))
          (Exists.intro (more2 ++ ([bCons, g1] ++ more1))
          (Exists.intro g2 (And.intro ?_ hand2.2)))
        have hstep1 := tagIter_of_spineIter (spineIter_applyList h42 extra)
        have hstep2 := hand1.1
        rw [h1_eq] at hstep2
        have hstep3 := hand2.1
        have happ : more2 ++ (([bCons, g1] ++ more1) ++ extra) =
        more2 ++ ([bCons, g1] ++ (more1 ++ extra)) := by simp [List.append_assoc]
        simpa [List.append_assoc] using tagIter_trans hstep1 (tagIter_trans hstep2 hstep3)
      | cons y0 ys' =>
        intro extra onNil onCons g
        let sub : Nat -> TagSBCI := fun m => match m with | 0 => appRecBody | 1 => q1 | 2 => q2 | 3 => onNil | 4 => onCons | 5 => g | _ => .I
        have h42 := spineIter_subst sub spine_uApp_head_42
        simp only [substTag_app, substTag_var, substTag_of_noVar sub noVar_appRecBody] at h42
        let bCons := substTag sub uAppConsB
        cases hq1 extra (.app (.app (.app q2 onNil) onCons) g) bCons (.app .I g) with
        | intro k1 hex1 =>
        cases hex1 with
        | intro more1 hex2 =>
        cases hex2 with
        | intro g1 hand1 =>
        have h1_eq : applyList (.app (.app (.app (.app (.app q2 onNil) onCons) g) bCons) g1) (more1 ++ extra) =
        applyList (.app (.app (.app q2 onNil) onCons) g) ([bCons, g1] ++ (more1 ++ extra)) := by { rw [applyList_append _ [bCons, g1]]; rfl }
        cases hq2 ([bCons, g1] ++ (more1 ++ extra)) onNil onCons g with
        | intro k2 hex3 =>
        cases hex3 with
        | intro more2 hex4 =>
        cases hex4 with
        | intro q2' hex5 =>
        cases hex5 with
        | intro g2 hand2 =>
        refine Exists.intro (42 + (k1 + k2))
          (Exists.intro (more2 ++ ([bCons, g1] ++ more1))
          (Exists.intro q2' (Exists.intro g2 (And.intro ?_ hand2.2))))
        have hstep1 := tagIter_of_spineIter (spineIter_applyList h42 extra)
        have hstep2 := hand1.1
        rw [h1_eq] at hstep2
        have hstep3 := hand2.1
        have happ : more2 ++ (([bCons, g1] ++ more1) ++ extra) =
        more2 ++ ([bCons, g1] ++ (more1 ++ extra)) := by simp [List.append_assoc]
        simpa [List.append_assoc] using tagIter_trans hstep1 (tagIter_trans hstep2 hstep3)
    | cons x xs' =>
      simp only [List.cons_append]
      intro extra onNil onCons g
      let sub : Nat -> TagSBCI := fun m => match m with | 0 => appRecBody | 1 => q1 | 2 => q2 | 3 => onNil | 4 => onCons | 5 => g | _ => .I
      have h42 := spineIter_subst sub spine_uApp_head_42
      simp only [substTag_app, substTag_var, substTag_of_noVar sub noVar_appRecBody] at h42
      let bCons := substTag sub uAppConsB
      cases hq1 extra (.app (.app (.app q2 onNil) onCons) g) bCons (.app .I g) with
      | intro k1 hex1 =>
      cases hex1 with
      | intro more1 hex2 =>
      cases hex2 with
      | intro q1' hex3 =>
      cases hex3 with
      | intro g1 hand1 =>
      let sCons : Nat -> TagSBCI := fun m =>
      match m with | 0 => appRecBody | 6 => x | 7 => q1' | 8 => g1 | 2 => q2 | 3 => onNil | 4 => onCons | 5 => g | _ => .I
      have h29 : spineIter 29 (.app (.app (.app bCons x) q1') g1) =
        some (.app (.app (.app (.app onCons x) (substTag (fun m => match m with | 0 => appRecBody | 7 => q1' | 2 => q2 | _ => .var m) uAppRecTerm))
          (.app (.app (.app .C .I) onNil) g)) g1) := by
        have h := spineIter_subst sCons spine_uApp_cons_29
        have hcongr : substTag sCons uAppConsB = bCons := by
          apply substTag_congr_vars _ vars_uAppConsB
          intro m hm
          rcases vars02345_elim hm with rfl | rfl | rfl | rfl | rfl <;> rfl
        simp only [substTag_app, substTag_var, hcongr] at h
        exact h
      refine Exists.intro (42 + (k1 + 29)) (Exists.intro (g1 :: more1) (Exists.intro _ (Exists.intro (.app (.app (.app .C .I) onNil) g) (And.intro ?_ (And.intro (isCPSList_mkTplRec_good GoodSelf.base hand1.2.1 hq2) (fun hg => AnyCont.ci onNil hg))))))
      exact tagIter_trans (tagIter_of_spineIter (spineIter_applyList h42 extra))
        (tagIter_trans hand1.1 (tagIter_of_spineIter (spineIter_applyList h29 (more1 ++ extra))))
theorem isCPSList_encodeData : forall (xs : List Bool),
    IsCPSList (encodeDataTag xs) (xs.map mkDataItem)
  | [] => isCPSList_nil
  | _ :: bs => isCPSList_cons (isCPSList_encodeData bs)

theorem isCPSList_encodeRules : forall (rs : List (List Bool)),
    IsCPSList (encodeRulesTag rs) (rs.map encodeDataTag)
  | [] => isCPSList_nil
  | _ :: rs => isCPSList_cons (isCPSList_encodeRules rs)
def sUniv0 : TagSBCI :=
  getSpine 7 (.app (.app (.app (.app ctsRecBody (.var 0)) (.var 1)) (.var 2)) (.var 3))

def onNilDU : TagSBCI := match sUniv0 with | .app (.app (.app _ a) _) _ => a | _ => .I
def onConsDU : TagSBCI := match sUniv0 with | .app (.app (.app _ _) b) _ => b | _ => .I

def sUnivD : TagSBCI :=
  getSpine 18 (.app (.app (.app onConsDU (.app (.app (compileNamed pairN) (.var 4)) (.var 5))) (.var 6)) (.var 7))

def restU : TagSBCI := match sUnivD with | .app _ r => r | _ => .I
def sRestU : TagSBCI := getSpine 19 restU
def onNilRU : TagSBCI := match sRestU with | .app (.app (.app _ a) _) _ => a | _ => .I
def onConsRU : TagSBCI := match sRestU with | .app (.app (.app _ _) b) _ => b | _ => .I

def tNilRU : TagSBCI := getSpine 14 (.app (.app onNilRU (.var 10)) (.var 7))
def tConsR0U : TagSBCI := getSpine 69 (.app (.app (.app (sv2 5 (compileNamed sel0N) onConsRU) (.var 8)) (.var 9)) (.var 7))
def tConsR1U : TagSBCI := getSpine 81 (.app (.app (.app (sv2 5 (compileNamed sel1N) onConsRU) (.var 8)) (.var 9)) (.var 7))

def rNextU : TagSBCI := match tConsR0U with | .app (.app _ r) _ => r | _ => .I
def sRNext6 : TagSBCI := getSpine 6 (.app (.app (.app rNextU (.var 13)) (.var 14)) (.var 12))
def cListU : TagSBCI := match sRNext6 with | .app (.app (.app (.app _ c) _) _) _ => c | _ => .I
def dNext1U : TagSBCI := match tConsR1U with | .app (.app (.app _ d) _) _ => d | _ => .I
def gNilRU : TagSBCI := match tNilRU with | .app _ (.app (.app (.app .C .I) x) _) => x | _ => .I
def gConsR0U : TagSBCI := match tConsR0U with | .app _ (.app (.app (.app .C .I) x) _) => x | _ => .I
def gConsR1U : TagSBCI := match tConsR1U with | .app _ (.app (.app (.app .C .I) x) _) => x | _ => .I

theorem noVar_onNilDU : noVar onNilDU = true := by decide
theorem vars_onConsDU : onlyVarsIn [0, 2] onConsDU = true := by decide
theorem vars_onNilRU : onlyVarsIn [0, 6, 7] onNilRU = true := by decide
theorem vars_onConsRU_0 : onlyVarsIn [0, 6, 7] (sv2 5 (compileNamed sel0N) onConsRU) = true := by decide
theorem vars_onConsRU_1 : onlyVarsIn [0, 6, 7] (sv2 5 (compileNamed sel1N) onConsRU) = true := by decide

theorem spine_dNext1U_1 :
    spineIter 1 (.app (.app (.app dNext1U (.var 13)) (.var 14)) (.var 12)) =
      some (.app (.app (.app (.app (.app appendListTag (.var 6)) (.var 8)) (.var 13)) (.var 14)) (.var 12)) := by
  decide

theorem spine_rNextU_6 :
    spineIter 6 (.app (.app (.app rNextU (.var 13)) (.var 14)) (.var 12)) =
      some (.app (.app (.app (.app (.app appendListTag (.var 9)) cListU) (.var 13)) (.var 14)) (.var 12)) := by
  decide

theorem spine_univ_init_7 :
    spineIter 7 (.app (.app (.app (.app ctsRecBody (.var 0)) (.var 1)) (.var 2)) (.var 3)) =
      some (.app (.app (.app (.var 1) onNilDU) onConsDU) (.var 3)) := by
  decide

theorem spine_univ_nilD_2 :
    spineIter 2 (.app (.app onNilDU (.var 10)) (.var 3)) =
      some (.app (.var 3) (.var 10)) := by
  decide

theorem spine_univ_consD_18 :
    spineIter 18 (.app (.app (.app onConsDU (.app (.app (compileNamed pairN) (.var 4)) (.var 5))) (.var 6)) (.var 7)) =
      some (.app (.var 4) restU) := by
  decide

theorem spine_univ_rest_19 :
    spineIter 19 restU =
      some (.app (.app (.app (.var 2) onNilRU) onConsRU) (.var 7)) := by
  decide

theorem spine_univ_nilR_14 :
    spineIter 14 (.app (.app onNilRU (.var 10)) (.var 7)) =
      some (.app (.app (.app (.app (.var 0) (.app .I (.var 0))) (.var 6)) (compileNamed nilLN))
        (.app (.app (.app .C .I) gNilRU) (.var 7))) := by
  decide

theorem spine_univ_consR0_69 :
    spineIter 69 (.app (.app (.app (sv2 5 (compileNamed sel0N) onConsRU) (.var 8)) (.var 9)) (.var 7)) =
      some (.app (.app (.app (.app (.var 0) (.app .I (.var 0))) (.var 6)) rNextU)
        (.app (.app (.app .C .I) gConsR0U) (.var 7))) := by
  decide

theorem spine_univ_consR1_81 :
    spineIter 81 (.app (.app (.app (sv2 5 (compileNamed sel1N) onConsRU) (.var 8)) (.var 9)) (.var 7)) =
      some (.app (.app (.app (.app (.var 0) (.app .I (.var 0))) dNext1U) rNextU)
        (.app (.app (.app .C .I) gConsR1U) (.var 7))) := by
  decide
theorem noVar_nilLN : noVar (compileNamed nilLN) = true := by decide
theorem noVar_sel0N : noVar (compileNamed sel0N) = true := by decide
theorem noVar_sel1N : noVar (compileNamed sel1N) = true := by decide
theorem vars_cListU : onlyVarsIn (8 :: List.nil) cListU = true := by decide

theorem spine_cListU_18 :
    spineIter 18 (.app (.app (.app cListU (.var 13)) (.var 14)) (.var 12)) =
      some (.app (.app (.app (.var 14) (.var 8)) (compileNamed nilLN))
        (.app (.app (.app .C .I) (.var 13)) (.var 12))) := by
  decide

theorem elim_eq8 {n : Nat} (hn : (8 :: List.nil).contains n = true) : n = 8 := by {
  cases n with | zero => simp at hn | succ n => cases n with | zero => simp at hn | succ n => cases n with | zero => simp at hn | succ n => cases n with | zero => simp at hn | succ n => cases n with | zero => simp at hn | succ n => cases n with | zero => simp at hn | succ n => cases n with | zero => simp at hn | succ n => cases n with | zero => simp at hn | succ n => cases n with | zero => rfl | succ n => simp at hn
}

theorem elim_eq89 {n : Nat} (hn : (8 :: 9 :: List.nil).contains n = true) : Or (n = 8) (n = 9) := by {
  cases n with | zero => simp at hn | succ n => cases n with | zero => simp at hn | succ n => cases n with | zero => simp at hn | succ n => cases n with | zero => simp at hn | succ n => cases n with | zero => simp at hn | succ n => cases n with | zero => simp at hn | succ n => cases n with | zero => simp at hn | succ n => cases n with | zero => simp at hn | succ n => cases n with | zero => exact Or.inl rfl | succ n => cases n with | zero => exact Or.inr rfl | succ n => simp at hn
}

theorem elim_eq68 {n : Nat} (hn : (6 :: 8 :: List.nil).contains n = true) : Or (n = 6) (n = 8) := by {
  cases n with | zero => simp at hn | succ n => cases n with | zero => simp at hn | succ n => cases n with | zero => simp at hn | succ n => cases n with | zero => simp at hn | succ n => cases n with | zero => simp at hn | succ n => cases n with | zero => simp at hn | succ n => cases n with | zero => exact Or.inl rfl | succ n => cases n with | zero => simp at hn | succ n => cases n with | zero => exact Or.inr rfl | succ n => simp at hn
}

theorem elim_eq02 {n : Nat} (hn : (0 :: 2 :: List.nil).contains n = true) : Or (n = 0) (n = 2) := by {
  cases n with | zero => exact Or.inl rfl | succ n => cases n with | zero => simp at hn | succ n => cases n with | zero => exact Or.inr rfl | succ n => simp at hn
}

theorem elim_eq067 {n : Nat} (hn : (0 :: 6 :: 7 :: List.nil).contains n = true) : Or (n = 0) (Or (n = 6) (n = 7)) := by {
  cases n with | zero => exact Or.inl rfl | succ n => cases n with | zero => simp at hn | succ n => cases n with | zero => simp at hn | succ n => cases n with | zero => simp at hn | succ n => cases n with | zero => simp at hn | succ n => cases n with | zero => simp at hn | succ n => cases n with | zero => exact Or.inr (Or.inl rfl) | succ n => cases n with | zero => exact Or.inr (Or.inr rfl) | succ n => simp at hn
}

theorem substTag_sv2_local (sub : Nat -> TagSBCI) (k : Nat) (fn body : TagSBCI) :
    substTag sub (sv2 k fn body) =
      substTag (fun m => if m == k then substTag sub fn else sub m) body := by {
  induction body with

  | S => rfl | B => rfl | C => rfl | I => rfl
  | TAG0 => rfl | TAG1 => rfl | TAGH => rfl | EMIT0 => rfl | EMIT1 => rfl
  | var m => dsimp [sv2, substTag]; by_cases hmk : m == k <;> simp [hmk, substTag]
  | app f a ihf iha => simp [sv2, substTag, ihf, iha]
}

theorem anyCont_applyList_local {g : TagSBCI} (hg : AnyCont g) (xs : List TagSBCI) :
    AnyCont (applyList g xs) := by {
  induction xs generalizing g with
  | nil => exact hg
  | cons x xs ih => exact ih (AnyCont.app x hg)
}

theorem anyCont_applyList_reaches_tagH_noarg {g : TagSBCI} (hg : AnyCont g) (xs : List TagSBCI) :
    exists k nf, And (tagIter k (applyList g xs) = some nf) (IsHaltTerm nf) := by {
  induction hg generalizing xs with
  | tagh => {
    refine Exists.intro 0 (Exists.intro (applyList .TAGH xs) (And.intro rfl ?_));
    exact isHaltTerm_of_hasTagHLeft (hasTagHLeft_applyList xs (t := .TAGH) rfl)
  }
  | @ci x g' _ ih => {
    have h2 : spineIter 2 (.app (.app (.app .C .I) x) g') = some (.app g' x) := by dsimp [spineIter, spineStep];
    have hpush : spineIter 2 (applyList (.app (.app (.app .C .I) x) g') xs) = some (applyList g' (x :: xs)) := spineIter_applyList h2 xs;
    cases ih (x :: xs) with | intro k1 hex1 => cases hex1 with | intro nf1 hand1 =>
    exact Exists.intro (2 + k1) (Exists.intro nf1 (And.intro (tagIter_trans (tagIter_of_spineIter hpush) hand1.1) hand1.2))
  }
  | @app x g' _ ih => {
    have happ : applyList (.app g' x) xs = applyList g' (x :: xs) := rfl;
    rw [happ]; exact ih (x :: xs)
  }
  | @leftI g' _ ih => {
    have h1 : spineIter 1 (.app .I g') = some g' := by dsimp [spineIter, spineStep];
    have hpush : spineIter 1 (applyList (.app .I g') xs) = some (applyList g' xs) := spineIter_applyList h1 xs;
    cases ih xs with | intro k1 hex1 => cases hex1 with | intro nf1 hand1 =>
    exact Exists.intro (1 + k1) (Exists.intro nf1 (And.intro (tagIter_trans (tagIter_of_spineIter hpush) hand1.1) hand1.2))
  }
}

def leftHead : TagSBCI -> TagSBCI
  | .app f _ => leftHead f
  | t => t

theorem leftHead_applyList (t : TagSBCI) (xs : List TagSBCI) :
    leftHead (applyList t xs) = leftHead t := by {
  induction xs generalizing t with
  | nil => rfl
  | cons y ys ih => exact ih (.app t y)
}

theorem tagStep_app_of_leftHead_emit : forall {f f' a : TagSBCI},
    Or (leftHead f = .EMIT0) (leftHead f = .EMIT1) ->
    tagStep f = some f' ->
    tagStep (.app f a) = some (.app f' a)
  | .S, _, _, hl, _ => by simp [leftHead] at hl
  | .B, _, _, hl, _ => by simp [leftHead] at hl
  | .C, _, _, hl, _ => by simp [leftHead] at hl
  | .I, _, _, hl, _ => by simp [leftHead] at hl
  | .TAG0, _, _, hl, _ => by simp [leftHead] at hl
  | .TAG1, _, _, hl, _ => by simp [leftHead] at hl
  | .TAGH, _, _, hl, _ => by simp [leftHead] at hl
  | .var _, _, _, hl, _ => by simp [leftHead] at hl
  | .EMIT0, _, _, _, hf => by simp [tagStep] at hf
  | .EMIT1, _, _, _, hf => by simp [tagStep] at hf
  | .app .I _, _, _, hl, _ => by simp [leftHead] at hl
  | .app (.app .I _) _, _, _, hl, _ => by simp [leftHead] at hl
  | .app (.app .B _) _, _, _, hl, _ => by simp [leftHead] at hl
  | .app (.app .C _) _, _, _, hl, _ => by simp [leftHead] at hl
  | .app (.app .S _) _, _, _, hl, _ => by simp [leftHead] at hl
  | .app .S _, _, _, _, hf => by simp only [tagStep] at hf; simp [tagStep, hf]
  | .app .B _, _, _, _, hf => by simp only [tagStep] at hf; simp [tagStep, hf]
  | .app .C _, _, _, _, hf => by simp only [tagStep] at hf; simp [tagStep, hf]
  | .app .TAG0 _, _, _, _, hf => by simp only [tagStep] at hf; simp [tagStep, hf]
  | .app .TAG1 _, _, _, _, hf => by simp only [tagStep] at hf; simp [tagStep, hf]
  | .app .TAGH _, _, _, _, hf => by simp only [tagStep] at hf; simp [tagStep, hf]
  | .app .EMIT0 _, _, _, _, hf => by simp only [tagStep] at hf; simp [tagStep, hf]
  | .app .EMIT1 _, _, _, _, hf => by simp only [tagStep] at hf; simp [tagStep, hf]
  | .app (.var _) _, _, _, _, hf => by simp only [tagStep] at hf; simp [tagStep, hf]
  | .app (.app .TAG0 _) _, _, _, _, hf => by simp only [tagStep] at hf; simp [tagStep, hf]
  | .app (.app .TAG1 _) _, _, _, _, hf => by simp only [tagStep] at hf; simp [tagStep, hf]
  | .app (.app .TAGH _) _, _, _, _, hf => by simp only [tagStep] at hf; simp [tagStep, hf]
  | .app (.app .EMIT0 _) _, _, _, _, hf => by simp only [tagStep] at hf; simp [tagStep, hf]
  | .app (.app .EMIT1 _) _, _, _, _, hf => by simp only [tagStep] at hf; simp [tagStep, hf]
  | .app (.app (.var _) _) _, _, _, _, hf => by simp only [tagStep] at hf; simp [tagStep, hf]
  | .app (.app (.app f1 f2) f3) f4, _, _, _, hf => by {
    cases f1 with
    | S => simp only [tagStep] at hf; simp [tagStep, hf]
    | B => simp only [tagStep] at hf; simp [tagStep, hf]
    | C => simp only [tagStep] at hf; simp [tagStep, hf]
    | I => simp only [tagStep] at hf; simp [tagStep, hf]
    | TAG0 => simp only [tagStep] at hf; simp [tagStep, hf]
    | TAG1 => simp only [tagStep] at hf; simp [tagStep, hf]
    | TAGH => simp only [tagStep] at hf; simp [tagStep, hf]
    | EMIT0 => simp only [tagStep] at hf; simp [tagStep, hf]
    | EMIT1 => simp only [tagStep] at hf; simp [tagStep, hf]
    | var _ => simp only [tagStep] at hf; simp [tagStep, hf]
    | app _ _ => simp only [tagStep] at hf; simp [tagStep, hf]
  }

theorem tagStep_applyList_emit_aux : forall (more : List TagSBCI) {t t' : TagSBCI},
    Or (leftHead t = .EMIT0) (leftHead t = .EMIT1) ->
    tagStep t = some t' ->
    tagStep (applyList t more) = some (applyList t' more)
  | [], _, _, _, ht => ht
  | y :: ys, t, t', hl, ht =>
    tagStep_applyList_emit_aux ys (t := .app t y) (t' := .app t' y) hl (tagStep_app_of_leftHead_emit hl ht)

theorem tagIter_applyList_emit (b : Bool) (more : List TagSBCI) :
    forall {k : Nat} {x u : TagSBCI},
      tagIter k x = some u ->
      tagIter k (applyList (.app (if b then .EMIT1 else .EMIT0) x) more) =
        some (applyList (.app (if b then .EMIT1 else .EMIT0) u) more)
  | 0, x, u, h => by { simp only [tagIter, Option.some.injEq] at h; simp [tagIter, h] }
  | k + 1, x, u, h => by {
    simp only [tagIter] at h;
    cases hs : tagStep x with
    | none => rw [hs] at h; cases h
    | some w =>
      rw [hs] at h;
      have hstep : tagStep (applyList (.app (if b then .EMIT1 else .EMIT0) x) more) =
          some (applyList (.app (if b then .EMIT1 else .EMIT0) w) more) := by {
        refine tagStep_applyList_emit_aux more ?_ ?_;
        { cases b <;> simp [leftHead] };
        { cases b <;> dsimp [tagStep, Option.map] <;> rw [hs] <;> rfl }
      };
      dsimp [tagIter]; rw [hstep];
      exact tagIter_applyList_emit b more h
  }

inductive GoodCtsSelf : Nat -> TagSBCI -> Prop where
  | base : GoodCtsSelf 0 ctsRecBody
  | step {n : Nat} {s : TagSBCI} : GoodCtsSelf n s -> GoodCtsSelf (n + 1) (.app .I s)

theorem spine_goodCtsSelf {n : Nat} {s : TagSBCI} (hs : GoodCtsSelf n s) (a b c d : TagSBCI) :
    spineIter n (.app (.app (.app (.app s a) b) c) d) =
      some (.app (.app (.app (.app ctsRecBody a) b) c) d) := by {
  induction hs with
  | base => rfl
  | @step m s' _ ih =>
    have h1 : spineIter 1 (.app (.app (.app (.app (.app .I s') a) b) c) d) =
        some (.app (.app (.app (.app s' a) b) c) d) := by dsimp [spineIter, spineStep];
    have hstep := spineIter_trans h1 ih;
    simpa [Nat.add_comm] using hstep
}
theorem isCPSList_cListU (rT : TagSBCI) :
    IsCPSList (substTag (fun m => match m with | 8 => rT | _ => .I) cListU) (rT :: List.nil) := by {
  intro extra onNil onCons g;
  let sC : Nat -> TagSBCI := fun m => match m with | 8 => rT | 13 => onNil | 14 => onCons | 12 => g | _ => .I;
  have h18 : spineIter 18 (.app (.app (.app (substTag (fun m => match m with | 8 => rT | _ => .I) cListU) onNil) onCons) g) =
      some (.app (.app (.app onCons rT) (compileNamed nilLN)) (.app (.app (.app .C .I) onNil) g)) := by {
    have h := spineIter_subst sC spine_cListU_18;
    have hcongr : substTag sC cListU = substTag (fun m => match m with | 8 => rT | _ => .I) cListU := by {
      apply substTag_congr_vars _ vars_cListU;
      intro m hm; have hm8 := elim_eq8 hm; subst hm8; rfl
    };
    simp only [substTag_app, substTag_var, substTag_of_noVar sC noVar_nilLN, hcongr] at h; exact h
  };
  refine Exists.intro 18 (Exists.intro List.nil (Exists.intro (compileNamed nilLN)
    (Exists.intro (.app (.app (.app .C .I) onNil) g)
      (And.intro ?_ (And.intro isCPSList_nil (fun hg => AnyCont.ci onNil hg))))));
  simpa using tagIter_of_spineIter (spineIter_applyList h18 extra)
}

theorem isCPSList_rNextU {sub : Nat -> TagSBCI} {r : List Bool} {rs : List (List Bool)}
    (hr : sub 8 = encodeDataTag r)
    (hrs : IsCPSList (sub 9) (rs.map encodeDataTag)) :
    IsCPSList (substTag sub rNextU) ((rs ++ (r :: List.nil)).map encodeDataTag) := by {
  rw [List.map_append, List.map_singleton];
  rw [Eq.symm hr];
  let subC : Nat -> TagSBCI := fun m => match m with | 8 => sub 8 | 9 => sub 9 | 13 => .I | 14 => .I | 12 => .I | _ => .I;
  have hcList : IsCPSList (substTag subC cListU) (sub 8 :: List.nil) := by {
    have hcongr : substTag subC cListU = substTag (fun m => match m with | 8 => sub 8 | _ => .I) cListU := by {
      apply substTag_congr_vars _ vars_cListU;
      intro m hm; have hm8 := elim_eq8 hm; subst hm8; rfl
    };
    rw [hcongr]; exact isCPSList_cListU (sub 8)
  };
  have happ := isCPSList_append hrs hcList;
  cases hmap : (rs.map encodeDataTag ++ (sub 8 :: List.nil)) with
  | nil => {
    rw [hmap] at happ; intro extra onNil onCons g;
    let sR : Nat -> TagSBCI := fun m => match m with | 8 => sub 8 | 9 => sub 9 | 13 => onNil | 14 => onCons | 12 => g | _ => .I;
    have h6 : spineIter 6 (.app (.app (.app (substTag sub rNextU) onNil) onCons) g) =
        some (.app (.app (.app (.app (.app appendListTag (sub 9)) (substTag subC cListU)) onNil) onCons) g) := by {
      have h := spineIter_subst sR spine_rNextU_6;
      have hcongr1 : substTag sR rNextU = substTag sub rNextU := by {
        apply substTag_congr_vars _ (by decide : onlyVarsIn (8 :: 9 :: List.nil) rNextU = true);
        intro m hm; rcases elim_eq89 hm with rfl | rfl <;> rfl
      };
      have hcongr2 : substTag sR cListU = substTag subC cListU := by {
        apply substTag_congr_vars _ vars_cListU;
        intro m hm; have hm8 := elim_eq8 hm; subst hm8; rfl
      };
      simp only [substTag_app, substTag_var, substTag_of_noVar sR noVar_appendListTag, hcongr1, hcongr2] at h; exact h
    };
    cases happ extra onNil onCons g with | intro k2 h2 => cases h2 with | intro more2 h3 => cases h3 with | intro g2 h4 =>
    exact Exists.intro (6 + k2) (Exists.intro more2 (Exists.intro g2 (And.intro (tagIter_trans (tagIter_of_spineIter (spineIter_applyList h6 extra)) h4.1) h4.2)))
  }
  | cons y ys => {
    rw [hmap] at happ; intro extra onNil onCons g;
    let sR : Nat -> TagSBCI := fun m => match m with | 8 => sub 8 | 9 => sub 9 | 13 => onNil | 14 => onCons | 12 => g | _ => .I;
    have h6 : spineIter 6 (.app (.app (.app (substTag sub rNextU) onNil) onCons) g) =
        some (.app (.app (.app (.app (.app appendListTag (sub 9)) (substTag subC cListU)) onNil) onCons) g) := by {
      have h := spineIter_subst sR spine_rNextU_6;
      have hcongr1 : substTag sR rNextU = substTag sub rNextU := by {
        apply substTag_congr_vars _ (by decide : onlyVarsIn (8 :: 9 :: List.nil) rNextU = true);
        intro m hm; rcases elim_eq89 hm with rfl | rfl <;> rfl
      };
      have hcongr2 : substTag sR cListU = substTag subC cListU := by {
        apply substTag_congr_vars _ vars_cListU;
        intro m hm; have hm8 := elim_eq8 hm; subst hm8; rfl
      };
      simp only [substTag_app, substTag_var, substTag_of_noVar sR noVar_appendListTag, hcongr1, hcongr2] at h; exact h
    };
    cases happ extra onNil onCons g with | intro k2 h2 => cases h2 with | intro more2 h3 => cases h3 with | intro q2 h4 => cases h4 with | intro g2 h5 =>
    exact Exists.intro (6 + k2) (Exists.intro more2 (Exists.intro q2 (Exists.intro g2 (And.intro (tagIter_trans (tagIter_of_spineIter (spineIter_applyList h6 extra)) h5.1) h5.2))))
  }
}

theorem isCPSList_dNext1U {sub : Nat -> TagSBCI} {ds r : List Bool}
    (hds : IsCPSList (sub 6) (ds.map mkDataItem))
    (hr : IsCPSList (sub 8) (r.map mkDataItem)) :
    IsCPSList (substTag sub dNext1U) ((ds ++ r).map mkDataItem) := by {
  rw [List.map_append];
  have happ := isCPSList_append hds hr;
  cases hmap : (ds.map mkDataItem ++ r.map mkDataItem) with
  | nil => {
    rw [hmap] at happ; intro extra onNil onCons g;
    let sD : Nat -> TagSBCI := fun m => match m with | 6 => sub 6 | 8 => sub 8 | 13 => onNil | 14 => onCons | 12 => g | _ => .I;
    have h1 : spineIter 1 (.app (.app (.app (substTag sub dNext1U) onNil) onCons) g) =
        some (.app (.app (.app (.app (.app appendListTag (sub 6)) (sub 8)) onNil) onCons) g) := by {
      have h := spineIter_subst sD spine_dNext1U_1;
      have hcongr : substTag sD dNext1U = substTag sub dNext1U := by {
        apply substTag_congr_vars _ (by decide : onlyVarsIn (6 :: 8 :: List.nil) dNext1U = true);
        intro m hm; rcases elim_eq68 hm with rfl | rfl <;> rfl
      };
      simp only [substTag_app, substTag_var, substTag_of_noVar sD noVar_appendListTag, hcongr] at h; exact h
    };
    cases happ extra onNil onCons g with | intro k2 h2 => cases h2 with | intro more2 h3 => cases h3 with | intro g2 h4 =>
    exact Exists.intro (1 + k2) (Exists.intro more2 (Exists.intro g2 (And.intro (tagIter_trans (tagIter_of_spineIter (spineIter_applyList h1 extra)) h4.1) h4.2)))
  }
  | cons y ys => {
    rw [hmap] at happ; intro extra onNil onCons g;
    let sD : Nat -> TagSBCI := fun m => match m with | 6 => sub 6 | 8 => sub 8 | 13 => onNil | 14 => onCons | 12 => g | _ => .I;
    have h1 : spineIter 1 (.app (.app (.app (substTag sub dNext1U) onNil) onCons) g) =
        some (.app (.app (.app (.app (.app appendListTag (sub 6)) (sub 8)) onNil) onCons) g) := by {
      have h := spineIter_subst sD spine_dNext1U_1;
      have hcongr : substTag sD dNext1U = substTag sub dNext1U := by {
        apply substTag_congr_vars _ (by decide : onlyVarsIn (6 :: 8 :: List.nil) dNext1U = true);
        intro m hm; rcases elim_eq68 hm with rfl | rfl <;> rfl
      };
      simp only [substTag_app, substTag_var, substTag_of_noVar sD noVar_appendListTag, hcongr] at h; exact h
    };
    cases happ extra onNil onCons g with | intro k2 h2 => cases h2 with | intro more2 h3 => cases h3 with | intro q2 h4 => cases h4 with | intro g2 h5 =>
    exact Exists.intro (1 + k2) (Exists.intro more2 (Exists.intro q2 (Exists.intro g2 (And.intro (tagIter_trans (tagIter_of_spineIter (spineIter_applyList h1 extra)) h5.1) h5.2))))
  }
}
inductive EmitsList : List Bool -> TagSBCI -> TagSBCI -> Prop where
  | nil (t : TagSBCI) : EmitsList List.nil t t
  | cons (b : Bool) (more : List TagSBCI) {bs : List Bool} {t' u : TagSBCI} :
      EmitsList bs t' u ->
      EmitsList (b :: bs) t' (applyList (.app (if b then .EMIT1 else .EMIT0) u) more)

theorem emitsList_halt {bs : List Bool} {t' u : TagSBCI} (he : EmitsList bs t' u)
    {k : Nat} {nf : TagSBCI} (hk : tagIter k t' = some nf) (hh : IsHaltTerm nf) :
    exists nf', And (tagIter k u = some nf') (IsHaltTerm nf') := by {
  induction he generalizing k nf with
  | nil _ => exact Exists.intro nf (And.intro hk hh)
  | cons b more _ ih =>
    cases ih hk hh with | intro nf' h1 =>
    refine Exists.intro (applyList (.app (if b then .EMIT1 else .EMIT0) nf') more)
      (And.intro (tagIter_applyList_emit b more h1.1) ?_);
    cases b with
    | false => exact IsHaltTerm.emit0 more h1.2
    | true => exact IsHaltTerm.emit1 more h1.2
}

def IsUnivState (t : TagSBCI) (c : CTSConfig) : Prop :=
  exists nh na sh sa qD qR g extra,
    And (GoodCtsSelf nh sh)
      (And (GoodCtsSelf na sa)
        (And (IsCPSList qD (c.data.map mkDataItem))
          (And (IsCPSList qR (c.rules.map encodeDataTag))
            (And (AnyCont g)
              (t = applyList (.app (.app (.app (.app sh sa) qD) qR) g) extra)))))

def ctsTrace : Nat -> CTSConfig -> List Bool
  | 0, _ => List.nil
  | n + 1, c =>
    match c.data, c.rules with
    | List.nil, _ => List.nil
    | _, List.nil => List.nil
    | b :: _, _ :: _ => b :: ctsTrace n (ctsStep c)

def TagSimulates (n : Nat) (t : TagSBCI) (c : CTSConfig) : Prop :=
  exists k t' u, And (tagIter k t = some u) (And (EmitsList (ctsTrace n c) t' u) (IsUnivState t' (ctsIter n c)))

theorem isUnivState_encodeCfgUniversal (c : CTSConfig) :
    IsUnivState (encodeCfgUniversal c) c :=
  Exists.intro 0 (Exists.intro 0 (Exists.intro ctsRecBody (Exists.intro ctsRecBody
    (Exists.intro (encodeDataTag c.data) (Exists.intro (encodeRulesTag c.rules)
      (Exists.intro .TAGH (Exists.intro List.nil
        (And.intro GoodCtsSelf.base (And.intro GoodCtsSelf.base
          (And.intro (isCPSList_encodeData c.data)
            (And.intro (isCPSList_encodeRules c.rules)
              (And.intro AnyCont.tagh rfl))))))))))))theorem isUnivState_step {t : TagSBCI} {c : CTSConfig} (hs : IsUnivState t c) :
    exists k t' u,
      And (tagIter k t = some u)
        (And (EmitsList (match c.data, c.rules with | b :: _, _ :: _ => b :: List.nil | _, _ => List.nil) t' u)
          (IsUnivState t' (ctsStep c))) := by {
  cases hd : c.data with
  | nil => {
    have hstep : ctsStep c = c := by simp [ctsStep, hd];
    rw [hstep]; exact Exists.intro 0 (Exists.intro t (Exists.intro t (And.intro rfl (And.intro (EmitsList.nil t) hs))))
  }
  | cons b ds => {
    cases hr : c.rules with
    | nil => {
      have hstep : ctsStep c = c := by simp [ctsStep, hd, hr];
      rw [hstep]; exact Exists.intro 0 (Exists.intro t (Exists.intro t (And.intro rfl (And.intro (EmitsList.nil t) hs))))
    }
    | cons r rs => {
      cases hs with | intro nh h1 => cases h1 with | intro na h2 => cases h2 with | intro sh h3 => cases h3 with | intro sa h4 =>
      cases h4 with | intro qD h5 => cases h5 with | intro qR h6 => cases h6 with | intro g h7 => cases h7 with | intro extra h8 =>
      have hsh := h8.1; have hsa := h8.2.1; have hqD := h8.2.2.1; have hqR := h8.2.2.2.1; have hg := h8.2.2.2.2.1;
      rw [h8.2.2.2.2.2]; rw [hd, List.map_cons] at hqD; rw [hr, List.map_cons] at hqR;
      let sub0 : Nat -> TagSBCI := fun m => match m with | 0 => sa | 1 => qD | 2 => qR | 3 => g | _ => .I;
      have hinit : spineIter (nh + 7) (.app (.app (.app (.app sh sa) qD) qR) g) =
          some (.app (.app (.app qD onNilDU) (substTag sub0 onConsDU)) g) := by {
        have h7s := spineIter_subst sub0 spine_univ_init_7;
        simp only [substTag_app, substTag_var, substTag_of_noVar sub0 noVar_ctsRecBody, substTag_of_noVar sub0 noVar_onNilDU] at h7s;
        exact spineIter_trans (spine_goodCtsSelf hsh sa qD qR g) h7s
      };
      cases hqD extra onNilDU (substTag sub0 onConsDU) g with | intro k1 h1' => cases h1' with | intro more1 h2' => cases h2' with | intro qD' h3' => cases h3' with | intro g1 h4' =>
      have hk1 := h4'.1; have hqD' := h4'.2.1; have hg1 := h4'.2.2;
      let subD : Nat -> TagSBCI := fun m => match m with | 0 => sa | 2 => qR | 4 => if b then .EMIT1 else .EMIT0 | 5 => if b then compileNamed sel1N else compileNamed sel0N | 6 => qD' | 7 => g1 | _ => .I;
      have h18 : spineIter 18 (.app (.app (.app (substTag sub0 onConsDU) (mkDataItem b)) qD') g1) =
          some (.app (if b then .EMIT1 else .EMIT0) (substTag subD restU)) := by {
        have h := spineIter_subst subD spine_univ_consD_18;
        have hcongr : substTag subD onConsDU = substTag sub0 onConsDU := by {
          apply substTag_congr_vars _ vars_onConsDU;
          intro m hm; rcases elim_eq02 hm with rfl | rfl <;> rfl
        };
        simp only [substTag_app, substTag_var, substTag_of_noVar subD noVar_pairN, hcongr] at h;
        cases b <;> simpa [subD, mkDataItem] using h
      };
      have h19 : spineIter 19 (substTag subD restU) =
          some (.app (.app (.app qR (substTag subD onNilRU)) (substTag subD onConsRU)) g1) := by {
        have h := spineIter_subst subD spine_univ_rest_19;
        simp only [substTag_app, substTag_var] at h; exact h
      };
      cases hqR List.nil (substTag subD onNilRU) (substTag subD onConsRU) g1 with | intro k2 h1'' => cases h1'' with | intro more2 h2'' => cases h2'' with | intro qR' h3'' => cases h3'' with | intro g2 h4'' =>
      have hk2 : tagIter k2 (.app (.app (.app qR (substTag subD onNilRU)) (substTag subD onConsRU)) g1) =
          some (applyList (.app (.app (.app (substTag subD onConsRU) (encodeDataTag r)) qR') g2) (more2 ++ List.nil)) := h4''.1;
      have hqR' := h4''.2.1; have hg2 := h4''.2.2;
      have hstepCfg : ctsStep c = { data := ds ++ (if b then r else List.nil), rules := rs ++ (r :: List.nil) } := by { simp [ctsStep, hd, hr] };
      rw [hstepCfg];
      cases b with
      | false => {
        let subR0 : Nat -> TagSBCI := fun m => match m with | 0 => sa | 6 => qD' | 7 => g2 | 8 => encodeDataTag r | 9 => qR' | _ => .I;
        have h69 : spineIter 69 (.app (.app (.app (substTag subD onConsRU) (encodeDataTag r)) qR') g2) =
            some (.app (.app (.app (.app sa (.app .I sa)) qD') (substTag subR0 rNextU))
              (.app (.app (.app .C .I) (substTag subR0 gConsR0U)) g2)) := by {
          have h := spineIter_subst subR0 spine_univ_consR0_69;
          have hcongr : substTag subR0 (sv2 5 (compileNamed sel0N) onConsRU) = substTag subD onConsRU := by {
            rw [substTag_sv2_local];
            apply substTag_congr_vars _ (by decide : onlyVarsIn (0 :: 5 :: 6 :: List.nil) onConsRU = true);
            intro m hm;
            cases m with
            | zero => rfl

            | succ m => cases m with | zero => simp at hm | succ m => cases m with | zero => simp at hm | succ m => cases m with | zero => simp at hm | succ m => cases m with | zero => simp at hm | succ m => cases m with | zero => rfl | succ m => cases m with | zero => rfl | succ m => simp at hm
          };          simp only [substTag_app, substTag_var, hcongr] at h; exact h
        };
        have hgFin : AnyCont (.app (.app (.app .C .I) (substTag subR0 gConsR0U)) g2) := AnyCont.ci _ (hg2 (hg1 hg));
        have hdFin : IsCPSList qD' ((ds ++ List.nil).map mkDataItem) := by simpa using hqD';
        have hrFin : IsCPSList (substTag subR0 rNextU) ((rs ++ (r :: List.nil)).map encodeDataTag) := isCPSList_rNextU rfl hqR';
        refine Exists.intro ((nh + 7) + (k1 + (18 + (19 + (k2 + 69))))) (Exists.intro _ (Exists.intro _ (And.intro ?_
          (And.intro (EmitsList.cons false (more1 ++ extra) (EmitsList.nil _))
            (Exists.intro na (Exists.intro (na + 1) (Exists.intro sa (Exists.intro (.app .I sa)
              (Exists.intro qD' (Exists.intro (substTag subR0 rNextU) (Exists.intro _
                (Exists.intro (more2 ++ List.nil) (And.intro hsa (And.intro (GoodCtsSelf.step hsa)
                  (And.intro hdFin (And.intro hrFin (And.intro hgFin rfl)))))))))))))))));
        have st1 := tagIter_of_spineIter (spineIter_applyList hinit extra);
        have st2 := hk1;
        have st3 := tagIter_of_spineIter (spineIter_applyList h18 (more1 ++ extra));
        have st4 := tagIter_applyList_emit false (more1 ++ extra) (tagIter_of_spineIter h19);
        have st5 := tagIter_applyList_emit false (more1 ++ extra) hk2;
        have st6 := tagIter_applyList_emit false (more1 ++ extra) (tagIter_of_spineIter (spineIter_applyList h69 (more2 ++ List.nil)));
        exact tagIter_trans st1 (tagIter_trans st2 (tagIter_trans st3 (tagIter_trans st4 (tagIter_trans st5 st6))))
      }
      | true => {
        let subR1 : Nat -> TagSBCI := fun m => match m with | 0 => sa | 6 => qD' | 7 => g2 | 8 => encodeDataTag r | 9 => qR' | _ => .I;
        have h81 : spineIter 81 (.app (.app (.app (substTag subD onConsRU) (encodeDataTag r)) qR') g2) =
            some (.app (.app (.app (.app sa (.app .I sa)) (substTag subR1 dNext1U)) (substTag subR1 rNextU))
              (.app (.app (.app .C .I) (substTag subR1 gConsR1U)) g2)) := by {
          have h := spineIter_subst subR1 spine_univ_consR1_81;
          have hcongr : substTag subR1 (sv2 5 (compileNamed sel1N) onConsRU) = substTag subD onConsRU := by {
            rw [substTag_sv2_local];
            apply substTag_congr_vars _ (by decide : onlyVarsIn (0 :: 5 :: 6 :: List.nil) onConsRU = true);
            intro m hm;
            cases m with
            | zero => rfl

            | succ m => cases m with | zero => simp at hm | succ m => cases m with | zero => simp at hm | succ m => cases m with | zero => simp at hm | succ m => cases m with | zero => simp at hm | succ m => cases m with | zero => rfl | succ m => cases m with | zero => rfl | succ m => simp at hm
          };          simp only [substTag_app, substTag_var, hcongr] at h; exact h
        };
        have hgFin : AnyCont (.app (.app (.app .C .I) (substTag subR1 gConsR1U)) g2) := AnyCont.ci _ (hg2 (hg1 hg));
        have hdFin : IsCPSList (substTag subR1 dNext1U) ((ds ++ r).map mkDataItem) := isCPSList_dNext1U hqD' (isCPSList_encodeData r);
        have hrFin : IsCPSList (substTag subR1 rNextU) ((rs ++ (r :: List.nil)).map encodeDataTag) := isCPSList_rNextU rfl hqR';
        refine Exists.intro ((nh + 7) + (k1 + (18 + (19 + (k2 + 81))))) (Exists.intro _ (Exists.intro _ (And.intro ?_
          (And.intro (EmitsList.cons true (more1 ++ extra) (EmitsList.nil _))
            (Exists.intro na (Exists.intro (na + 1) (Exists.intro sa (Exists.intro (.app .I sa)
              (Exists.intro (substTag subR1 dNext1U) (Exists.intro (substTag subR1 rNextU) (Exists.intro _
                (Exists.intro (more2 ++ List.nil) (And.intro hsa (And.intro (GoodCtsSelf.step hsa)
                  (And.intro hdFin (And.intro hrFin (And.intro hgFin rfl)))))))))))))))));
        have st1 := tagIter_of_spineIter (spineIter_applyList hinit extra);
        have st2 := hk1;
        have st3 := tagIter_of_spineIter (spineIter_applyList h18 (more1 ++ extra));
        have st4 := tagIter_applyList_emit true (more1 ++ extra) (tagIter_of_spineIter h19);
        have st5 := tagIter_applyList_emit true (more1 ++ extra) hk2;
        have st6 := tagIter_applyList_emit true (more1 ++ extra) (tagIter_of_spineIter (spineIter_applyList h81 (more2 ++ List.nil)));
        exact tagIter_trans st1 (tagIter_trans st2 (tagIter_trans st3 (tagIter_trans st4 (tagIter_trans st5 st6))))
      }
    }
  }
}theorem isUnivState_iter {t : TagSBCI} {c : CTSConfig} (hs : IsUnivState t c) (n : Nat) :
    exists k t' u, And (tagIter k t = some u) (And (EmitsList (ctsTrace n c) t' u) (IsUnivState t' (ctsIter n c))) := by {
  induction n generalizing t c with
  | zero => exact Exists.intro 0 (Exists.intro t (Exists.intro t (And.intro rfl (And.intro (EmitsList.nil t) hs))))
  | succ m ih => {
    cases isUnivState_step hs with | intro k1 h1 => cases h1 with | intro t1 h2 => cases h2 with | intro u1 h3 =>
    cases ih h3.2.2 with | intro k2 h4 => cases h4 with | intro t2 h5 => cases h5 with | intro u2 h6 =>
    have he1 := h3.2.1;
    have he2 := h6.2.1;
    cases hcD : c.data with
    | nil => {
      have hstep : ctsStep c = c := by simp [ctsStep, hcD];
      have htr1 : ctsTrace (m + 1) c = List.nil := by simp [ctsTrace, hcD];
      have htr2 : ctsTrace m (ctsStep c) = List.nil := by rw [hstep]; cases m <;> simp [ctsTrace, hcD];
      simp only [hcD] at he1;
      rw [htr2] at he2;
      cases he1 with
      | nil _ =>
        cases he2 with
        | nil _ =>
          rw [htr1];
          exact Exists.intro (k1 + k2) (Exists.intro t2 (Exists.intro t2
            (And.intro (tagIter_trans h3.1 h6.1) (And.intro (EmitsList.nil t2) h6.2.2))))
    }
    | cons b0 ds => {
      cases hcR : c.rules with
      | nil => {
        have hstep : ctsStep c = c := by simp [ctsStep, hcD, hcR];
        have htr1 : ctsTrace (m + 1) c = List.nil := by simp [ctsTrace, hcD, hcR];
        have htr2 : ctsTrace m (ctsStep c) = List.nil := by rw [hstep]; cases m <;> simp [ctsTrace, hcD, hcR];
        simp only [hcD, hcR] at he1;
        rw [htr2] at he2;
        cases he1 with
        | nil _ =>
          cases he2 with
          | nil _ =>
            rw [htr1];
            exact Exists.intro (k1 + k2) (Exists.intro t2 (Exists.intro t2
              (And.intro (tagIter_trans h3.1 h6.1) (And.intro (EmitsList.nil t2) h6.2.2))))
      }
      | cons r rs => {
        simp only [hcD, hcR] at he1;
        cases he1 with
        | cons _ more he1' =>
          cases he1' with
          | nil _ =>
            have htr : ctsTrace (m + 1) c = b0 :: ctsTrace m (ctsStep c) := by simp [ctsTrace, hcD, hcR];
            rw [htr];
            exact Exists.intro (k1 + k2) (Exists.intro t2
              (Exists.intro (applyList (.app (if b0 then .EMIT1 else .EMIT0) u2) more)
                (And.intro (tagIter_trans h3.1 (tagIter_applyList_emit b0 more h6.1))
                  (And.intro (EmitsList.cons b0 more he2) h6.2.2))))
      }
    }
  }
}

theorem isUnivState_halts {t : TagSBCI} {c : CTSConfig} (hs : IsUnivState t c) (hd : c.data = List.nil) :
    exists k nf, And (tagIter k t = some nf) (IsHaltTerm nf) := by {
  cases hs with | intro nh h1 => cases h1 with | intro na h2 => cases h2 with | intro sh h3 => cases h3 with | intro sa h4 =>
  cases h4 with | intro qD h5 => cases h5 with | intro qR h6 => cases h6 with | intro g h7 => cases h7 with | intro extra h8 =>
  have hsh := h8.1; have hqD := h8.2.2.1; have hg := h8.2.2.2.2.1;
  rw [h8.2.2.2.2.2]; rw [hd, List.map_nil] at hqD;
  let sub0 : Nat -> TagSBCI := fun m => match m with | 0 => sa | 1 => qD | 2 => qR | 3 => g | _ => .I;
  have hinit : spineIter (nh + 7) (.app (.app (.app (.app sh sa) qD) qR) g) =
      some (.app (.app (.app qD onNilDU) (substTag sub0 onConsDU)) g) := by {
    have h7s := spineIter_subst sub0 spine_univ_init_7;
    simp only [substTag_app, substTag_var, substTag_of_noVar sub0 noVar_ctsRecBody, substTag_of_noVar sub0 noVar_onNilDU] at h7s;
    exact spineIter_trans (spine_goodCtsSelf hsh sa qD qR g) h7s
  };
  cases hqD extra onNilDU (substTag sub0 onConsDU) g with | intro k1 h1' => cases h1' with | intro more1 h2' => cases h2' with | intro g1 h3' =>
  let sN : Nat -> TagSBCI := fun m => match m with | 10 => substTag sub0 onConsDU | 3 => g1 | _ => .I;
  have h2 : spineIter 2 (.app (.app onNilDU (substTag sub0 onConsDU)) g1) =
      some (.app g1 (substTag sub0 onConsDU)) := by {
    have h := spineIter_subst sN spine_univ_nilD_2;
    simp only [substTag_app, substTag_var, substTag_of_noVar sN noVar_onNilDU] at h; exact h
  };
  cases anyCont_applyList_reaches_tagH_noarg (AnyCont.app (substTag sub0 onConsDU) (h3'.2 hg)) (more1 ++ extra) with | intro k2 h4' => cases h4' with | intro nf h5' =>
  refine Exists.intro ((nh + 7) + ((k1 + 2) + k2)) (Exists.intro nf (And.intro ?_ h5'.2));
  have st1 := tagIter_of_spineIter (spineIter_applyList hinit extra);
  have st2 : tagIter (k1 + 2) (applyList (.app (.app (.app qD onNilDU) (substTag sub0 onConsDU)) g) extra) =
      some (applyList (.app g1 (substTag sub0 onConsDU)) (more1 ++ extra)) :=
    tagIter_trans h3'.1 (tagIter_of_spineIter (spineIter_applyList h2 (more1 ++ extra)));
  exact tagIter_trans st1 (tagIter_trans st2 h5'.1)
}

theorem cts_universal_simulation (n : Nat) (c : CTSConfig) :
    TagSimulates n (encodeCfgUniversal c) c :=
  isUnivState_iter (isUnivState_encodeCfgUniversal c) n

theorem cts_universal_halting (n : Nat) (c : CTSConfig) (hh : (ctsIter n c).data = List.nil) :
    exists k nf, And (tagIter k (encodeCfgUniversal c) = some nf) (IsHaltTerm nf) := by {
  cases cts_universal_simulation n c with | intro k1 h1 => cases h1 with | intro t1 h2 => cases h2 with | intro u1 h3 =>
  cases isUnivState_halts h3.2.2 hh with | intro k2 h4 => cases h4 with | intro nf h5 =>
  cases emitsList_halt h3.2.1 h5.1 h5.2 with | intro nf' h6 =>
  exact Exists.intro (k1 + k2) (Exists.intro nf' (And.intro (tagIter_trans h3.1 h6.1) h6.2))
}


inductive IsEmittedTagH : TagSBCI -> Prop where
  | tagHApp {f a : TagSBCI} : hasTagHLeft f = true -> IsEmittedTagH (.app f a)
  | emit0 {rest : TagSBCI} (more : List TagSBCI) :
      IsEmittedTagH rest -> IsEmittedTagH (applyList (.app .EMIT0 rest) more)
  | emit1 {rest : TagSBCI} (more : List TagSBCI) :
      IsEmittedTagH rest -> IsEmittedTagH (applyList (.app .EMIT1 rest) more)

theorem isEmittedTagH_applyList_tagH : forall (xs : List TagSBCI) {f a : TagSBCI},
    hasTagHLeft f = true -> IsEmittedTagH (applyList (.app f a) xs)
  | List.nil, _, _, hf => IsEmittedTagH.tagHApp hf
  | y :: ys, f, a, hf => isEmittedTagH_applyList_tagH ys (f := .app f a) (a := y) hf

theorem anyCont_applyList_reaches_emittedTagH {g : TagSBCI} (hg : AnyCont g)
    (xs : List TagSBCI) (hne : xs != List.nil) :
    exists k nf, And (tagIter k (applyList g xs) = some nf) (IsEmittedTagH nf) := by {
  induction hg generalizing xs with
  | tagh =>
    cases xs with
    | nil => simp at hne
    | cons a ys =>
      exact Exists.intro 0 (Exists.intro (applyList (.app .TAGH a) ys)
        (And.intro rfl (isEmittedTagH_applyList_tagH ys rfl)))
  | @ci x g' _ ih =>
    have h2 : spineIter 2 (.app (.app (.app .C .I) x) g') = some (.app g' x) := by
      dsimp [spineIter, spineStep]
    have hpush : spineIter 2 (applyList (.app (.app (.app .C .I) x) g') xs) =
        some (applyList g' (x :: xs)) :=
      spineIter_applyList h2 xs
    cases ih (x :: xs) (by simp) with
    | intro k1 hex1 =>
      cases hex1 with
      | intro nf1 hand1 =>
        exact Exists.intro (2 + k1) (Exists.intro nf1
          (And.intro (tagIter_trans (tagIter_of_spineIter hpush) hand1.1) hand1.2))
  | @app x g' _ ih =>
    have happ : applyList (.app g' x) xs = applyList g' (x :: xs) := rfl
    rw [happ]
    exact ih (x :: xs) (by simp)
  | @leftI g' _ ih =>
    have h1 : spineIter 1 (.app .I g') = some g' := by
      dsimp [spineIter, spineStep]
    have hpush : spineIter 1 (applyList (.app .I g') xs) = some (applyList g' xs) :=
      spineIter_applyList h1 xs
    cases ih xs hne with
    | intro k1 hex1 =>
      cases hex1 with
      | intro nf1 hand1 =>
        exact Exists.intro (1 + k1) (Exists.intro nf1
          (And.intro (tagIter_trans (tagIter_of_spineIter hpush) hand1.1) hand1.2))
}

theorem emitsList_emittedTagH {bs : List Bool} {t' u : TagSBCI} (he : EmitsList bs t' u)
    {k : Nat} {nf : TagSBCI} (hk : tagIter k t' = some nf) (hh : IsEmittedTagH nf) :
    exists nf', And (tagIter k u = some nf') (IsEmittedTagH nf') := by {
  induction he generalizing k nf with
  | nil _ => exact Exists.intro nf (And.intro hk hh)
  | cons b more _ ih =>
    cases ih hk hh with | intro nf' h1 =>
    refine Exists.intro (applyList (.app (if b then .EMIT1 else .EMIT0) nf') more)
      (And.intro (tagIter_applyList_emit b more h1.1) ?_);
    cases b with
    | false => exact IsEmittedTagH.emit0 more h1.2
    | true => exact IsEmittedTagH.emit1 more h1.2
}

theorem isUnivState_halts_emittedTagH {t : TagSBCI} {c : CTSConfig} (hs : IsUnivState t c) (hd : c.data = List.nil) :
    exists k nf, And (tagIter k t = some nf) (IsEmittedTagH nf) := by {
  cases hs with | intro nh h1 => cases h1 with | intro na h2 => cases h2 with | intro sh h3 => cases h3 with | intro sa h4 =>
  cases h4 with | intro qD h5 => cases h5 with | intro qR h6 => cases h6 with | intro g h7 => cases h7 with | intro extra h8 =>
  have hsh := h8.1; have hqD := h8.2.2.1; have hg := h8.2.2.2.2.1;
  rw [h8.2.2.2.2.2]; rw [hd, List.map_nil] at hqD;
  let sub0 : Nat -> TagSBCI := fun m => match m with | 0 => sa | 1 => qD | 2 => qR | 3 => g | _ => .I;
  have hinit : spineIter (nh + 7) (.app (.app (.app (.app sh sa) qD) qR) g) =
      some (.app (.app (.app qD onNilDU) (substTag sub0 onConsDU)) g) := by {
    have h7s := spineIter_subst sub0 spine_univ_init_7;
    simp only [substTag_app, substTag_var, substTag_of_noVar sub0 noVar_ctsRecBody, substTag_of_noVar sub0 noVar_onNilDU] at h7s;
    exact spineIter_trans (spine_goodCtsSelf hsh sa qD qR g) h7s
  };
  cases hqD extra onNilDU (substTag sub0 onConsDU) g with | intro k1 h1' => cases h1' with | intro more1 h2' => cases h2' with | intro g1 h3' =>
  let sN : Nat -> TagSBCI := fun m => match m with | 10 => substTag sub0 onConsDU | 3 => g1 | _ => .I;
  have h2 : spineIter 2 (.app (.app onNilDU (substTag sub0 onConsDU)) g1) =
      some (.app g1 (substTag sub0 onConsDU)) := by {
    have h := spineIter_subst sN spine_univ_nilD_2;
    simp only [substTag_app, substTag_var, substTag_of_noVar sN noVar_onNilDU] at h; exact h
  };
  cases anyCont_applyList_reaches_emittedTagH (h3'.2 hg) (substTag sub0 onConsDU :: (more1 ++ extra)) (by simp) with

  | intro k2 h4' => cases h4' with | intro nf h5' =>
  refine Exists.intro ((nh + 7) + ((k1 + 2) + k2)) (Exists.intro nf (And.intro ?_ h5'.2));
  have st1 := tagIter_of_spineIter (spineIter_applyList hinit extra);
  have st2 : tagIter (k1 + 2) (applyList (.app (.app (.app qD onNilDU) (substTag sub0 onConsDU)) g) extra) =
      some (applyList (.app g1 (substTag sub0 onConsDU)) (more1 ++ extra)) :=
    tagIter_trans h3'.1 (tagIter_of_spineIter (spineIter_applyList h2 (more1 ++ extra)));
  exact tagIter_trans st1 (tagIter_trans st2 h5'.1)
}

theorem cts_universal_halting_emittedTagH (n : Nat) (c : CTSConfig) (hh : (ctsIter n c).data = List.nil) :
    exists k nf, And (tagIter k (encodeCfgUniversal c) = some nf) (IsEmittedTagH nf) := by {
  cases cts_universal_simulation n c with | intro k1 h1 => cases h1 with | intro t1 h2 => cases h2 with | intro u1 h3 =>
  cases isUnivState_halts_emittedTagH h3.2.2 hh with | intro k2 h4 => cases h4 with | intro nf h5 =>
  cases emitsList_emittedTagH h3.2.1 h5.1 h5.2 with | intro nf' h6 =>
  exact Exists.intro (k1 + k2) (Exists.intro nf' (And.intro (tagIter_trans h3.1 h6.1) h6.2))
}

end SCombinator.LambdaI