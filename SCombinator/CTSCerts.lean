import SCombinator.SpineSubst
import SCombinator.CTSDefs

namespace SCombinator.LambdaI
open SCombinator

def noVar : TagSBCI → Bool
  | .var _ => false
  | .app f a => noVar f && noVar a
  | _ => true

def onlyVarsIn (vs : List Nat) : TagSBCI → Bool
  | .var n => vs.contains n
  | .app f a => onlyVarsIn vs f && onlyVarsIn vs a
  | _ => true

def iterI : Nat → TagSBCI → TagSBCI
  | 0, u => u
  | n + 1, u => .app .I (iterI n u)

def mkTplRec (body t y : TagSBCI) : TagSBCI :=
  .app (.app (.app (.app (.app .B .C) (.app (.app .S .I) .I)) body) y) t

def mkRecApp (self arg t y : TagSBCI) : TagSBCI :=
  .app (.app (.app self arg) t) y

def mkRotRec (body acc t : TagSBCI) : TagSBCI := mkTplRec body t acc

def mkRotApp (self arg acc t : TagSBCI) : TagSBCI := mkRecApp self arg t acc

def getSpine (n : Nat) (t : TagSBCI) : TagSBCI := (spineIter n t).getD .I
def sv2 (v : Nat) (e : TagSBCI) : TagSBCI → TagSBCI
  | .var n => if n == v then e else .var n
  | .app f a => .app (sv2 v e f) (sv2 v e a)
  | x => x

def s0Val : TagSBCI := getSpine 6 (.app (.app (.app ctsRunTag (.var 0)) (.var 1)) (.var 2))
def onNilDVal : TagSBCI := match s0Val with | .app (.app (.app _ a) _) _ => a | _ => .I
def onConsDVal : TagSBCI := match s0Val with | .app (.app (.app _ _) b) _ => b | _ => .I
def sConsDVal : TagSBCI := getSpine 16 (.app (.app (.app onConsDVal (.app (.app (compileNamed pairN) (.var 4)) (.var 5))) (.var 6)) (.var 2))
def restVal : TagSBCI := match sConsDVal with | .app _ a => a | _ => .I
def sRestVal : TagSBCI := getSpine 17 restVal
def onNilRVal : TagSBCI := match sRestVal with | .app (.app (.app _ a) _) _ => a | _ => .I
def onConsRVal : TagSBCI := match sRestVal with | .app (.app (.app _ _) b) _ => b | _ => .I
def tNilRVal : TagSBCI := getSpine 13 (.app (.app onNilRVal (.var 3)) (.var 2))
def tConsR0Val : TagSBCI := getSpine 53 (.app (.app (.app (sv2 5 (compileNamed sel0N) onConsRVal) (.var 7)) (.var 8)) (.var 2))
def tConsR1Val : TagSBCI := getSpine 60 (.app (.app (.app (sv2 5 (compileNamed sel1N) onConsRVal) (.var 7)) (.var 8)) (.var 2))
def uCtsVal : TagSBCI := match tNilRVal with | .app (.app (.app f _) _) _ => f | _ => .I
def uCtsS0 : TagSBCI := getSpine 7 (.app (.app (.app uCtsVal (.var 0)) (.var 1)) (.var 2))
def onNilD2 : TagSBCI := match uCtsS0 with | .app (.app (.app _ a) _) _ => a | _ => .I
def onConsD2 : TagSBCI := match uCtsS0 with | .app (.app (.app _ _) b) _ => b | _ => .I

def rotFn : TagSBCI :=
  match tConsR0Val with
  | .app (.app (.app _ _) (.app (.app rf _) _)) _ => rf
  | _ => .I

def gConsR0X : TagSBCI := match tConsR0Val with | .app _ (.app (.app (.app .C .I) x) _) => x | _ => .I
def gConsR1X : TagSBCI := match tConsR1Val with | .app _ (.app (.app (.app .C .I) x) _) => x | _ => .I

def appendSpine6 : TagSBCI := getSpine 6 (.app (.app (.app (.app (.app (.app appendTag (.var 8)) (.var 2)) (.var 3)) (.var 4)) (.var 5)) (.var 6))
def onNilTplA : TagSBCI := match appendSpine6 with | .app (.app (.app (.app (.app (.app _ a) _) _) _) _) _ => a | _ => .I
def onConsTplA : TagSBCI := match appendSpine6 with | .app (.app (.app (.app (.app _ b) _) _) _) _ => b | _ => .I
def sNilTplA13 : TagSBCI := getSpine 13 (.app (.app (.app (.app (.app onNilTplA (.var 0)) (.var 3)) (.var 4)) (.var 5)) (.var 6))
def sConsTplA55 : TagSBCI := getSpine 55 (.app (.app (.app (.app (.app (.app onConsTplA (.var 0)) (.var 1)) (.var 3)) (.var 4)) (.var 5)) (.var 6))
def gNilTplA : TagSBCI := match sNilTplA13 with | .app _ g => g | _ => .I
def nextTplA : TagSBCI := match sConsTplA55 with | .app (.app _ b) _ => b | _ => .I
def tplBodyA : TagSBCI := match nextTplA with | .app (.app (.app _ b) _) _ => b | _ => .I
def mkRecSpine6 : TagSBCI := getSpine 6 (.app (.app (.app (.app (mkRecApp tplBodyA (.var 7) (.var 8) (.var 2)) (.var 3)) (.var 4)) (.var 5)) (.var 6))
def onConsTplOf7 : TagSBCI := match mkRecSpine6 with | .app (.app (.app (.app (.app _ b) _) _) _) _ => b | _ => .I
def sConsTplOf55 : TagSBCI := getSpine 55 (.app (.app (.app (.app (.app (.app onConsTplOf7 (.var 0)) (.var 1)) (.var 3)) (.var 4)) (.var 5)) (.var 6))

def rotSpine8 : TagSBCI := getSpine 8 (.app (.app (.app (.app (.app (.app rotFn (.var 7)) (.var 8)) (.var 4)) (.var 5)) (.var 6)) (.var 3))
def onNilRotR : TagSBCI := match rotSpine8 with | .app (.app (.app (.app (.app (.app _ a) _) _) _) _) _ => a | _ => .I
def onConsRotR : TagSBCI := match rotSpine8 with | .app (.app (.app (.app (.app _ b) _) _) _) _ => b | _ => .I
def sNilRotR31 : TagSBCI := getSpine 31 (.app (.app (.app (.app (.app onNilRotR (.var 0)) (.var 4)) (.var 5)) (.var 6)) (.var 3))
def sConsRotR55 : TagSBCI := getSpine 55 (.app (.app (.app (.app (.app (.app onConsRotR (.var 0)) (.var 1)) (.var 4)) (.var 5)) (.var 6)) (.var 3))
def gRotNilY : TagSBCI := match sNilRotR31 with | .app _ (.app (.app (.app .C .I) _) y) => y | _ => .I
def nextRotR : TagSBCI := match sConsRotR55 with | .app (.app _ b) _ => b | _ => .I
def rotBodyA : TagSBCI := match nextRotR with | .app (.app (.app _ b) _) _ => b | _ => .I
def rotAcc7 : TagSBCI := match nextRotR with | .app (.app _ a) _ => a | _ => .I
def mkRotSpine6 : TagSBCI := getSpine 6 (.app (.app (.app (.app (mkRotApp rotBodyA (.var 7) (.var 9) (.var 8)) (.var 4)) (.var 5)) (.var 6)) (.var 3))
def onNilRotOf7 : TagSBCI := match mkRotSpine6 with | .app (.app (.app (.app (.app (.app _ a) _) _) _) _) _ => a | _ => .I
def onConsRotOf7 : TagSBCI := match mkRotSpine6 with | .app (.app (.app (.app (.app _ b) _) _) _) _ => b | _ => .I
def sConsRotOf55 : TagSBCI := getSpine 55 (.app (.app (.app (.app (.app (.app onConsRotOf7 (.var 0)) (.var 1)) (.var 4)) (.var 5)) (.var 6)) (.var 3))

theorem spine_init_6 : spineIter 6 (.app (.app (.app ctsRunTag (.var 0)) (.var 1)) (.var 2)) = some s0Val := by decide
theorem spine_uCts_7 : spineIter 7 (.app (.app (.app uCtsVal (.var 0)) (.var 1)) (.var 2)) = some uCtsS0 := by decide
theorem spine_nilD_2 : spineIter 2 (.app (.app onNilDVal (.var 11)) (.var 2)) = some (.app (.var 2) (.var 11)) := by decide
theorem spine_consD_16 : spineIter 16 (.app (.app (.app onConsDVal (.app (.app (compileNamed pairN) (.var 4)) (.var 5))) (.var 6)) (.var 2)) = some sConsDVal := by decide
theorem spine_rest_17 : spineIter 17 restVal = some sRestVal := by decide
theorem spine_nilR_13 : spineIter 13 (.app (.app onNilRVal (.var 3)) (.var 2)) = some tNilRVal := by decide
theorem spine_consR0_53 : spineIter 53 (.app (.app (.app (sv2 5 (compileNamed sel0N) onConsRVal) (.var 7)) (.var 8)) (.var 2)) = some tConsR0Val := by decide
theorem spine_consR1_60 : spineIter 60 (.app (.app (.app (sv2 5 (compileNamed sel1N) onConsRVal) (.var 7)) (.var 8)) (.var 2)) = some tConsR1Val := by decide
theorem spine_append_6 : spineIter 6 (.app (.app (.app (.app (.app (.app appendTag (.var 8)) (.var 2)) (.var 3)) (.var 4)) (.var 5)) (.var 6)) = some (.app (.app (.app (.app (.app (.app (.var 8) onNilTplA) onConsTplA) (.var 3)) (.var 4)) (.var 5)) (.var 6)) := by decide
theorem spine_mkRec_6 : spineIter 6 (.app (.app (.app (.app (mkRecApp tplBodyA (.var 7) (.var 8) (.var 2)) (.var 3)) (.var 4)) (.var 5)) (.var 6)) = some (.app (.app (.app (.app (.app (.app (.var 8) onNilTplA) onConsTplOf7) (.var 3)) (.var 4)) (.var 5)) (.var 6)) := by decide
theorem spine_onNilTplA_13 : spineIter 13 (.app (.app (.app (.app (.app onNilTplA (.var 0)) (.var 3)) (.var 4)) (.var 5)) (.var 6)) = some sNilTplA13 := by decide
theorem spine_onConsTplA_55 : spineIter 55 (.app (.app (.app (.app (.app (.app onConsTplA (.var 0)) (.var 1)) (.var 3)) (.var 4)) (.var 5)) (.var 6)) = some sConsTplA55 := by decide
theorem spine_onConsTplOf_55 : spineIter 55 (.app (.app (.app (.app (.app (.app onConsTplOf7 (.var 0)) (.var 1)) (.var 3)) (.var 4)) (.var 5)) (.var 6)) = some sConsTplOf55 := by decide
theorem spine_rot_8 : spineIter 8 (.app (.app (.app (.app (.app (.app rotFn (.var 7)) (.var 8)) (.var 4)) (.var 5)) (.var 6)) (.var 3)) = some (.app (.app (.app (.app (.app (.app (.var 8) onNilRotR) onConsRotR) (.var 4)) (.var 5)) (.var 6)) (.var 3)) := by decide
theorem spine_mkRotRec_6 : spineIter 6 (.app (.app (.app (.app (mkRotApp rotBodyA (.var 7) (.var 9) (.var 8)) (.var 4)) (.var 5)) (.var 6)) (.var 3)) = some (.app (.app (.app (.app (.app (.app (.var 8) onNilRotOf7) onConsRotOf7) (.var 4)) (.var 5)) (.var 6)) (.var 3)) := by decide
theorem spine_onNilRotR_31 : spineIter 31 (.app (.app (.app (.app (.app onNilRotR (.var 0)) (.var 4)) (.var 5)) (.var 6)) (.var 3)) = some sNilRotR31 := by decide
theorem spine_onConsRotR_55 : spineIter 55 (.app (.app (.app (.app (.app (.app onConsRotR (.var 0)) (.var 1)) (.var 4)) (.var 5)) (.var 6)) (.var 3)) = some sConsRotR55 := by decide
theorem spine_onConsRotOf_55 : spineIter 55 (.app (.app (.app (.app (.app (.app onConsRotOf7 (.var 0)) (.var 1)) (.var 4)) (.var 5)) (.var 6)) (.var 3)) = some sConsRotOf55 := by decide

theorem s0Val_eq : s0Val = .app (.app (.app (.var 0) onNilDVal) onConsDVal) (.var 2) := by decide
theorem uCtsS0_eq : uCtsS0 = .app (.app (.app (.var 0) onNilD2) onConsD2) (.var 2) := by decide
theorem onNilD2_eq : onNilD2 = onNilDVal := by decide
theorem sConsDVal_eq : sConsDVal = .app (.var 4) restVal := by decide
theorem sRestVal_eq : sRestVal = .app (.app (.app (.var 1) onNilRVal) onConsRVal) (.var 2) := by decide
theorem tNilRVal_eq : tNilRVal = .app (.app (.app uCtsVal (.var 6)) .I) (.app (.app (.app .C .I) (.var 3)) (.var 2)) := by decide
theorem tConsR0Val_eq : tConsR0Val = .app (.app (.app uCtsVal (.var 6)) (.app (.app rotFn (.var 7)) (.var 8))) (.app (.app (.app .C .I) gConsR0X) (.var 2)) := by decide
theorem tConsR1Val_eq : tConsR1Val = .app (.app (.app uCtsVal (.app (.app appendTag (.var 6)) (.var 7))) (.app (.app rotFn (.var 7)) (.var 8))) (.app (.app (.app .C .I) gConsR1X) (.var 2)) := by decide
theorem sNilTplA13_eq : sNilTplA13 = .app (.app (.app (.var 2) (.var 4)) (.var 5)) gNilTplA := by decide
theorem sConsTplA55_eq : sConsTplA55 = .app (.app (.app (.var 5) (.var 0)) (mkTplRec tplBodyA (.var 1) (.var 2))) (.app (.app (.app .C .I) (.var 4)) (.app (.app .B (.var 3)) (.var 6))) := by decide
theorem sConsTplOf55_eq : sConsTplOf55 = .app (.app (.app (.var 5) (.var 0)) (mkTplRec (.var 7) (.var 1) (.var 2))) (.app (.app (.app .C .I) (.var 4)) (.app (.app .B (.var 3)) (.var 6))) := by decide
theorem sNilRotR31_eq : sNilRotR31 = .app (.app (.app (.var 6) (.var 7)) .I) (.app (.app (.app .C .I) (.var 5)) gRotNilY) := by decide
theorem sConsRotR55_eq : sConsRotR55 = .app (.app (.app (.var 6) (.var 0)) (mkRotRec rotBodyA rotAcc7 (.var 1))) (.app (.app (.app .C .I) (.var 5)) (.app (.app .B (.var 4)) (.var 3))) := by decide
theorem sConsRotOf55_eq : sConsRotOf55 = .app (.app (.app (.var 6) (.var 0)) (mkRotRec (.var 7) (.var 9) (.var 1))) (.app (.app (.app .C .I) (.var 5)) (.app (.app .B (.var 4)) (.var 3))) := by decide
theorem onNilD_nf : tagStep onNilDVal = none := by decide
theorem noVar_ctsRunTag : noVar ctsRunTag = true := by decide
theorem noVar_appendTag : noVar appendTag = true := by decide
theorem noVar_consLN : noVar (compileNamed consLN) = true := by decide
theorem noVar_pairN : noVar (compileNamed pairN) = true := by decide
theorem noVar_nilData : noVar (encodeDataTag List.nil) = true := by decide
theorem noVar_tplBodyA : noVar tplBodyA = true := by decide
def varsA : List Nat := 0 :: 1 :: 2 :: 3 :: 4 :: 5 :: 6 :: 7 :: 8 :: 9 :: List.nil
theorem vars_rotBodyA : onlyVarsIn varsA rotBodyA = true := by decide
theorem vars_rotAcc7 : onlyVarsIn varsA rotAcc7 = true := by decide
theorem noVar_onNilDVal : noVar onNilDVal = true := by decide
theorem noVar_uCtsVal : noVar uCtsVal = true := by decide
theorem noVar_rotFn : noVar rotFn = true := by decide
theorem vars_onConsDVal : onlyVarsIn varsA onConsDVal = true := by decide
theorem vars_onConsD2 : onlyVarsIn varsA onConsD2 = true := by decide
theorem vars_restVal : onlyVarsIn varsA restVal = true := by decide
theorem vars_onNilRVal : onlyVarsIn varsA onNilRVal = true := by decide
theorem vars_onConsRVal : onlyVarsIn varsA onConsRVal = true := by decide
theorem vars_sv2_sel0 : onlyVarsIn varsA (sv2 5 (compileNamed sel0N) onConsRVal) = true := by decide
theorem vars_sv2_sel1 : onlyVarsIn varsA (sv2 5 (compileNamed sel1N) onConsRVal) = true := by decide
theorem vars_gConsR0X : onlyVarsIn varsA gConsR0X = true := by decide
theorem vars_gConsR1X : onlyVarsIn varsA gConsR1X = true := by decide
theorem vars_onNilTplA : onlyVarsIn varsA onNilTplA = true := by decide
theorem vars_onConsTplA : onlyVarsIn varsA onConsTplA = true := by decide
theorem vars_onConsTplOf7 : onlyVarsIn varsA onConsTplOf7 = true := by decide
theorem vars_onNilRotR : onlyVarsIn varsA onNilRotR = true := by decide
theorem vars_onConsRotR : onlyVarsIn varsA onConsRotR = true := by decide
theorem vars_onNilRotOf7 : onlyVarsIn varsA onNilRotOf7 = true := by decide
theorem vars_onConsRotOf7 : onlyVarsIn varsA onConsRotOf7 = true := by decide
theorem vars_gRotNilY : onlyVarsIn varsA gRotNilY = true := by decide
end SCombinator.LambdaI
