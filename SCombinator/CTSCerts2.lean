import SCombinator.CTSCerts

namespace SCombinator.LambdaI
open SCombinator

def sNilRotOf13 : TagSBCI := getSpine 13 (.app (.app (.app (.app (.app onNilRotOf7 (.var 0)) (.var 4)) (.var 5)) (.var 6)) (.var 3))
def gRotOf7 : TagSBCI := match sNilRotOf13 with | .app _ g => g | _ => .I

theorem spine_onNilRotOf_13 :
    spineIter 13 (.app (.app (.app (.app (.app onNilRotOf7 (.var 0)) (.var 4)) (.var 5)) (.var 6)) (.var 3)) = some sNilRotOf13 := by decide

theorem sNilRotOf13_eq :
    sNilRotOf13 = .app (.app (.app (.var 9) (.var 5)) (.var 6)) gRotOf7 := by decide

theorem vars_gRotOf7 : onlyVarsIn varsA gRotOf7 = true := by decide

theorem spine_consLN_17 :
    spineIter 17 (.app (.app (.app (.app (.app (compileNamed consLN) (.var 10)) (.var 11)) (.var 13)) (.var 14)) (.var 12)) =
      some (.app (.app (.app (.var 14) (.var 10)) (.var 11)) (.app (.app (.app .C .I) (.var 13)) (.var 12))) := by decide

theorem spine_pairN_4 :
    spineIter 4 (.app (.app (.app (compileNamed pairN) (.var 0)) (.var 1)) (.var 2)) =
      some (.app (.app (.var 2) (.var 0)) (.var 1)) := by decide

theorem spine_nilLN_1 :
    spineIter 1 (.app (.app (.app (compileNamed nilLN) (.var 0)) (.var 1)) (.var 2)) =
      some (.app (.app (.var 0) (.var 1)) (.var 2)) := by decide

theorem spine_gNilTplA_5 :
    spineIter 5 (.app gNilTplA (.var 11)) =
      some (.app (.var 3) (.app (.app (.app .B (.var 0)) (.var 6)) (.var 11))) := by decide

theorem spine_gRotNilY_5 :
    spineIter 5 (.app gRotNilY (.var 11)) =
      some (.app (.var 4) (.app (.app (.app .B (.var 0)) (.var 3)) (.var 11))) := by decide

theorem gRotOf7_eq : gRotOf7 = gRotNilY := by decide

def W : TagSBCI := match uCtsVal with | .app (.app .I w) _ => w | _ => .I
def wS0 : TagSBCI := getSpine 6 (.app (.app (.app (.app W (.var 9)) (.var 0)) (.var 1)) (.var 2))
def onConsDW : TagSBCI := match wS0 with | .app (.app (.app _ _) b) _ => b | _ => .I
def sConsDW : TagSBCI := getSpine 16 (.app (.app (.app onConsDW (.app (.app (compileNamed pairN) (.var 4)) (.var 5))) (.var 6)) (.var 2))
def restValW : TagSBCI := match sConsDW with | .app _ r => r | _ => .I
def sRestValW : TagSBCI := getSpine 17 restValW
def onNilRW : TagSBCI := match sRestValW with | .app (.app (.app _ a) _) _ => a | _ => .I
def onConsRW : TagSBCI := match sRestValW with | .app (.app (.app _ _) b) _ => b | _ => .I
def tNilW : TagSBCI := getSpine 12 (.app (.app onNilRW onConsRW) (.var 2))
def tR0W : TagSBCI := getSpine 52 (.app (.app (.app (sv2 5 (compileNamed sel0N) onConsRW) (.var 7)) (.var 8)) (.var 2))
def tR1W : TagSBCI := getSpine 59 (.app (.app (.app (sv2 5 (compileNamed sel1N) onConsRW) (.var 7)) (.var 8)) (.var 2))

def gNilW : TagSBCI := match tNilW with | .app _ (.app (.app (.app .C .I) g) _) => g | _ => .I
def rotR0W : TagSBCI := match tR0W with | .app (.app _ (.app (.app r _) _)) _ => r | _ => .I
def gR0W : TagSBCI := match tR0W with | .app _ (.app (.app (.app .C .I) g) _) => g | _ => .I
def appR1W : TagSBCI := match tR1W with | .app (.app (.app _ (.app (.app a _) _)) _) _ => a | _ => .I
def rotR1W : TagSBCI := match tR1W with | .app (.app _ (.app (.app r _) _)) _ => r | _ => .I
def gR1W : TagSBCI := match tR1W with | .app _ (.app (.app (.app .C .I) g) _) => g | _ => .I

theorem uCtsVal_eq_W : uCtsVal = .app (.app .I W) (.app .I W) := by decide
theorem noVar_W : noVar W = true := by decide
theorem spine_uCts_1 : spineIter 1 uCtsVal = some (.app W (.app .I W)) := by decide
theorem spine_SII_1 : spineIter 1 (.app (.app (.app .S .I) .I) (.var 9)) = some (.app (.app .I (.var 9)) (.app .I (.var 9))) := by decide

theorem spine_W_6 : spineIter 6 (.app (.app (.app (.app W (.var 9)) (.var 0)) (.var 1)) (.var 2)) = some wS0 := by decide
theorem wS0_eq : wS0 = .app (.app (.app (.var 0) onNilDVal) onConsDW) (.var 2) := by decide
theorem spine_consDW_16 : spineIter 16 (.app (.app (.app onConsDW (.app (.app (compileNamed pairN) (.var 4)) (.var 5))) (.var 6)) (.var 2)) = some sConsDW := by decide
theorem sConsDW_eq : sConsDW = .app (.var 4) restValW := by decide
theorem spine_restW_17 : spineIter 17 restValW = some sRestValW := by decide
theorem sRestValW_eq : sRestValW = .app (.app (.app (.var 1) onNilRW) onConsRW) (.var 2) := by decide

theorem spine_nilW_12 : spineIter 12 (.app (.app onNilRW onConsRW) (.var 2)) = some tNilW := by decide
theorem tNilW_eq : tNilW = .app (.app (.app (.app (.app (.app .S .I) .I) (.var 9)) (.var 6)) .I) (.app (.app (.app .C .I) gNilW) (.var 2)) := by decide
theorem spine_r0W_52 : spineIter 52 (.app (.app (.app (sv2 5 (compileNamed sel0N) onConsRW) (.var 7)) (.var 8)) (.var 2)) = some tR0W := by decide
theorem tR0W_eq : tR0W = .app (.app (.app (.app (.app (.app .S .I) .I) (.var 9)) (.var 6)) (.app (.app rotR0W (.var 7)) (.var 8))) (.app (.app (.app .C .I) gR0W) (.var 2)) := by decide
theorem spine_r1W_59 : spineIter 59 (.app (.app (.app (sv2 5 (compileNamed sel1N) onConsRW) (.var 7)) (.var 8)) (.var 2)) = some tR1W := by decide
theorem tR1W_eq : tR1W = .app (.app (.app (.app (.app (.app .S .I) .I) (.var 9)) (.app (.app appR1W (.var 6)) (.var 7))) (.app (.app rotR1W (.var 7)) (.var 8))) (.app (.app (.app .C .I) gR1W) (.var 2)) := by decide

theorem vars_onConsRW : onlyVarsIn varsA onConsRW = true := by decide
theorem rotR0W_eq : rotR0W = rotFn := by decide
theorem rotR1W_eq : rotR1W = rotFn := by decide
theorem appR1W_eq : appR1W = appendTag := by decide

end SCombinator.LambdaI
