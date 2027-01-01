import SCombinator.SpineSubst

namespace SCombinator.LambdaI

def iterI : Nat → TagSBCI → TagSBCI
  | 0, u => u
  | n + 1, u => .app .I (iterI n u)

def tplBody : TagSBCI := (.app (.app TagSBCI.B (.app TagSBCI.C (.app (.app TagSBCI.B TagSBCI.S) (.app (.app TagSBCI.C TagSBCI.B) (.app (.app TagSBCI.C (.app (.app TagSBCI.B TagSBCI.B) (.app (.app TagSBCI.B TagSBCI.B) (.app (.app TagSBCI.B TagSBCI.C) (.app (.app TagSBCI.B (.app TagSBCI.B TagSBCI.C)) (.app TagSBCI.B (.app TagSBCI.B TagSBCI.B))))))) (.app (.app TagSBCI.B (.app TagSBCI.C (.app (.app TagSBCI.B TagSBCI.B) TagSBCI.B))) TagSBCI.B)))))) (.app (.app TagSBCI.C (.app (.app TagSBCI.B TagSBCI.C) (.app (.app TagSBCI.B (.app TagSBCI.B TagSBCI.C)) (.app (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.B TagSBCI.C))) (.app (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.B TagSBCI.B)))) (.app (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.B TagSBCI.C)))) (.app (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.B TagSBCI.C))))) (.app (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.B TagSBCI.B)))))) (.app (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.C (.app (.app TagSBCI.B TagSBCI.B) (.app (.app TagSBCI.C (.app (.app TagSBCI.B TagSBCI.C) (.app (.app TagSBCI.B (.app TagSBCI.B TagSBCI.B)) (.app (.app TagSBCI.B (.app TagSBCI.B TagSBCI.C)) (.app (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.B TagSBCI.B))) (.app (.app TagSBCI.B TagSBCI.C) (.app TagSBCI.C TagSBCI.I))))))) (.app TagSBCI.C TagSBCI.I)))))) (.app (.app TagSBCI.B TagSBCI.C) (.app (.app TagSBCI.S TagSBCI.I) TagSBCI.I))))))))))) TagSBCI.B))

def mkAppRec (n : Nat) (t y : TagSBCI) : TagSBCI :=
  .app (.app (.app (.app (.app .B .C) (.app (.app .S .I) .I)) (iterI n tplBody)) y) t

def mkRecApp (self arg t y : TagSBCI) : TagSBCI :=
  .app (.app (.app self arg) t) y

def g78_cons : TagSBCI := (.app (.app (.app TagSBCI.C TagSBCI.I) (.var 4)) (.app (.app TagSBCI.B (.app (.app (.app TagSBCI.C TagSBCI.I) (.app (.app (.app TagSBCI.C (.app (.app TagSBCI.B TagSBCI.B) (.app (.app TagSBCI.B TagSBCI.B) (.app (.app TagSBCI.B TagSBCI.C) (.app (.app TagSBCI.B (.app TagSBCI.B TagSBCI.C)) (.app TagSBCI.B (.app TagSBCI.B TagSBCI.B))))))) (.app (.app TagSBCI.B (.app TagSBCI.C (.app (.app TagSBCI.B TagSBCI.B) TagSBCI.B))) TagSBCI.B)) (.var 2))) (.var 3))) (.var 6)))
def g20_nil : TagSBCI := (.app (.app (.app (.app (.app TagSBCI.B (.app TagSBCI.C (.app (.app TagSBCI.B TagSBCI.B) TagSBCI.B))) TagSBCI.B) (.app (.app (.app (.app TagSBCI.C (.app (.app TagSBCI.B TagSBCI.C) (.app (.app TagSBCI.B (.app TagSBCI.B TagSBCI.C)) (.app (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.B TagSBCI.C))) (.app (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.B TagSBCI.B)))) (.app (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.B TagSBCI.C)))) (.app (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.B TagSBCI.C))))) (.app (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.B TagSBCI.B)))))) (.app (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.C (.app (.app TagSBCI.B TagSBCI.B) (.app (.app TagSBCI.C (.app (.app TagSBCI.B TagSBCI.C) (.app (.app TagSBCI.B (.app TagSBCI.B TagSBCI.B)) (.app (.app TagSBCI.B (.app TagSBCI.B TagSBCI.C)) (.app (.app TagSBCI.B (.app TagSBCI.B (.app TagSBCI.B TagSBCI.B))) (.app (.app TagSBCI.B TagSBCI.C) (.app TagSBCI.C TagSBCI.I))))))) (.app TagSBCI.C TagSBCI.I)))))) (.app (.app TagSBCI.B TagSBCI.C) (.app (.app TagSBCI.S TagSBCI.I) TagSBCI.I))))))))))) TagSBCI.B) (.var 7)) (.var 2))) (.var 3)) (.var 6))

theorem spine_cons_78 :
    spineIter 78 (.app (.app (.app (.app (.app (.app appendTag (.app (.app (compileNamed consLN) (.var 0)) (.var 1))) (.var 2)) (.var 3)) (.var 4)) (.var 5)) (.var 6)) =
      some (.app (.app (.app (.var 5) (.var 0)) (mkAppRec 0 (.var 1) (.var 2))) g78_cons) := by decide

theorem spine_nil_20 :
    spineIter 20 (.app (.app (.app (.app (mkRecApp tplBody (.var 7) (encodeDataTag []) (.var 2)) (.var 3)) (.var 4)) (.var 5)) (.var 6)) =
      some (.app (.app (.app (.var 2) (.var 4)) (.var 5)) g20_nil) := by decide

theorem spine_cons_rec_78 :
    spineIter 78 (.app (.app (.app (.app (mkRecApp tplBody (.var 7) (.app (.app (compileNamed consLN) (.var 0)) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.var 5)) (.var 6)) =
      some (.app (.app (.app (.var 5) (.var 0)) (.app (.app (.app (.app (.app .B .C) (.app (.app .S .I) .I)) (.var 7)) (.var 2)) (.var 1))) g78_cons) := by decide

end SCombinator.LambdaI