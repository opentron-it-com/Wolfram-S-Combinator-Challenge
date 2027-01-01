import SCombinator.CTSHelpers

namespace SCombinator.LambdaI
open SCombinator

theorem spine_mkTplRec_10 :
    spineIter 10 (.app (.app (.app (.app (mkTplRec tplBodyA (.var 8) (.var 2)) (.var 3)) (.var 4)) (.var 5)) (.var 6)) =
      some (.app (.app (.app (.app (.app (.app (.var 8) onNilTplA) (substTag (fun n => if n = 7 then .app .I tplBodyA else .var n) onConsTplOf7)) (.var 3)) (.var 4)) (.var 5)) (.var 6)) := by
  decide

theorem spine_mkTplRecI_11 :
    spineIter 11 (.app (.app (.app (.app (mkTplRec (.app .I tplBodyA) (.var 8) (.var 2)) (.var 3)) (.var 4)) (.var 5)) (.var 6)) =
      some (.app (.app (.app (.app (.app (.app (.var 8) onNilTplA) (substTag (fun n => if n = 7 then .app .I (.app .I tplBodyA) else .var n) onConsTplOf7)) (.var 3)) (.var 4)) (.var 5)) (.var 6)) := by
  decide

theorem spine_mkRotRec_10 :
    spineIter 10 (.app (.app (.app (.app (mkRotRec rotBodyA (.var 9) (.var 8)) (.var 4)) (.var 5)) (.var 6)) (.var 3)) =
      some (.app (.app (.app (.app (.app (.app (.var 8) onNilRotOf7) (substTag (fun n => if n = 7 then .app .I rotBodyA else .var n) onConsRotOf7)) (.var 4)) (.var 5)) (.var 6)) (.var 3)) := by
  decide

theorem spine_mkRotRecI_11 :
    spineIter 11 (.app (.app (.app (.app (mkRotRec (.app .I rotBodyA) (.var 9) (.var 8)) (.var 4)) (.var 5)) (.var 6)) (.var 3)) =
      some (.app (.app (.app (.app (.app (.app (.var 8) onNilRotOf7) (substTag (fun n => if n = 7 then .app .I (.app .I rotBodyA) else .var n) onConsRotOf7)) (.var 4)) (.var 5)) (.var 6)) (.var 3)) := by
  decide

end SCombinator.LambdaI