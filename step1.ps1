$utf8 = New-Object System.Text.UTF8Encoding($false)
$hf = "C:\Users\ermis\Downloads\wolfram\SCombinator\CTSHelpers.lean"
$ht = [System.IO.File]::ReadAllText($hf, $utf8)
$pos = $ht.IndexOf("def isSafeHead")
if ($pos -lt 0) { $pos = $ht.IndexOf("end SCombinator.LambdaI") }
$kept = $ht.Substring(0, $pos).TrimEnd()
$lean = @(
  "def isSafeHead : TagSBCI -> Bool",
  "  | .I => false",
  "  | .app (.app .B _) _ => false",
  "  | .app (.app .C _) _ => false",
  "  | .app (.app .S _) _ => false",
  "  | _ => true",
  "theorem isSafeHead_onNilDVal : isSafeHead onNilDVal = true := by decide",
  "theorem isSafeHead_onNilDVal_app (y : TagSBCI) : isSafeHead (.app onNilDVal y) = true := by decide",
  "theorem isSafeHead_CI_app (y : TagSBCI) : isSafeHead (.app (.app .C .I) y) = true := rfl",
  "theorem isSafeHead_app2 (f y z : TagSBCI) : isSafeHead (.app (.app f y) z) = true := rfl",
  "theorem isSafeHead_not_redex {f : TagSBCI} (hf : isSafeHead f = true) :",
  "    f != .I /\ (forall u v, f != .app (.app .B u) v) /\ (forall u v, f != .app (.app .C u) v) /\ (forall u v, f != .app (.app .S u) v) := by",
  "  refine ⟨?_, ?_, ?_, ?_⟩",
  "  . intro h; subst h; cases hf",
  "  . intro u v h; subst h; cases hf",
  "  . intro u v h; subst h; cases hf",
  "  . intro u v h; subst h; cases hf",
  "end SCombinator.LambdaI"
)
[System.IO.File]::WriteAllText($hf, $kept + "`n`n" + ($lean -join "`n") + "`n", $utf8)
Set-Location "C:\Users\ermis\Downloads\wolfram"
lake build SCombinator.CTSHelpers
