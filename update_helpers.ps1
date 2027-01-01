$utf8 = New-Object System.Text.UTF8Encoding($false)
$hf = "C:\Users\ermis\Downloads\wolfram\SCombinator\CTSHelpers.lean"
$ht = [System.IO.File]::ReadAllText($hf, $utf8)
$p = $ht.IndexOf("theorem onNilDVal_app_not_IBS")
$k = $ht.Substring(0, $p).TrimEnd()
$addition = [System.IO.File]::ReadAllText("C:\Users\ermis\Downloads\wolfram\helpers_add.lean", $utf8)
[System.IO.File]::WriteAllText($hf, $k + "`n`n" + $addition + "`n", $utf8)
Set-Location "C:\Users\ermis\Downloads\wolfram"
lake build SCombinator.CTSHelpers