$utf8 = New-Object System.Text.UTF8Encoding($false)
$lines = @(
  'import SCombinator.CTSHelpers',
  'namespace SCombinator.LambdaI',
  'open SCombinator',
  'def whichHead : TagSBCI -> Nat',
  '  | .I => 0 | .app (.app .B _) _ => 1 | .app (.app .C _) _ => 2 | .app (.app .S _) _ => 3 | _ => 9',
  'def testBase (b : Bool) (t : TagSBCI) : TagSBCI := substTag (fun n => match n with | 4 => if b then .EMIT1 else .EMIT0 | 5 => if b then compileNamed sel1N else compileNamed sel0N | 6 => .TAG0 | 7 => .TAG1 | 8 => .EMIT0 | 9 => W | _ => .var n) t',
  'def checkHead (t : TagSBCI) : Nat := match tagNF 500 t with | some nf => whichHead nf | none => 99',
  '#eval [checkHead (testBase false gConsR0X), checkHead (testBase true gConsR1X), checkHead (testBase false gNilW), checkHead (testBase true gNilW), checkHead (testBase false gR0W), checkHead (testBase true gR1W), checkHead (testBase false onNilRW), checkHead (testBase true onNilRW)]',
  'end SCombinator.LambdaI'
)
[System.IO.File]::WriteAllLines('C:\Users\ermis\Downloads\wolfram\SCombinator\CTSSim.lean', $lines, $utf8)
Set-Location 'C:\Users\ermis\Downloads\wolfram'
lake build SCombinator.CTSSim
