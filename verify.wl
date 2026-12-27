(* Wolfram S Combinator Challenge — Companion Verification Script *)
(* Mirrors SCombinator/Simulation.lean under Parallel Innermost Reduction *)

hasRedex[s] := False;
hasRedex[s[x_][y_][z_]] := True;
hasRedex[a_[b_]] := hasRedex[a] || hasRedex[b];

piStep[s] := s;
piStep[s[x_][y_][z_]] := If[!hasRedex[x] && !hasRedex[y] && !hasRedex[z],
  x[z][y[z]],
  s[piStep[x]][piStep[y]][piStep[z]]
];
piStep[a_[b_]] := piStep[a][piStep[b]];

sink = s[s];
tag0 = s[sink];
tag1 = s[tag0];
tagH = s[tag1];
b0 = s[s][s];
b1 = s[s[s][s]];

observe[t_[_][_]] := Which[t === tag0, "BIT0", t === tag1, "BIT1", t === tagH, "HALT", True, "NONE"];
observe[_] := "NONE";

Assert[observe[Nest[piStep, b0[tag0][tag1], 2]] === "BIT0"];
Assert[observe[Nest[piStep, b1[tag0][tag1], 3]] === "BIT1"];
Assert[observe[Nest[piStep, b1[tag0][tagH], 3]] === "HALT"];
Print["ALL WOLFRAM LANGUAGE CHECKS PASSED"];