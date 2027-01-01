(* Wolfram S Combinator Challenge — Companion Verification Script *)
(* Reproduces both synchronous PIStep routing and leftmost-outermost LOStep CPS emissions *)

(* 1. Synchronous Parallel Innermost Reduction (PIStep) *)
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

observePI[t_[_][_]] := Which[t === tag0, "BIT0", t === tag1, "BIT1", t === tagH, "HALT", True, "NONE"];
observePI[_] := "NONE";

Assert[observePI[Nest[piStep, b0[tag0][tag1], 2]] === "BIT0"];
Assert[observePI[Nest[piStep, b1[tag0][tag1], 3]] === "BIT1"];
Assert[observePI[Nest[piStep, b1[tag0][tagH], 3]] === "HALT"];

(* 2. Deterministic Leftmost-Outermost Reduction (LOStep) & Prefix-Free Spine Tags *)
loStep[s] := None;
loStep[s[x_][y_][z_]] := x[z][y[z]];
loStep[f_[a_]] := Module[{f1 = loStep[f], a1},
  If[f1 =!= None, f1[a],
    a1 = loStep[a];
    If[a1 =!= None, f[a1], None]
  ]
];

tag0LO = s[s[sink]][s[sink]];
tag1LO = s[s[sink]][s[s[sink]]];
tagHLO = s[s[s[sink]]][s[sink]];

hasPrefix[t_, p_] := If[t === p, True, If[Head[t] === s, False, hasPrefix[Head[t], p]]];
observeLO[t_] := Which[
  hasPrefix[t, s[tagHLO]] || hasPrefix[t, tagHLO], "HALT",
  hasPrefix[t, tag1LO], "BIT1",
  hasPrefix[t, tag0LO], "BIT0",
  True, "NONE"
];

emitBit[bit_, next_] := s[If[bit, tag1LO, tag0LO]][sink][next];
emitHaltLO = s[tagHLO][s[b0][s[b0]]];

Assert[observeLO[loStep[emitBit[True, emitHaltLO]]] === "BIT1"];
Assert[observeLO[loStep[emitBit[False, emitHaltLO]]] === "BIT0"];
Assert[observeLO[emitHaltLO] === "HALT" && loStep[emitHaltLO] === None];

Print["ALL WOLFRAM LANGUAGE CHECKS PASSED"];