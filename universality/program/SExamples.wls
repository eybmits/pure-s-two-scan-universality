(* Examples for SUniversal.wl. In the directory of this file run

     wolframscript -file SExamples.wls

   If the environment variable EXAMPLE is 0, 1, 2 or 3, then only this example is computed.
   For the free interpreter Mathics see run_mathics.py. *)
Get["SUniversal.wl"];
mathics = StringTake[$Version, 7] === "Mathics";
If[mathics, $IterationLimit = 10^9];     (* Mathics counts all evaluations of variables together *)
wanted[k_] := MemberQ[{$Failed, ToString[k]}, Environment["EXAMPLE"]];

(* The first m states by direct simulation. In a Wolfram kernel the built-in function gives the same
   list, TuringMachine[rules, init, m - 1][[All, 1, 1]]. *)
simulate[rules_, {q0_, {word_, blank_}}, m_] := Module[{q = q0, x = 1, tape, g, d},
   Do[tape[i] = word[[i]], {i, Length[word]}];
   tape[_] := blank;
   Table[
    If[i > 1, {q, g, d} = {q, tape[x]} /. rules; tape[x] = g; x = x + d];
    q, {i, m}]];

(* Compile the machine, read its first m states from the evolving term, and compare. *)
compare[rules_, init_, m_] := (
   a = SCompile[rules, init];
   Print["  leaves of the term: ", SLeaves[a]];
   {states, rounds} = Transpose[SStates[a, m]];
   Print["  states read from the term: ", states];
   Print["  visible after round:       ", rounds];
   Print["  same states in a direct simulation: ", states === simulate[rules, init, m]]);
result[] := With[{n = Last[rounds]},
   Print["  the reader finds: ", SRead[a, n - 1], " after ", n - 1, " rounds, ",
    SRead[a, n], " after ", n, " rounds"]];

If[wanted[0],
  Print["0. A very small machine. The blank is the only symbol, state 1 announces the digit 1, and state 2 the end."];
  SReader[{"1", "#"}, 1];
  compare[{{1, 0} -> {2, 0, 1}, {2, 0} -> {2, 0, 1}}, {1, {{}, 0}}, 2];
  result[]];

If[wanted[1],
  Print["1. Add one to 1 in unary notation. State 1 announces the digit 1, and state 2 the end."];
  SReader[{"1", "#"}, 2];
  compare[{{1, 1} -> {1, 1, 1}, {1, 0} -> {2, 1, 1}, {2, 0} -> {2, 0, 1}, {2, 1} -> {2, 1, 1}},
   {1, {{1}, 0}}, 3];
  result[]];

If[wanted[2],
  Print["2. Wolfram's 2,3 machine, number 596440, started on a blank tape."];
  SReader[{".", "."}, 3];
  compare[{{1, 2} -> {1, 1, -1}, {1, 1} -> {1, 2, -1}, {1, 0} -> {2, 1, 1},
    {2, 2} -> {1, 0, 1}, {2, 1} -> {2, 2, 1}, {2, 0} -> {1, 2, -1}},
   {1, {{}, 0}}, If[mathics, 4, 20]]];

If[wanted[3] && !mathics,
  Print["3. Example 1 of the paper. Add one to 7 in binary notation, lowest digit first. The blank is 2."];
  SReader[{".", "0", "0", "1", "#"}, 3];
  compare[{
    {1, 0} -> {4, 0, 1}, {1, 1} -> {2, 1, 1}, {1, 2} -> {1, 2, 1},       (* start *)
    {2, 0} -> {4, 0, 1}, {2, 1} -> {2, 1, 1}, {2, 2} -> {4, 2, 1},       (* carry, announces 0 *)
    {3, 0} -> {3, 0, 1}, {3, 1} -> {4, 1, 1}, {3, 2} -> {5, 2, 1},       (* announces 0 *)
    {4, 0} -> {3, 0, 1}, {4, 1} -> {4, 1, 1}, {4, 2} -> {5, 2, 1},       (* announces 1 *)
    {5, 0} -> {5, 0, 1}, {5, 1} -> {5, 1, 1}, {5, 2} -> {5, 2, 1}},      (* the end *)
   {1, {{1, 1, 1}, 2}}, 6];
  result[]];
