(* ::Package:: *)

(* The S combinator is computation universal. This package contains what the announcement of the
   S combinator challenge asks for in the best case.

   SReader[labels, k] fixes the reader for all Turing machines with states 1, ..., Length[labels]
     and the symbols 0, ..., k-1. The label of a state is ".", "0", "1" or "#".
   SCompile[rules, {q, {word, blank}}] is the compiler. It gives the term for the machine with these
     rules, started in state q on the first symbol of the word. Rules and initial condition are
     written as for the built-in function TuringMachine, with a rule for every state and symbol.
   SRound[t] is the evolution, one round of parallel innermost reduction.
   SRead[t, n] is the detector and decoder, a finite automaton that always halts. It gives the word
     that it reads from the term t after n rounds, or None.

   The names follow the paper. The program s_universal.py does the same in Python. *)

BeginPackage["SUniversal`"];

SReader::usage = "SReader[labels, k] fixes the reader for states with these labels and k symbols.";
SCompile::usage = "SCompile[rules, init] gives the term for a Turing machine, as in TuringMachine.";
SRound::usage = "SRound[t] gives the term t after one round of parallel innermost reduction.";
SRead::usage = "SRead[t, n] gives the word that is read from the term t after n rounds, or None.";
SStates::usage = "SStates[t, m] gives the first m states, each with the round when it is visible.";
SLeaves::usage = "SLeaves[t] gives the number of leaves of the term t.";
SExpression::usage = "SExpression[t] writes a small term t as an expression such as s[s][s].";
s::usage = "s is the combinator S in SExpression.";

Begin["`Private`"];

(* ==== Terms. A term is a number, S is 0, and equal terms have equal numbers. *)
star = Map[FromDigits[#, 36] &, Characters /@ {                       (* the table of Lemma 6 *)
  "123455789aac8cf889j9l9aaaara999r9aa", "6bddddddddddddddddddddddddddddddddd",
  "eg89aah9aaah9haaaaaaaaaaaaaaaaaaaaa", "ikkkkkkkkkkkkkkkkkkkkkkkkkkkkkkkkkk",
  "8aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
  "b8kaaamnnnnmnmonnnpnnnnnnnpnnnnpnnn", "qstmooumoooumuooooooooooooooooooooo",
  "onnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnn", "pnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnn",
  "nnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnn", "dhkaaaunnnntntonnnpnnnnnnnpnnnnpnnn",
  "vttmootmoootmtooooooooooooooooooooo", "dakaaaonnnnonoonnnpnnnnnnnpnnnnpnnn",
  "8kaaaannnnnnnnnnnnnnnnnnnnnnnnnnnnn", "ooooooooooooooooooooooooooooooooooo",
  "mtooooooooooooooooooooooooooooooooo", "mnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnn",
  "konnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnn", "wpppppppppppppppppppppppppppppppppp",
  "nonnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnn", "xnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnnn",
  "pnnnnnyyyyyyyyyyyyyyyyyyyyyyyyyyyyy", "yyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyy",
  "nnnnnnyyyyyyyyyyyyyyyyyyyyyyyyyyyyy", "nyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyy",
  "hnnnnnyyyyyyyyyyyyyyyyyyyyyyyyyyyyy", "ppppppppppppppppppppppppppppppppppp",
  "unnnnnyyyyyyyyyyyyyyyyyyyyyyyyyyyyy", "onnnnnyyyyyyyyyyyyyyyyyyyyyyyyyyyyy",
  "tnnnnnyyyyyyyyyyyyyyyyyyyyyyyyyyyyy", "annnnnyyyyyyyyyyyyyyyyyyyyyyyyyyyyy",
  "onyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyy", "ynyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyy",
  "yyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyyy"}, {2}];
(* node[t] is {left child, right child, protected?, normal?, colour, number of leaves} *)
count = 0;
node[0] = {0, 0, False, True, 0, 1};
left[t_] := node[t][[1]];
right[t_] := node[t][[2]];
normal[t_] := node[t][[4]];
SLeaves[t_] := node[t][[6]];
ap[a_, b_] := ap[a, b] = join[a, b, node[a], node[b]];
ap[a_, b_, rest__] := ap[ap[a, b], rest];
join[a_, b_, {l_, _, _, na_, ca_, la_}, {_, _, _, nb_, cb_, lb_}] := (
   count = count + 1;
   node[count] = {a, b, ca == 34, na && nb && !(a != 0 && l != 0 && left[l] == 0),   (* a = S p q *)
      star[[ca + 1, cb + 1]], la + lb};
   count);
SExpression[t_] := If[t == 0, s, SExpression[left[t]][SExpression[right[t]]]];

SRound[t_] := If[normal[t], t, SRound[t] = With[{l = left[t], r = right[t]},
     If[normal[l] && normal[r],
      ap[ap[right[left[l]], r], ap[right[l], r]],                               (* t = S a b r *)
      ap[SRound[l], SRound[r]]]]];

(* A place {t, k} is a subterm that is t after round k. We follow a path from there, where 1 stands
   for the left child and 2 for the right child. The result is a place, or None if the path is not
   open after round n. *)
path[w_] := Characters[w] /. {"L" -> 1, "R" -> 2};
follow[{t0_, k0_}, p_, n_] := Module[{t = t0, k = k0},
   Catch[
    Do[
     While[!node[t][[3]],                                                  (* not yet protected *)
      If[normal[t] || k >= n, Throw[None]];
      t = SRound[t]; k = k + 1];
     t = node[t][[d]],
     {d, p}];
    {t, k}]];

(* ==== Section 4 *)
pair[a_, b_] := ap[ap[0, a], b];                                                     (* [a, b] *)
ell = Nest[pair[#, 0] &, 0, 4];
c = pair[ell, 0];
cell[u_] := pair[ap[0, c], ap[0, u]];                                                  (* C(u) *)
gate[0] = pair[0, ap[0, c]];
gate[1] = cell[c];

(* ==== Section 5 *)
wire[p_, a_] := Fold[If[#2 == 1, pair[#1, c], pair[c, #1]] &, a, Reverse[p]];
strip[p_, bits_] := Fold[pair[pair[c, gate[#2]], wire[p, #1]] &, c, Reverse[bits]];
rows[p_, a_, m_] := rows[p, a, m] = NestList[wire[Prepend[p, 2], #] &, cell[a], m];
table[p_, commands_] := With[{m = Length[commands]},
   Fold[pair[rows[p, commands[[#2]], m][[m + 2 - #2]], #1] &, ell, Reverse[Range[m]]]];

(* ==== Section 6. A tag is a list {kind, mark, symbol, e}. A mark is a list {state, direction}. *)
beta = path["LLL"];
phi = path["RRRRLLRL"];
feed[a_, b_] := pair[ap[0, b], a];
make = pair[pair[ap[0, 0], ap[0, ap[0, c]]], ap[0, ap[0, c]]];
put[j_] := feed[ap[0, j], feed[0, make]];

(* The reader is fixed here. It knows the states with their labels and the symbols, nothing else. *)
SReader[labels_, k_] := (
   label = labels;
   tags = Tuples[{{"0", "nil", "cons", "straight", "turn"},
      Prepend[Tuples[{Range[Length[labels]], {-1, 1}}], None],
      Prepend[Range[0, k - 1], None], {0, 1}}];
   size = Length[tags];
   Clear[number];
   Do[number[tags[[i]]] = i, {i, size}];
   (* Table 4: for each mode the routes {lamps, path, next mode} *)
   Clear[routes];
   routes["call"] = {{{}, path["RRRRL"], "library"}};
   routes["library"] = {{{lamp[0]}, path["RLL"], "outer"}, {{lamp[1]}, path["RRRRRL"], "library"}};
   routes["outer"] = Table[{{}, port[beta, j], "inner"}, {j, 0, size - 1}];
   routes["inner"] = Table[{{}, port[phi, i], "write"}, {i, 0, size - 1}];
   routes["write"] = {{{}, path["LLRL"], "next"}};
   routes["next"] = {{{lamp[5]}, path["RRRRRRRR"], "call"}, {{lamp[6]}, path["RRRRRL"], "blank"},
     {{lamp[7]}, path["RRRRRRRL"], "tail"}};
   routes["blank"] = {{{lamp[0]}, path["RLR"], "call"}, {{lamp[1]}, path["RRRRRL"], "blank"}};
   routes["tail"] = {{{lamp[2]}, path["RR"], "call"}, {{lamp[3]}, path["RRRRRRRR"], "call"},
     {{lamp[4]}, path["RRRRRRRL"], "tail"}};
   theta = Table[Join[path["RRRRLLL"], repeat[beta, j], path["LRR"]], {j, 0, size - 1}];
   size);
repeat[p_, m_] := Flatten[Table[Prepend[p, 2], {m}]];
lamp[i_] := Join[path["LRRL"], Table[2, {i}], path["LRR"]];
port[p_, i_] := Join[Table[2, {i}], {1}, repeat[p, size + 1], path["LRRL"]];

(* ==== The compiler. Only here the instructions are used. *)
SCompile[rules_, {q0_, {word_, blank_}}] := Module[
   {header, next, command, inner, zero, library, record, nil, front, mark = {q0, 1}},
   header[i_, z_] := header[i, z] = Module[
      {one = Table[Boole[i == j], {j, size}], kind = tags[[i, 1]], old, turn},
      old = kind === "nil" || kind === "cons"; turn = kind === "turn";
      pair[strip[beta, one], pair[strip[phi, one], pair[
         strip[{}, Map[Boole, {old, !old, old, kind === "straight", turn, turn,
            !turn && z == 1, !turn && z == 0}]],
         ap[0, Nest[ap[0, #] &, 0, i - 1]]]]]];
   (* The tag of the record that is written. Here g and e belong to the front record, and the mark
      and first (is there no symbol?) belong to the back record. *)
   next[g_, e_, None, first_] := {"0", None, None, 1};
   next[g_, e_, {q_, d_}, first_] := Module[{q1, g1, d1},
      {q1, g1, d1} = {q, If[g === None, blank, g]} /. rules;
      If[d1 == d, {"straight", {q1, d1}, g1, Boole[first]}, {"turn", {q1, d1}, g1, e}]];
   command[g_, e_, m_, first_] := command[g, e, m, first] =
      put[header[number[next[g, e, m, first]], e]];
   inner[m_, first_] := inner[m, first] =
      table[phi, Table[command[tags[[i, 3]], tags[[i, 4]], m, first], {i, size}]];
   zero = pair[header[number[{"0", None, None, 1}], 0], 0];
   library = pair[
      table[beta, Table[inner[tags[[j, 2]], tags[[j, 3]] === None], {j, size}]], cell[zero]];
   record[tag_, t_] := pair[header[number[tag], 0], pair[library, cell[t]]];
   nil = record[{"nil", mark, None, 1}, zero];
   front = record[{"cons", mark, blank, 1}, nil];
   Do[front = record[{"cons", mark, g, 0}, front], {g, Reverse[word]}];
   ap[cell[front], cell[nil]]];

(* ==== The reader. It is applied to the term that n rounds make from a given one. *)
seen[place_, n_] := Module[{end}, Catch[                  (* the tag that is visible at a call *)
    Do[end = follow[place, theta[[j]], n];
     If[end =!= None, Throw[{tags[[j]], end[[2]]}]], {j, size}];
    None]];
go[start_, n_] := Module[{place = start, mode = "call", end}, Catch[       (* to the next call *)
    While[True,
     end = None;
     Do[If[!MemberQ[Map[follow[place, #, n] &, route[[1]]], None],
        end = follow[place, route[[2]], n]];
      If[end =!= None, mode = route[[3]]; Break[]],
      {route, routes[mode]}];
     If[end === None, Throw[None]];
     place = end;
     If[mode === "call", Throw[place]]]]];
SRead[t_, n_] := Module[{place = {t, 0}, word = "", found, x}, Catch[
    While[True,
     found = seen[place, n];
     If[found === None || found[[1, 2]] === None, Throw[None]];
     x = label[[found[[1, 2, 1]]]];
     If[x === "#", Throw[word]];
     If[x =!= ".", word = word <> x];
     place = go[place, n];
     If[place === None, Throw[None]]]]];
SStates[t_, m_] := Module[{place = {t, 0}, found},
   Table[
    If[i > 1, place = go[place, Infinity]];
    found = seen[place, Infinity];
    {found[[1, 2, 1]], found[[2]]}, {i, m}]];

End[];
EndPackage[];
