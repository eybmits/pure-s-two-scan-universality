(* Whole-tree parallel pure S. Interning shares identical subterms by value.
   A round computes on the immutable old DAG and returns a fresh root.
   The 35-state color table is used for observation only. *)
BeginPackage["PortRouter`"];
InitializeRouter::usage = "InitializeRouter[path] resets the DAG and reads the 35-state observation table.";
ApplyS::usage = "ApplyS[x,y] interns application of two DAG nodes. The leaf S has ID 0.";
ExpandedLeaves::usage = "ExpandedLeaves[t] counts leaves on expanding all occurrences of DAG node t.";
ArenaSize::usage = "ArenaSize[] counts distinct terms interned since initialization, including S.";
ParallelRound::usage = "ParallelRound[t,order] updates all innermost (PI) or all outermost (PO) redexes.";
BuildRouter::usage = "BuildRouter[n,key] builds a pure S seed and a separate vector of expected calls. Keys start at 0.";
SharedPort::usage = "SharedPort[t,n] returns the n common-port observations. A closed port returns None.";
ProbeDepth::usage = "ProbeDepth[t,i,d] is the separate diagnostic scan for zero-based row i and depth d.";
Begin["`Private`"];

InitializeRouter[path_String] := Module[{lines},
  lines = StringSplit[Import[path, "Text"], "\n"];
  table = (FromDigits /@ StringSplit[#] &) /@ lines;
  If[Dimensions[table] =!= {35,35} || Min[table] < 0 || Max[table] > 34,
    Throw["Invalid 35 by 35 head-algebra.txt"]];
  Clear[left, right, color, normal, root, leaves, intern, result];
  count = 0;
  left[0] = -1; right[0] = -1; color[0] = 0;
  normal[0] = True; root[0] = False; leaves[0] = 1;
  lock = Nest[pair[#,0] &, 0, 4];
  cap = pair[lock,0];
  True
];

ApplyS[a_Integer,b_Integer] := If[IntegerQ[intern[a,b]], intern[a,b],
  Module[{i = ++count},
    left[i] = a; right[i] = b;
    (* For t = a b, the redex condition is a = (S x) y. *)
    root[i] = a != 0 && left[left[a]] === 0;
    normal[i] = !root[i] && normal[a] && normal[b];
    color[i] = table[[1+color[a],1+color[b]]];
    leaves[i] = leaves[a] + leaves[b];
    intern[a,b] = i
  ]
];
ExpandedLeaves[t_Integer] := leaves[t];
ArenaSize[] := count + 1;

ParallelRound[t_Integer,order:("PI"|"PO")] := Which[
  normal[t], t,
  IntegerQ[result[t,order]], result[t,order],
  True, result[t,order] = Module[{a = left[t], b = right[t]},
    If[root[t] && (order === "PO" || (normal[a] && normal[b])),
      ApplyS[ApplyS[right[left[a]],b], ApplyS[right[a],b]],
      ApplyS[ParallelRound[a,order], ParallelRound[b,order]]]
  ]
];

pair[x_,y_] := ApplyS[ApplyS[0,x],y];
cell[x_] := pair[ApplyS[0,cap],ApplyS[0,x]];
gate[on_] := pair[If[on,ApplyS[0,cap],0],ApplyS[0,cap]];
delay[n_,x_] := Nest[pair[cap,#] &,x,n];

BuildRouter[n_Integer,key_Integer] := Module[{env = cap, bank = lock, commands, expected},
  If[!(0 <= key < n), Throw["Key outside the router"]];
  commands = Table[pair[cap,delay[i,0]],{i,0,n-1}];
  Do[
    env = pair[pair[cap,gate[i == key]],env];
    bank = pair[delay[n-i,cell[commands[[i+1]]]],bank],
    {i,n-1,0,-1}];
  expected = (ApplyS[#,pair[cap,pair[#,env]]] &) /@ commands;
  {ApplyS[bank,env],expected}
];

(* A path is followed only at a protected fork. One means right. *)
route[t_Integer,path_List] := Module[{v = t},
  Do[
    If[v === 0 || color[left[v]] =!= 34, v = None; Break[]];
    v = If[side == 1, right[v], left[v]],
    {side,path}];
  v
];
ProbeDepth[t_Integer,i_Integer,d_Integer] :=
  route[t,Join[ConstantArray[1,i],{0},ConstantArray[1,d],{0,1,1,0}]];
SharedPort[t_Integer,n_Integer] := Table[ProbeDepth[t,i,n+1],{i,0,n-1}];

End[];
EndPackage[];
