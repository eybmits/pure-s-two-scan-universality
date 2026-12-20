(* Pure S, index zero is the leaf. The last application is the root. *)
BeginPackage["DepthS`"];
BuildSeed::usage = "BuildSeed[table,{q,dir,focus,opposite}] returns {slots,applicationPairs}. The blank symbol is 0.";
WriteDAG::usage = "WriteDAG[path,seed] writes just the little-endian pairs for the standalone reducer.";
RunSeed::usage = "RunSeed[seed,limit] returns {steps,word,tokens} at the first stop or limit.";
ReadTokens::usage = "ReadTokens[pairs] projects every receipt from a whole application DAG.";
DecodeTokens::usage = "DecodeTokens[tokens] returns a bit list or None.";
BeaconQ::usage = "BeaconQ[bits] tests a list of raw prefix bits for the ten-bit marker.";
Begin["`Private`"];

bad[msg_] := Throw[{"Error",msg}];
rightFirst[d_] := MemberQ[{0,2,6,8,10,12,13,14,16,17,19,21,22,23,24,26,27,28,30,53,62,63},d] ||
    32 <= d <= 50;
(* Rows and entries in lists use one-based indexing. The state and symbol
   numbers in data are zero-based. Each entry is {next,write,right,glyph}.
   Glyphs 0 to 5 denote stop, go, bit 0, bit 1, start and bad. *)
BuildSeed[tab_List, {q_Integer,dir_Integer,focus_List,back_List}] := Catch[Module[
  {states, letters, f, o, n, s = 0, total = 0, app, pair, aa, bb, maker, cell, pad,
   feed, loads, glyphs, badges, pulse, ports, last, empty, front, core, entry,
   command, bank, booth, lib, base, edges, startMark, result},
  states = Length[tab];
  If[states < 1 || !ListQ[First[tab]], bad["table"]];
  letters = Length[First[tab]];
  If[letters < 1 || Dimensions[tab] =!= {states,letters,4} ||
     !VectorQ[Flatten[tab],IntegerQ], bad["table dimensions"]];
  If[!(0 <= q < states && 0 <= dir <= 1) ||
     !And @@ (Function[z,IntegerQ[z] && 0 <= z < letters] /@ Join[focus,back]),
     bad["initial configuration"]];
  f = 2 (letters+1); o = 2 (2 states+1); n = Max[f,o];
  startMark = 1+2 q+dir;
  edges = Reap[
    app[l_Integer,r_Integer] := (Sow[{l,r}]; ++total);
    pair[l_,r_] := app[app[s,l],r];
    aa = app[s,s];
    bb = app[s,aa];
    maker = pair[pair[aa,bb],bb];
    cell[x_] := app[bb,app[s,x]];
    pad[k_Integer,x_Integer] := pad[k,x] = Nest[app[aa,#]&,x,k];
    feed[g_,k_] := pair[app[s,k],g];
    loads[k_,x_] := Nest[feed[aa,#]&,x,k];
    glyphs = NestList[app[s,#]&,s,5];
    badges = (pair[app[s,app[s,#]],s]&) /@ glyphs;
    pulse = cell[s];
    ports[a_,e_,m_] := ports[a,e,m] =
      pair[pad[n+71-2 (a+1)-e,pulse],pad[n+62-2 m-If[a == -1,1,0],pulse]];
    empty = pair[pair[s,ports[-1,1,0]],s];
    last = pad[19,cell[empty]];
    front[a_,e_,m_] := front[a,e,m] = pair[last,ports[a,e,m]];
    core[a_,e_,m_,turn_,ex_] := core[a,e,m,turn,ex] = Module[{k,mode},
      mode = If[turn,24,If[ex == 1,2,6]];
      k = feed[s,pad[8+mode,maker]];
      k = feed[app[s,front[a,e,m]],k];
      k = loads[2,k];
      k = feed[pad[4,aa],k];
      k = loads[20,k];
      k = feed[pad[If[turn,1,10],aa],k];
      k = loads[n+30,k];
      k = pad[n+64,k];
      pad[61,loads[64,k]]
    ];
    entry[g_,body_] := entry[g,body] = pair[badges[[g+1]],body];
    command[i_,j_] := Module[{a,ex,m,prev,row,nq,w,r,z,turn,body},
      a = Quotient[i,2]-1; ex = Mod[i,2]; m = Quotient[j,2];
      If[m == 0, Return[entry[5,core[-1,1,0,False,ex]]]];
      prev = Mod[m-1,2];
      row = tab[[1+Quotient[m-1,2],1+Max[a,0]]];
      {nq,w,r,z} = row;
      If[!(0 <= nq < states && 0 <= w < letters && 0 <= r <= 1 && 0 <= z <= 5),
         bad["invalid instruction"]];
      turn = r != prev;
      body = core[w,If[turn,ex,Mod[j,2]],1+2 nq+r,turn,If[turn,0,ex]];
      entry[z,body]
    ];
    bank[k_,fn_] := Fold[pair[#1,pad[1,fn[#2]]]&,s,Reverse[Range[0,k-1]]];
    booth[j_] := pad[44,cell[bank[f,Function[i,command[i,j]]]]];
    lib = pad[27,cell[bank[o,booth]]];
    base[xs_] := Module[{t,e=1},
      t = pair[front[-1,1,startMark],pair[lib,pad[7,cell[empty]]]];
      Do[t = pair[front[a,e,startMark],pair[lib,pad[7,cell[t]]]]; e = 0,
         {a,Reverse[xs]}];
      t
    ];
    result = app[pad[25,cell[base[focus]]],cell[base[back]]]
  ][[2,1]];
  If[result =!= Length[edges],bad["incomplete application list"]];
  {n,edges}
]];

WriteDAG[path_String,{n_Integer,pairs_List}] := Catch[Module[{out,bytes},
  If[Length[pairs] >= 2^32,bad["too many pairs"]];
  out = OpenWrite[path,BinaryFormat -> True];
  If[out === $Failed,bad["cannot open file"]];
  bytes = Flatten[Reverse[IntegerDigits[#,256,4]]& /@ Flatten[pairs]];
  If[BinaryWrite[out,bytes,"Byte"] === $Failed,Close[out];bad["write failed"]];
  Close[out]
]];

BeaconQ[bits_List] := StringContainsQ[StringJoin[ToString /@ bits],"1110101000"];

DecodeTokens[tokens_List] := Module[{i=1,answer={},n=Length[tokens]},
  While[i <= n && tokens[[i]] == 1, ++i];
  If[i+1 > n || tokens[[i]] != 4 || tokens[[i+1]] != 3, Return[None]];
  i += 2;
  While[i <= n && MemberQ[{2,3},tokens[[i]]],
    AppendTo[answer,tokens[[i]]-2]; ++i];
  If[i <= n && tokens[[i]] == 0, Reverse[answer], None]
];

(* The first projection of a node is the left child. The head class
   is 0, 1 or 2 for a normal form and 3 otherwise. *)
pick[l_,r_,id_] := Module[{u,v,w,z,k=0},
  If[id == 0 || r[id] != 0,Return[-1]];
  u = l[id]; If[u == 0 || l[u] != 0,Return[-1]];
  v = r[u]; If[v == 0 || l[v] != 0,Return[-1]];
  w = r[v]; If[w == 0 || l[w] != 0,Return[-1]];
  z = r[w];
  While[z != 0 && k <= 5 && l[z] == 0,z = r[z]; ++k];
  If[z == 0 && k <= 5,k,-1]
];

scan[l_,r_,h_,root_] := Module[{stack={root},t,g,out={}},
  While[Length[stack]>0,
    t = Last[stack]; stack = Most[stack];
    If[h[t] == 3,
      g = pick[l,r,l[t]];
      If[g >= 0,AppendTo[out,g]];
      stack = Join[stack,{r[t],l[t]}]
    ]
  ];
  out
];

process[{n_Integer,pairs_List},limit_Integer] := Catch[Module[
  {l,r,h,app,count=0,steps=0,a,b,c,x,y,go,slot,trail,t,side,other,
   page,ctx="DepthS`Private`Arena" <> ToString[$ModuleNumber] <> "Page",
   halted=False,received={},detected,tokens,frames=0},
  (* Constant-size pages avoid long definition lookups on interpreters.
     Each entry stores one immutable application with its head class. *)
  page[j_] := Symbol[ctx <> ToString[Quotient[j,32]]];
  l[j_] := page[j][j][[1]];
  r[j_] := page[j][j][[2]];
  h[j_] := page[j][j][[3]];
  page[0][0] = {0,0,0};
  app[left_Integer,right_Integer] := Module[{id=++count},
    With[{lh = h[left]},page[id][id]={left,right,If[lh < 2 && h[right] < 3,1+lh,3]}];
    id
  ];
  Do[If[!MatchQ[p,{_Integer,_Integer}] || Min[p] < 0 || Max[p] > count,
        bad["invalid application DAG"]];
     app[p[[1]],p[[2]]],{p,pairs}];
  t = count;
  While[steps < limit && !halted,
    If[h[t] < 3,
      If[frames == 0,Break[]];
      {side,other} = trail[frames]; --frames;
      t = If[side,app[other,t],app[t,other]],
      x = l[t]; y = r[t];
      If[h[x] < 3 && h[y] < 3,
        a = r[l[x]]; b = r[x]; c = y;
        t = app[app[a,c],app[b,c]];
        ++steps;
        detected = pick[l,r,a];
        If[detected >= 0,AppendTo[received,detected]; halted = detected == 0],
        slot = Mod[frames,n+128];
        go = h[x] < 3 || (h[y] == 3 && rightFirst[slot]);
        ++frames; trail[frames] = {go,If[go,x,y]}; t = If[go,y,x]
      ]
    ]
  ];
  While[frames > 0,
    {side,other} = trail[frames]; --frames;
    t = If[side,app[other,t],app[t,other]]];
  tokens = scan[l,r,h,t];
  If[limit > 0 && received =!= tokens,bad["inconsistent final scan"]];
  Do[With[{b=page[j]},Clear[b]],{j,0,count,32}];
  {steps,DecodeTokens[tokens],tokens}
]];

ReadTokens[pairs_List] := Last[process[{0,pairs},0]];
RunSeed[seed_,limit_Integer] := process[seed,limit];
End[];
EndPackage[];
