(* wolframscript -file check_ports.wls   or   mathics -q -f check_ports.wls *)
scriptPath = If[StringQ[$InputFileName] && StringLength[$InputFileName] > 0,
  $InputFileName, First[$ScriptCommandLine]];
here = DirectoryName[ExpandFileName[scriptPath]];
Get[FileNameJoin[{here,"PortRouter.wl"}]];
ensure[q_,info_] := If[!TrueQ[q],Throw[info]];

checkCase[n_,key_,order_] := Module[
  {t,expected,visible,live,first = None,hitSize = 0,hitTree = 0,seen = {},v,
   seedSize,finished = False,final = 0},
  {t,expected} = BuildRouter[n,key];
  seedSize = ExpandedLeaves[t];
  ensure[seedSize == 304, {"seed leaves",seedSize}];
  Do[
    visible = SharedPort[t,n];
    live = Select[Range[0,n-1], IntegerQ[visible[[1+#]]] &];
    If[live =!= {},
      ensure[live === {key}, {"wrong rows",key,tick,visible}];
      If[first === None,
        ensure[visible[[key+1]] === expected[[key+1]], {"wrong first call",key,tick}];
        first = tick; hitSize = ExpandedLeaves[visible[[key+1]]]; hitTree = ExpandedLeaves[t]
      ],
      ensure[first === None, {"port closed again",key,tick}]
    ];
    (* Deliberately look outside the shared interface for the audit. *)
    Do[
      v = ProbeDepth[t,i,d];
      If[v === expected[[i+1]], seen = Union[seen,{{i,d}}]],
      {i,0,n-1},{d,1,2 n+1}];
    If[first =!= None && tick >= first+3 && Length[seen] == n,
      finished = True; final = tick; Break[]];
    t = ParallelRound[t,order],
    {tick,0,31}];
  ensure[finished, {"no complete trace",key,order,first,seen}];
  ensure[seen === Table[{i,n-i+1+key},{i,0,n-1}], {"diagnostic",seen}];
  ensure[first == 11+key, {"wrong timing",first}];
  Print[order,"  key=",key,"  seedLeaves=",seedSize,"  firstRound=",first,
    "  openRows=",live,"  callLeaves=",hitSize,"  firstTreeLeaves=",hitTree,
    "  checkedThrough=",final,"  offInterfaceScan=",seen];
  {first,live,hitSize,hitTree,final,seen}
];

status = Block[{$IterationLimit = Infinity,$RecursionLimit = 512},Catch[
  InitializeRouter[FileNameJoin[{here,"head-algebra.txt"}]];
  (* The two reducers must really differ on a nested redex. *)
  two = ApplyS[ApplyS[0,0],0];
  nested = ApplyS[two,ApplyS[two,0]];
  ensure[ParallelRound[nested,"PI"] =!= ParallelRound[nested,"PO"],"Strategies coincide on witness"];
  Print["Nested-redex witness passed."];
  Do[
    (* Keep terms from each independent seed in a fresh arena. *)
    InitializeRouter[FileNameJoin[{here,"head-algebra.txt"}]];
    pi = checkCase[3,key,"PI"];
    po = checkCase[3,key,"PO"];
    ensure[pi === po,{"Unexpected strategy difference on these fixtures",key}];
    Print["Arena for key ",key," used ",ArenaSize[]," distinct terms."],
    {key,0,2}];
  Print["PASS  6 whole-tree router cases."];
  True
]];
If[status =!= True,Print["FAIL ",InputForm[status]]; Exit[1]];
Exit[0];
