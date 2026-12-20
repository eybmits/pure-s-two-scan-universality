Get["DepthS.wl"];
$IterationLimit = 20000000;
$HistoryLength = 0;
check[actual_, expected_] := If[actual =!= expected,
   Print["Expected ",expected," but got ",actual]; Exit[1],Print["OK ",actual]];
tab = {{{1,0,1,4},{0,1,1,0}},{{0,0,1,2},{1,1,1,3}}};
trial[k_, count_, steps_, answer_, tokens_] := Module[{seed, result},
  seed = DepthS`BuildSeed[tab,{0,1,Join[{0},ConstantArray[1,k],{0,1}],{}}];
  check[{First[seed],Length[Last[seed]]},{10,count}];
  If[TrueQ[saveSeeds], DepthS`WriteDAG["read" <> ToString[k] <> ".sdag",seed]];
  result = DepthS`RunSeed[seed,7000];
  check[result,{steps,answer,tokens}];
  check[DepthS`DecodeTokens[Most[Last[result]]],None];
  check[DepthS`DecodeTokens[Last[result]],answer]];
check[DepthS`BeaconQ[Join[{0},{1,1,1,0,1,0,1,0,0,0},{1}]],True];
check[DepthS`BeaconQ[{1,1,1,0,1,0,1,0,0}],False];
trial[1,15334,3646,{0},{4,3,2,0}];
trial[2,15347,5042,{0,1},{4,3,3,2,0}];
Print["Both pure S computations passed."];
