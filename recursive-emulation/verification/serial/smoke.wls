Get["DepthS.wl"];
$IterationLimit = 2000000;
expect[obtained_,desired_] := If[obtained =!= desired,
   Print["Expected ",desired," but obtained ",obtained]; Exit[1],Print["OK ",desired]];
expect[DepthS`DecodeTokens[{1,4,3,3,2,0}],{0,1}];
expect[DepthS`BeaconQ[{0,1,1,1,0,1,0,1,0,0,0,1}],True];
expect[DepthS`BeaconQ[{1,1,1,0,1,0,1,0,0}],False];
tiny = DepthS`BuildSeed[{{{0,0,0,0}}},{0,1,{},{}}];
expect[{First[tiny],Length[Last[tiny]]},{6,5101}];
expect[DepthS`RunSeed[tiny,278],{278,None,{0}}];
If[ValueQ[exportFile],DepthS`WriteDAG[exportFile,tiny]];
Print["Completed serial S smoke test."];
