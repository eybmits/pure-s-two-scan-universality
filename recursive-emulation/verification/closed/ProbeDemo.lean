import SpineUniversal

/- Replay the nine instructions in verification/lo_demo.py directly.
   As in that small example, start at seedOf, bypassing the universal loader. -/
namespace ProbeDemo
open DepthS.Interpreter Live.HeadOrder SpineUniversal

def complement : List Ins :=
  [⟨.pop true, .atIndex 1, .atIndex 2⟩,
   ⟨.pop true, .atIndex 3, .atIndex 4⟩,
   ⟨.pop true, .atIndex 5, .atIndex 6⟩,
   ⟨.push false true, .atIndex 7, .atIndex 7⟩,
   ⟨.push false false, .atIndex 7, .atIndex 7⟩,
   ⟨.push false true, .atIndex 8, .atIndex 8⟩,
   ⟨.push false false, .atIndex 8, .atIndex 8⟩,
   ⟨.push false true, .stop, .stop⟩,
   ⟨.push false false, .stop, .stop⟩]

def checkpoints (xs : Bits) : List (Option Bits) :=
  let before := run (seedOf xs) 3043
  let hit := run before 1
  let later := run hit 161
  [reader complement before, reader complement hit, reader complement later]

#eval checkpoints [false, true]
end ProbeDemo
