import InterpSimulate

/-! A finite list of binary stack instructions. Empty pops return false.
Halting exposes the resulting left stack, nearest bit first. -/
namespace DepthS.Interpreter

inductive OpResult (p : List Ins) : Nat → Stacks → Bits → Prop
  | last {k x i b z} : p[k]? = some i → x.update i.op = (b,z) →
      (i.pick b).dest k = none → OpResult p k x z.l
  | more {k x i b z j y} : p[k]? = some i → x.update i.op = (b,z) →
      (i.pick b).dest k = some j → OpResult p j z y → OpResult p k x y

end DepthS.Interpreter
