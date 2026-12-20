import ClosedUniversal
import InterpComplement

/-! From the project root, run `lake env lean verification/closed/ExportLO.lean`.
The two generated CSVs are written to the current working directory.
The jump columns contain absolute, zero-based addresses. An empty field halts.
In samples.csv the bits column is the argument to SpineUniversal.seedOf. -/
namespace DepthS.Interpreter.ClosedLO.Export

private def word (xs : Bits) : String :=
  String.ofList (xs.map fun b => if b then '1' else '0')

private def opName : Op → String
  | .pop d => if d then "popR" else "popL"
  | .push d b => (if d then "pushR" else "pushL") ++ (if b then "1" else "0")

private def jump (pc : Nat) (t : Target) : String :=
  ((t.dest pc).map toString).getD ""

private def writeProgram : IO Unit := do
  IO.FS.withFile "program.csv" .write fun h => do
    h.putStrLn "pc,op,zero,one"
    for i in ClosedLO.program, pc in [:ClosedLO.program.length] do
      h.putStrLn s!"{pc},{opName i.op},{jump pc i.zero},{jump pc i.one}"

private def writeSamples : IO Unit := do
  let p := Complement.binary
  let inputs : List Bits := [[], [false], [true], [false,true], [true,false]]
  IO.FS.withFile "samples.csv" .write fun h => do
    h.putStrLn "program,input,bits,expected"
    for x in inputs do
      h.putStrLn s!"{word p},{word x},{word (bits p x)},{word (Complement.value x)}"

#eval writeProgram
#eval writeSamples

end DepthS.Interpreter.ClosedLO.Export
