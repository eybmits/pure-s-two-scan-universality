import DepthBisim
import DepthCache

/-! Executable cross-check for the sample compilers. This file is independent
of the theorem imports and introduces no assumption into the formalization.
The six literal trees are built with the very definitions used in the proofs. -/
open TwoScans TwoScans.Term DirectMemory DepthS DepthS.Branch
open Live.Stream (Token)

namespace Sample

def alphabet (n : Nat) : Alphabet (Fin n) := ⟨List.finRange n,List.mem_finRange⟩
abbrev Row (n k : Nat) := Fin n → Fin k → Instruction (Fin n) (Fin k) × Token

def serial {n k : Nat} [NeZero k] (row : Row n k) : Machine (Fin n) (Fin k) :=
  ⟨alphabet n,alphabet k,fun q a => (row q a).1,0,fun q a => (row q a).2⟩

def binary {n k : Nat} [NeZero k] (row : Bool → Row n k) : Machine₂ (Fin n) (Fin k) :=
  ⟨alphabet n,alphabet k,fun d q a => (row d q a).1,0,fun d q a => (row d q a).2⟩

def wl : Row 1 1 := fun _ _ => (⟨0,0,false⟩,.stop)

def tiny : Row 5 2 := fun q a =>
  match q.val with
  | 0 => (⟨1,a,true⟩,.start)
  | 1 => (⟨2,a,false⟩,.bit true)
  | 2 => (⟨3,a,true⟩,.bit (a.val == 1))
  | 3 => (⟨4,a,false⟩,.bit (a.val == 1))
  | _ => (⟨4,a,false⟩,.stop)

def carry : Row 4 4 := fun q a =>
  match q.val,a.val with
  | 0,0 => (⟨2,2,true⟩,.start)
  | 0,1 => (⟨1,2,true⟩,.go)
  | 0,2 => (⟨0,1,true⟩,.go)
  | 0,_ => (⟨0,3,false⟩,.bad)
  | 1,0 => (⟨2,1,true⟩,.start)
  | 1,3 => (⟨1,3,false⟩,.bad)
  | 1,_ => (⟨1,a,true⟩,.go)
  | 2,0 => (⟨3,0,false⟩,.bit true)
  | 2,_ => (⟨3,a,false⟩,.bad)
  | _,0 => (⟨3,0,false⟩,.bad)
  | _,1 => (⟨3,1,false⟩,.bit false)
  | _,2 => (⟨3,2,false⟩,.bit true)
  | _,_ => (⟨3,3,false⟩,.stop)

def branches (d : Bool) : Row 2 2 := fun q a =>
  match d,q.val,a.val with
  | false,0,0 => (⟨1,1,false⟩,.bit false)
  | false,0,_ => (⟨0,0,true⟩,.bit false)
  | false,_,0 => (⟨0,0,true⟩,.bit false)
  | false,_,_ => (⟨0,0,false⟩,.bit false)
  | true,0,0 => (⟨0,1,true⟩,.bit true)
  | true,0,_ => (⟨1,0,false⟩,.bit true)
  | true,_,0 => (⟨1,1,false⟩,.bit true)
  | true,_,_ => (⟨1,1,true⟩,.bit true)

def merge (d : Bool) : Row 3 1 := fun q _ =>
  match d,q.val with
  | false,0 => (⟨1,0,false⟩,.bit false)
  | true,0 => (⟨2,0,true⟩,.bit true)
  | false,_ => (⟨0,0,true⟩,.start)
  | true,_ => (⟨0,0,false⟩,.stop)

def u32 (data : ByteArray) (i : Nat) :=
  data[i]!.toNat + 256 * (data[i+1]!.toNat + 256 *
    (data[i+2]!.toNat + 256 * data[i+3]!.toNat))

local instance : Inhabited Term := ⟨s⟩

def loadTree (data : ByteArray) : IO Term := do
  if data.size % 8 != 0 then throw (IO.userError "bad file length")
  let mut terms : Array Term := #[s]
  for i in [0:data.size / 8] do
    let l := u32 data (8*i)
    let r := u32 data (8*i+4)
    if l >= terms.size || r >= terms.size then throw (IO.userError "invalid child")
    terms := terms.push (.app terms[l]! terms[r]!)
  return terms.back!

def same : Term → Term → Bool
  | s,s => true
  | app a b,app x y => same a x && same b y
  | _,_ => false

def check (dir : System.FilePath) (name : String) (expected : Term) : IO Unit := do
  let data ← IO.FS.readBinFile (dir / (name ++ ".sdag"))
  let actual ← loadTree data
  unless same expected actual do throw (IO.userError ("tree differs for " ++ name))
  IO.println s!"{name} matches Lean, {data.size / 8} records, {TwoScans.size actual} leaves"

end Sample

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: CheckSeeds.lean DIRECTORY")
  let test := Sample.check dir
  test "wl" ((Sample.serial Sample.wl).table.seed ⟨⟨0,true⟩,[],[]⟩)
  test "tiny" ((Sample.serial Sample.tiny).table.seed ⟨⟨0,true⟩,[1,0,1],[]⟩)
  test "carry" ((Sample.serial Sample.carry).table.seed ⟨⟨0,true⟩,[2,2,1],[3]⟩)
  let m := Sample.binary Sample.branches
  let x : Tape (Fin 2) (Fin 2) := ⟨⟨0,true⟩,[1,0,1],[]⟩
  test "branches" (m.seed x)
  test "vertices" (m.framedSeed x)
  test "merge" ((Sample.binary Sample.merge).framedSeed ⟨⟨0,true⟩,[],[]⟩)

  let last ← Sample.loadTree (← IO.FS.readBinFile ((dir : System.FilePath) / "final.sdag"))
  let seed := (Sample.serial Sample.wl).table.seed ⟨⟨0,true⟩,[],[]⟩
  let result := Reference.many 6 0 278 (Reference.store seed)
  unless Reference.agrees result last do throw (IO.userError "post-reduction tree differs")
  IO.println "The C++ tree after 278 contractions matches Lean."
