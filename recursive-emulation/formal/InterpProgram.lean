import InterpExecute

/-! A binary write-and-move guest. A missing transition halts in place.
A transition with no successor halts after the write and move.
Both finite lists record visited cells explicitly, including stored zeros. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)

abbrev Act (n : Nat) := Option (Instruction (Option (Fin n)) Bool)
abbrev Guest (n : Nat) := Fin n → Bool → Act n

def top (xs : Bits) : Bool := xs.head?.getD false

variable {n : Nat}

def change (l : Bits) (b : Bool) (r : Bits) : Act n → Option (Fin n) × Stacks
  | none => (none, ⟨l,b::r⟩)
  | some ⟨q,c,true⟩ => (q,⟨c::l,r⟩)
  | some ⟨q,c,false⟩ => (q,⟨l.tail,top l::c::r⟩)

def move (g : Guest n) (q : Fin n) (x : Stacks) :=
  change x.l (top x.r) x.r.tail (g q (top x.r))

inductive Result (g : Guest n) : Fin n → Stacks → Bits → Prop
  | last {q x z} : move g q x=(none,z) → Result g q x z.l
  | more {q x p z y} : move g q x=(some p,z) → Result g p z y → Result g q x y

def encodeTo (k : Nat) : Option Nat → Target
  | none => .stop
  | some j => if j=k+1 then .next else .atIndex j

@[simp] theorem encodeTo_dest (k) (j) : (encodeTo k j).dest k=j := by
  cases j with
  | none => rfl
  | some i => by_cases h : i=k+1 <;> simp [encodeTo,h,Target.dest]

def fragment (loc : Fin n → Nat) (k : Nat) (b : Bool) : Act n → List Ins
  | none => [⟨.push true b,.stop,.stop⟩]
  | some ⟨q,c,true⟩ => [⟨.push false c,encodeTo k (q.map loc),.stop⟩]
  | some ⟨q,c,false⟩ =>
    [⟨.push true c,.next,.stop⟩,
     ⟨.pop false,.next,.atIndex (k+3)⟩,
     ⟨.push true false,encodeTo (k+2) (q.map loc),.stop⟩,
     ⟨.push true true,encodeTo (k+3) (q.map loc),.stop⟩]

def width : Act n → Nat
  | some ⟨_,_,false⟩ => 4
  | _ => 1

@[simp] theorem fragment_length (loc : Fin n → Nat) (k b a) :
    (fragment loc k b a).length=width a := by
  rcases a with _|⟨q,c,d⟩
  · rfl
  · cases d <;> rfl

theorem positive (a : Act n) : 0 < width a := by
  rcases a with _|⟨q,c,d⟩
  · exact Nat.zero_lt_one
  · cases d <;> simp [width]

def startOne (g : Guest n) (loc : Fin n → Nat) (q : Fin n) :=
  loc q + 1 + width (g q false)

def row (g : Guest n) (loc : Fin n → Nat) (q : Fin n) : List Ins :=
  ⟨.pop true,.next,.atIndex (startOne g loc q)⟩ ::
    (fragment loc (loc q+1) false (g q false) ++
     fragment loc (startOne g loc q) true (g q true))

theorem row_length (g : Guest n) (loc loc' : Fin n → Nat) (q) :
    (row g loc q).length = (row g loc' q).length := by simp [row]

def offset (g : Guest n) (q : Fin n) :=
  (((List.finRange n).take q.val).flatMap (row g fun _ => 0)).length

def program (g : Guest n) : List Ins :=
  (List.finRange n).flatMap (row g (offset g))

theorem offset_zero (g : Guest (n+1)) : offset g 0=0 := by simp [offset]

end DepthS.Interpreter
