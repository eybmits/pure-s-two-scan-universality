import InterpOnline

/-! One binary loader for finite lists of stack instructions. The bounded
semantics here gives certificates for individual terminating computations.
The proof of universality does not require a bound on running time. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)
namespace Script
open Explicit (pack unpack unpack_pack)
open SerialIO (Realizes)

/-- Write the first dot on the opposite stack. The right sentinel stays
on the focus side, directly before the data. -/
def assemble (p : List Ins) := Explicit.pack ((script p).tail ++ [Sym.fence])

def runBits (b : Bool) : Bits := if b then [false,true,true] else [false,true]

def suffix : Bits := [true,true,true,true,false,true,true,false]

def tape (x : Bits) : Bits := suffix ++ (x.flatMap runBits).reverse

theorem data_eq (x : Bits) :
    (x.flatMap runBits).map Sym.bit=x.flatMap Post.data := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.flatMap_cons,List.map_append,ih,List.flatMap_cons]
    cases b <;> rfl

theorem writes (p : List Ins) (x : Bits) :
    Explicit.initial (assemble p) x =
      rt .fetch [.dollar,.dot] ((script p).tail ++ rhs (tape x) 0) := by
  unfold Explicit.initial assemble
  rw [unpack_pack]
  simp [rhs,outer,stored,gap,tape,data_eq,boundary]
  rfl

theorem enters (p : List Ins) (h : p≠[]) (x : Bits) :
    Fetch p 0 (load (tape x)) (Explicit.initial (assemble p) x) := by
  rw [writes]
  cases p with
  | nil => contradiction
  | cons i l => exact ⟨[],i,l,0,0,rfl,rfl,rfl⟩

/-- At most n complete stack operations. Exhaustion and invalid addresses
give no result. A successful answer is the stored left stack, nearest first. -/
def eval (p : List Ins) : Nat → Nat → Stacks → Option Bits
  | 0,_,_ => none
  | n+1,k,x => do
    let i ← p[k]?
    let (b,y) := x.update i.op
    match (i.pick b).dest k with
    | none => some y.l
    | some j => eval p n j y

variable {p : List Ins} {n k : Nat} {x : Stacks} {t : Config} {y : Bits}

theorem in_range (h : eval p n k x=some y) : k < p.length := by
  cases n with
  | zero => contradiction
  | succ n =>
    by_contra g
    rw [eval,List.getElem?_eq_none (by omega)] at h
    contradiction

theorem produces (h : eval p n k x=some y) (f : Fetch p k x t) : Gives t y := by
  induction n generalizing k x t with
  | zero => contradiction
  | succ n ih =>
    have e := in_range h
    let i := p[k]
    have read : p[k]?=some i := List.getElem?_eq_getElem e
    obtain ⟨b,v,op⟩ : ∃ b v, x.update i.op=(b,v) := ⟨_,_,rfl⟩
    rw [eval,read] at h
    simp only [Option.bind_eq_bind,Option.bind_some,op] at h
    cases j : (i.pick b).dest k with
    | none =>
      rw [j] at h
      cases h
      obtain ⟨u,l,r⟩ := execute f read op j (by intro a g; contradiction)
      exact l.quiet.gives (finished r)
    | some a =>
      rw [j] at h
      have valid : Valid p (some a) := by
        intro z g
        cases g
        exact in_range h
      obtain ⟨u,l,r⟩ := execute f read op j valid
      exact l.quiet.gives (ih h r)

theorem correct {w : Bits} (h : eval p n 0 (load (tape w))=some y) :
    Realizes 162 (Explicit.seed (assemble p) w) (Part.some y.reverse) := by
  have p0 : p≠[] := by have := in_range h; intro he; simp [he] at this
  have gives := produces h (enters p p0 w)
  rw [← dimensions.2.2]
  apply SerialIO.realizes
  apply from_table
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := (Part.mem_map_iff _).mp hz
    have e := Part.mem_some_iff.mp ha
    subst a
    simpa using gives
  · intro i _
    exact trivial

end Script
end DepthS.Interpreter
