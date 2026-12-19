import InterpJump

/-! The stack instruction language. Each record has exactly one dot.
The two transfer fields are ordered by the returned bit. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)

inductive Target
  | stop
  | next
  | atIndex (i : Nat)
  deriving DecidableEq, Repr

namespace Target

def dest (i : Nat) : Target → Option Nat
  | .stop => none
  | .next => some (i+1)
  | .atIndex k => some k

def write : Target → W
  | .stop => [.endMark]
  | .next => [.next]
  | .atIndex k => address k

theorem boundary (t : Target) (w : W) : endsField (t.write ++ w) := by
  cases t <;> simp [endsField,write,address]

end Target

structure Ins where
  op : Op
  zero : Target
  one : Target
  deriving DecidableEq, Repr

def Ins.pick (i : Ins) (b : Bool) := if b then i.one else i.zero

def Ins.body (i : Ins) : W := .op i.op :: (i.zero.write ++ i.one.write)

def script : List Ins → W
  | [] => []
  | i::is => .dot :: (i.body ++ script is)

theorem script_append (p q) : script (p++q) = script p ++ script q := by
  induction p with
  | nil => rfl
  | cons i p ih => simp [script,ih]

def Text (w : W) := clean w ∧ Neat w

theorem Text.append {u v} (h : Text u) (k : Text v) : Text (u++v) :=
  ⟨h.1.append k.1,h.2.append k.2⟩

theorem consText {a : Sym} {w : W} (h : Text [a]) (k : Text w) : Text (a::w) :=
  h.append k

theorem Target.text (t : Target) : Text t.write := by
  cases t with
  | atIndex k =>
    have h : Text (tally k) := by
      induction k with
      | zero => simp [tally,Text,clean,Neat,clear]
      | succ k ih =>
        rw [show tally (k+1)=.plus::tally k from List.replicate_succ]
        exact consText (by simp [Text,clean,Neat,clear]) ih
    exact consText (by simp [Text,clean,Neat,clear]) h
  | _ => simp [write,Text,clean,Neat,clear]

theorem Ins.text (i : Ins) : Text i.body :=
  consText (by simp [Text,clean,Neat,clear]) (i.zero.text.append i.one.text)

theorem script_text (p) : Text (script p) := by
  induction p with
  | nil => simp [script,Text,clean,Neat,clear]
  | cons i p h => exact consText (by simp [Text,clean,Neat,clear]) (i.text.append h)

theorem right_neat (x : Bits) (m) : Neat (rhs x m) := by
  simp [rhs,outer,stored,boundary,gap,Neat,clear]

theorem right_boundary (p) (x : Bits) (m) : endsField (script p ++ rhs x m) := by
  cases p <;> simp [endsField,script,rhs,outer,stored,boundary]

@[simp] theorem Target.noDots (t : Target) : dots t.write = 0 := by
  cases t with
  | atIndex i => exact dots_address i
  | _ => rfl

@[simp] theorem dots_body (i : Ins) : dots i.body = 0 := by
  simp [Ins.body,dots_cons,dots_append]

@[simp] theorem counts (p : List Ins) : dots (script p) = p.length := by
  induction p with
  | nil => rfl
  | cons i p ih => simp [script,dots_cons,dots_append,ih]

def ready (pre : List Ins) (i : Ins) (post : List Ins) (x : Stacks) (n m : Nat) :=
  rt .fetch ((lhs x.l n ++ script pre) ++ [.dot]) (i.body ++ script post ++ rhs x.r m)

def Fetch (p : List Ins) (k : Nat) (x : Stacks) (t : Config) : Prop :=
  ∃ u a v n m, p=u++a::v ∧ u.length=k ∧ t=ready u a v x n m

def Finish (x : Stacks) (t : Config) : Prop :=
  ∃ n u v, clear .dollar u ∧ clear .dollar v ∧ t=rt .halt (lhs x.l n ++ u) v

def Resume (p : List Ins) (x : Stacks) : Option Nat → Config → Prop
  | none => Finish x
  | some k => Fetch p k x

def Valid (p : List Ins) (t : Option Nat) := ∀ k, t=some k → k<p.length

theorem locateIns {p : List Ins} {k} (h : k < p.length) :
    ∃ u a v, p=u++a::v ∧ u.length=k := by
  induction p generalizing k with
  | nil => simp at h
  | cons a p ih =>
    cases k with
    | zero => exact ⟨[],_,_,rfl,rfl⟩
    | succ k =>
      obtain ⟨u,i,v,rfl,rfl⟩ := ih (k:=k) (by simpa using h)
      exact ⟨a::u,i,v,rfl,rfl⟩

end DepthS.Interpreter
