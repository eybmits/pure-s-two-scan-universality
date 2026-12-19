import InterpAssemble

/-! A finite alphabet on binary stacks. A symbol of index i is stored
as one, then i more ones, then zero. An empty stack starts with no one. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)
namespace Macro
variable {Q : Type}

def pair (d : Bool) (x y : Bits) : Stacks := if d then ⟨y,x⟩ else ⟨x,y⟩

variable {d b : Bool} {x y : Bits} {z : Stacks} {u v : Tree Q} {q : Option Q}

theorem popZero (h : Runs u (pair d x y) q z) :
    Runs (.node (.pop d) u v) (pair d (false::x) y) q z :=
  .zero (by cases d <;> rfl) h

theorem popOne (h : Runs v (pair d x y) q z) :
    Runs (.node (.pop d) u v) (pair d (true::x) y) q z :=
  .one (by cases d <;> rfl) h

theorem popEmpty (h : Runs u (pair d [] y) q z) :
    Runs (.node (.pop d) u v) (pair d [] y) q z :=
  .zero (by cases d <;> rfl) h

def push (d b : Bool) (u : Tree Q) : Tree Q := .node (.push d b) u .done

theorem pushed (h : Runs u (pair d (b::x) y) q z) :
    Runs (push d b u) (pair d x y) q z :=
  .zero (by cases d <;> rfl) h

def pushes (d : Bool) : Bits → Tree Q → Tree Q
  | [],u => u
  | b::w,u => push d b (pushes d w u)

theorem pushed_all (w : Bits) (h : Runs u (pair d (w.reverse++x) y) q z) :
    Runs (pushes d w u) (pair d x y) q z := by
  induction w generalizing x with
  | nil => exact h
  | cons b w ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at h
    exact pushed (ih h)

variable {Γ : Type}

def find (d : Bool) (f : Γ → Tree Q) : List Γ → Tree Q
  | [] => .done
  | c::cs => .node (.pop d) (f c) (find d f cs)

def unary (i : Nat) := List.replicate i true ++ [false]

variable [DecidableEq Γ]

theorem found {l : List Γ} {f : Γ → Tree Q} {c : Γ} (m : c ∈ l)
    (h : Runs (f c) (pair d x y) q z) :
    Runs (find d f l) (pair d (unary (l.idxOf c) ++ x) y) q z := by
  induction l with
  | nil => cases m
  | cons a l ih =>
    by_cases e : c=a
    · subst a
      rw [List.idxOf_cons_self]
      exact popZero h
    · have r : c ∈ l := (List.mem_cons.mp m).resolve_left e
      rw [List.idxOf_cons_ne l (Ne.symm e)]
      unfold unary
      rw [List.replicate_succ,List.cons_append,List.cons_append]
      exact popOne (ih r)

def letter (a : Alphabet Γ) (c : Γ) := true :: unary (a.items.idxOf c)
def store (a : Alphabet Γ) (xs : List Γ) := xs.flatMap (letter a)

def read [Inhabited Γ] (a : Alphabet Γ) (d : Bool) (f : Γ → Tree Q) : Tree Q :=
  .node (.pop d) (f default) (find d f a.items)

theorem readOk [Inhabited Γ] {a : Alphabet Γ} {l : List Γ} {f : Γ → Tree Q}
    (h : Runs (f (l.head?.getD default)) (pair d (store a l.tail) y) q z) :
    Runs (read a d f) (pair d (store a l) y) q z := by
  cases l with
  | nil => exact popEmpty h
  | cons c l => exact popOne (found (a.cover c) h)

def write (a : Alphabet Γ) (d : Bool) (c : Γ) (u : Tree Q) :=
  pushes d (letter a c).reverse u

theorem writeOk {a : Alphabet Γ} {c : Γ} {l : List Γ}
    (h : Runs u (pair d (store a (c::l)) y) q z) :
    Runs (write a d c u) (pair d (store a l) y) q z := by
  apply pushed_all
  rw [List.reverse_reverse]
  exact h

end Macro
end DepthS.Interpreter
