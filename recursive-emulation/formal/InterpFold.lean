import InterpWire
import DepthQuery

/-! Any regular predicate on the initial tree pulls back to a finite
word automaton on the original input bits. Its state is a function on the
tree automaton states, recording the effect of the prefix seen so far. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)
open TwoScans TwoScans.Automata TwoScans.UniversalPost
open DirectPost (Control instruction view eval_tape)
open DirectOutput (SourceTape)
open DirectTerminal (signalTape)
open Live.Stream (Matches frame source observed)
open Shield.Universal (TM)
open Turing.PartrecToTM2 (K')
open Macro
namespace Post
variable {P : Type} [Inhabited P]

open TwoScans.Term TwoScans.Frames
open DirectS (cell)
open Branch (DFA)

def RegularWord (L : Bits → Prop) : Prop :=
  ∃ (I : Type) (_ : FinStates I) (a : DFA I) (s : I),
    ∀ x, a.accept (x.foldl a.read s)=true ↔ L x

namespace Pull
variable {Q : Type} (f : Fold Q)

def hold (q : Q) := f.fork (f.run B) (f.fork f.leaf q)

def delay : Nat → Q → Q
  | 0,q => q
  | n+1,q => f.fork (f.fork f.leaf f.leaf) (delay n q)

theorem delay_ok (n : Nat) (t : Term) : f.run (pad n t) = delay f n (f.run t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f.fork _ (f.run (pad n t)) = _
    rw [ih]
    rfl

def tableState (w : W) := f.run (machine.table.enc (Desc.initial mark0 w))

def prepend (c : Sym) (q : Q) :=
  f.fork (f.fork f.leaf (f.run (machine.table.front ⟨.base,some mark0,some c,false⟩)))
    (f.fork (f.fork f.leaf (f.run (library machine.table.outer))) (delay f 7 (hold f q)))

theorem prepended (c : Sym) (r : W) (h : r≠[]) :
    tableState f (c::r) = prepend f c (tableState f r) := by
  cases r with
  | nil => contradiction
  | cons => rfl

def action (w : W) (q : Q) := w.foldr (prepend f) q

theorem appended (l r : W) (h : r≠[]) :
    tableState f (l++r) = action f l (tableState f r) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append,prepended _ _ _ (by simp [h]),ih]
    rfl

def read (g : Q → Q) (b : Bool) := g ∘ action f (data b)

theorem read_all (x : Bits) (g : Q → Q) (q : Q) :
    (x.foldl (read f) g) q = g (action f (x.flatMap data) q) := by
  induction x generalizing g with
  | nil => rfl
  | cons b x ih =>
    rw [List.foldl_cons,ih,List.flatMap_cons]
    simp [read,action,List.foldr_append]

def finish (q : Q) := f.fork (delay f 25 (hold f q))
  (hold f (tableState f [.dot,.dollar]))

variable [FinStates P] [DecidableEq P]
variable (M : TM P) (p : Bits)

def start := action f (header M ++ p.flatMap data ++ gapWord)

theorem run (x : Bits) :
    f.run (seed M p x) =
      finish f ((x.foldl (read f) (start f M p)) (tableState f endWord)) := by
  rw [seed,physical_init,read_all]
  let w := header M ++ p.flatMap data ++ gapWord ++ x.flatMap data
  let a := machine.table.enc (Desc.initial mark0 (w++endWord))
  change f.fork (f.run (pad 25 (cell a))) (hold f (tableState f [.dot,.dollar])) = _
  rw [delay_ok]
  change finish f (tableState f (w++endWord)) = _
  rw [appended _ _ _ (by simp [endWord])]
  simp [start,action,w,List.foldr_append]

end Pull

open Pull
variable [FinStates P] [DecidableEq P]
theorem pullback (M : TM P) (p : Bits) {L : Term → Prop} (h : Regular L) :
    RegularWord (fun x => L (seed M p x)) := by
  classical
  obtain ⟨Q,fi,f,acc,h⟩ := h
  let _ := fi
  let _ : Inhabited Q := ⟨f.leaf⟩
  let a : DFA (Q → Q) := ⟨Pull.read f,fun g => acc (Pull.finish f (g (tableState f endWord)))⟩
  refine ⟨_,inferInstance,a,Pull.start f M p,fun x => ?_⟩
  refine Iff.trans ?_ (h (seed M p x))
  rw [Pull.run]

end Post
end DepthS.Interpreter
