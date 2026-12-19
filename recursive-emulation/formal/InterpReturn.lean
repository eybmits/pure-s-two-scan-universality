import InterpStack

/-! A selected stack operation, from the mark at its record to the two
transfer fields. The unselected stack and the entire program are preserved. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)

structure Stacks where
  l : Bits
  r : Bits
  deriving DecidableEq, Repr

def Stacks.update (x : Stacks) (o : Op) : Bool × Stacks :=
  if side o then ((act o x.r).1,⟨x.l,(act o x.r).2⟩)
  else ((act o x.l).1,⟨(act o x.l).2,x.r⟩)

def before (o : Op) (u v : W) (x : Stacks) (n m : Nat) :=
  lt (.mark o) (lhs x.l n ++ u ++ [.dot]) (v ++ rhs x.r m)

def after (b : Bool) (u v : W) (x : Stacks) (n m : Nat) :=
  rt (.select b) (lhs x.l n ++ u ++ [.dot]) (v ++ rhs x.r m)

theorem onRight (o : Op) (e : side o = true) (u v : W) (x : Stacks) (n m : Nat)
    (hv : clean v) : ∃ k, Quiet (before o u v x n m)
      (after (x.update o).1 u v (x.update o).2 n k) := by
  let L := lhs x.l n ++ u
  obtain ⟨k,h⟩ := trip o (L++[.anchor]) v x.r m hv
  rw [e] at h
  have a : Goes (.mark o) .dot (.seek o) .anchor true := ⟨rfl,by simp [rule,e]⟩
  have b : Goes (.back true (act o x.r).1) .anchor (.select (act o x.r).1) .dot true := ⟨rfl,rfl⟩
  refine ⟨k,?_⟩
  simp only [before,after,Stacks.update,e,↓reduceIte]
  exact (lr L _ a).trans (h.trans (lr L _ b))

theorem face_left (q : State) (l r : W) : face false q r.reverse l.reverse = lt q l r := by
  simp [face,lt]

theorem away_left (q : State) (l r : W) : away false q r.reverse l.reverse = rt q l r := by
  simp [away,rt]

theorem onLeft (o : Op) (e : side o = false) (u v : W) (x : Stacks) (n m : Nat)
    (hu : clean u) : ∃ k, Quiet (before o u v x n m)
      (after (x.update o).1 u v (x.update o).2 k m) := by
  let R := v ++ rhs x.r m
  obtain ⟨k,h⟩ := trip o (Sym.anchor::R).reverse u.reverse x.l n hu.reverse
  rw [e] at h
  have eq (s : Bits) (i : Nat) : u.reverse ++ outer false s i = (lhs s i ++ u).reverse := by
    simp [lhs]
  rw [eq,eq,face_left,away_left] at h
  have a : Goes (.mark o) .dot (.seek o) .anchor false := ⟨rfl,by simp [rule,e]⟩
  have b : Goes (.back false (act o x.l).1) .anchor (.select (act o x.l).1) .dot true := ⟨rfl,rfl⟩
  refine ⟨k,?_⟩
  simp only [before,after,Stacks.update,e,Bool.false_eq_true,↓reduceIte]
  exact (ll _ R a).trans (h.trans (rr _ R b))

theorem roundTrip (o : Op) (u v : W) (x : Stacks) (n m : Nat)
    (hu : clean u) (hv : clean v) : ∃ n' m', Quiet (before o u v x n m)
      (after (x.update o).1 u v (x.update o).2 n' m') := by
  cases e : side o with
  | false =>
    obtain ⟨k,h⟩ := onLeft o e u v x n m hu
    exact ⟨k,m,h⟩
  | true =>
    obtain ⟨k,h⟩ := onRight o e u v x n m hv
    exact ⟨n,k,h⟩

end DepthS.Interpreter
