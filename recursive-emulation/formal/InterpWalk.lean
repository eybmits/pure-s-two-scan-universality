import InterpTable

/-! Silent segments of the physical word machine. A split L|R is
oriented towards the cell adjacent to the split on the indicated side. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)

def rt (q : State) (l r : W) : Config := ⟨⟨q,true⟩,r,l.reverse⟩
def lt (q : State) (l r : W) : Config := ⟨⟨q,false⟩,l.reverse,r⟩

inductive Quiet : Config → Config → Prop
  | refl (x : Config) : Quiet x x
  | cons {x y : Config} : out x = .go → Quiet (step x) y → Quiet x y

variable {x y z : Config} {l r u v w : W} {q p : State} {a b : Sym}

theorem Quiet.trans (h : Quiet x y) (k : Quiet y z) : Quiet x z := by
  induction h with
  | refl => exact k
  | cons p _ ih => exact .cons p (ih k)

theorem one (h : out x = .go) (e : step x = y) : Quiet x y := by
  subst y
  exact .cons h (.refl _)

def Goes (q : State) (a : Sym) (p : State) (b : Sym) (d : Bool) :=
  label q a = .go ∧ rule q a = ⟨p,b,d⟩

theorem rr (l r : W) (h : Goes q a p b true) :
    Quiet (rt q l (a::r)) (rt p (l++[b]) r) := by
  refine one ?_ ?_
  · exact h.1
  change Heap.tapeAdvance _ (rule q a) = _
  rw [h.2]
  simp [Heap.tapeAdvance,rt]

theorem rl (l r : W) (h : Goes q a p b false) :
    Quiet (rt q l (a::r)) (lt p l (b::r)) := by
  refine one ?_ ?_
  · exact h.1
  change Heap.tapeAdvance _ (rule q a) = _
  rw [h.2]
  rfl

theorem ll (l r : W) (h : Goes q a p b false) :
    Quiet (lt q (l++[a]) r) (lt p l (b::r)) := by
  have eq : lt q (l++[a]) r = ⟨⟨q,false⟩,a::l.reverse,r⟩ := by simp [lt]
  rw [eq]
  refine one ?_ ?_
  · exact h.1
  change Heap.tapeAdvance _ (rule q a) = _
  rw [h.2]
  rfl

theorem lr (l r : W) (h : Goes q a p b true) :
    Quiet (lt q (l++[a]) r) (rt p (l++[b]) r) := by
  have eq : lt q (l++[a]) r = ⟨⟨q,false⟩,a::l.reverse,r⟩ := by simp [lt]
  rw [eq]
  refine one ?_ ?_
  · exact h.1
  change Heap.tapeAdvance _ (rule q a) = _
  rw [h.2]
  simp [Heap.tapeAdvance,rt]

theorem right (q : State) (l r w : W) (h : ∀ a ∈ w, Goes q a q a true) :
    Quiet (rt q l (w++r)) (rt q (l++w) r) := by
  induction w generalizing l with
  | nil => simp [Quiet.refl]
  | cons a w ih =>
    refine (rr l _ (h a (by simp))).trans ?_
    simpa using ih (l++[a]) (fun x hx => h _ (.tail _ hx))

theorem left (q : State) (l r w : W) (h : ∀ a ∈ w, Goes q a q a false) :
    Quiet (lt q (l++w) r) (lt q l (w++r)) := by
  induction w generalizing l with
  | nil => simp [Quiet.refl]
  | cons a w ih =>
    have e := (ih (l++[a]) (fun x hx => h _ (.tail _ hx))).trans
      (ll l _ (h a (by simp)))
    simpa using e

end DepthS.Interpreter
