import InterpWalk

/-! Movement seen in the direction of either physical stack. The first
word lies behind the split, listed in outward order. The second word is
ahead of it. The two orientations use exactly the same tape operations. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)

def face (d : Bool) (q : State) (l r : W) : Config := ⟨⟨q,d⟩,r,l.reverse⟩
def away (d : Bool) (q : State) (l r : W) : Config := ⟨⟨q,!d⟩,l.reverse,r⟩

variable {x y z : Config} {l r u v w : W} {q p : State} {a b : Sym}
variable {d : Bool}

theorem ahead (l r : W) (h : Goes q a p b d) :
    Quiet (face d q l (a::r)) (face d p (l++[b]) r) := by
  refine one ?_ ?_
  · exact h.1
  change Heap.tapeAdvance _ (rule q a) = _
  rw [h.2]
  simp [Heap.tapeAdvance,face]

theorem inward (l r : W) (h : Goes q a p b (!d)) :
    Quiet (away d q (l++[a]) r) (away d p l (b::r)) := by
  have eq : away d q (l++[a]) r = ⟨⟨q,!d⟩,a::l.reverse,r⟩ := by simp [away]
  rw [eq]
  refine one ?_ ?_
  · exact h.1
  change Heap.tapeAdvance _ (rule q a) = _
  rw [h.2]
  simp [Heap.tapeAdvance,away]

def gap (n : Nat) : W := List.replicate n .blank

theorem outermost (l : W) (n : Nat) (h : Goes q .blank p b (!d)) :
    Quiet (face d q l (gap n)) (away d p l (b::gap (n-1))) := by
  have e : (gap n).head?.getD .blank = .blank ∧ (gap n).tail = gap (n-1) := by
    cases n <;> simp [gap,List.replicate_succ]
  refine one ?_ ?_
  · simpa only [out,face,e.1] using h.1
  simp [step,Live.tick,Heap.tapeAdvance,face,away,e.1,h.2,e.2]

theorem forward (d : Bool) (q : State) (l r w : W) (h : ∀ a ∈ w, Goes q a q a d) :
    Quiet (face d q l (w++r)) (face d q (l++w) r) := by
  induction w generalizing l with
  | nil => simp [Quiet.refl]
  | cons a w ih =>
    refine (ahead l _ (h a (by simp))).trans ?_
    simpa using ih (l++[a]) (fun x hx => h _ (.tail _ hx))

theorem backward (d : Bool) (q : State) (l r w : W) (h : ∀ a ∈ w, Goes q a q a (!d)) :
    Quiet (away d q (l++w) r) (away d q l (w++r)) := by
  induction w generalizing l with
  | nil => simp [Quiet.refl]
  | cons a w ih =>
    have e := (ih (l++[a]) (fun x hx => h _ (.tail _ hx))).trans
      (inward (d:=d) l _ (h a (by simp)))
    simpa using e

def clean (w : W) := ∀ a ∈ w, a ≠ .blank ∧ a ≠ .anchor

theorem clean.append (h : clean u) (k : clean v) : clean (u++v) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (h a) (k a)

theorem clean.reverse (h : clean u) : clean u.reverse := fun a k => h a (List.mem_reverse.mp k)

theorem seek (o : Op) (l r : W) (h : clean w) :
    Quiet (face (side o) (.seek o) l (w++r))
      (face (side o) (.seek o) (l++w) r) := by
  apply forward
  intro a k
  exact ⟨rfl,by simp [rule,(h a k).1]⟩

theorem back (d b : Bool) (l r : W) (h : clean w) :
    Quiet (away d (.back d b) (l++w) r) (away d (.back d b) l (w++r)) := by
  apply backward
  intro a k
  have g := (h a k).2
  cases a <;> first | contradiction | exact ⟨rfl,rfl⟩

end DepthS.Interpreter
