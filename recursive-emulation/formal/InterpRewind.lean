import InterpCursor

/-! Sweeps to the left sentinel, cursor advancement, and final entry into
the destination record. No time bound or fairness assumption is used. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)

variable {x y z : Config} {l r u v w : W} {q p : State} {a b : Sym}

def Home (q p : State) :=
  Goes q .dollar p .dollar true ∧ ∀ a : Sym, a ≠ .dollar → Goes q a q a false

theorem origin_home : Home .origin .first :=
  ⟨⟨rfl,rfl⟩,fun a h => ⟨rfl,by simp [rule,unwind,h]⟩⟩
theorem rewind_home : Home .rewind .findMark :=
  ⟨⟨rfl,rfl⟩,fun a h => ⟨rfl,by simp [rule,unwind,h]⟩⟩
theorem jump_home : Home .jump .cursor :=
  ⟨⟨rfl,rfl⟩,fun a h => ⟨rfl,by simp [rule,unwind,h]⟩⟩
theorem finish_home : Home .finish .enter :=
  ⟨⟨rfl,rfl⟩,fun a h => ⟨rfl,by simp [rule,unwind,h]⟩⟩

theorem lhs_end (x : Bits) (n) : lhs x n = ((gap n).reverse ++ x.map Sym.bit) ++ [.dollar] := by
  simp [lhs,outer,stored,boundary]

theorem home (xs : Bits) (n) (u v : W) (h : Home q p) (e : clear .dollar u) :
    Quiet (lt q (lhs xs n ++ u) v) (rt p (lhs xs n) (u++v)) := by
  have move := left q (lhs xs n) v u (fun a ha => h.2 a (by rintro rfl; exact e ha))
  apply move.trans
  rw [lhs_end]
  exact lr _ _ h.1

theorem rewind (xs : Bits) (n) (u v : W) (h : clear .dollar u) :
    Quiet (lt .rewind (lhs xs n ++ u) (.cursor::v))
      (rt .findMark (lhs xs n) (u ++ .cursor::v)) :=
  home xs n u _ rewind_home h

theorem beginCursor (xs : Bits) (n) {w : W}
    (hw : ∃ t, w=Sym.dot::t) :
    Quiet (rt .first (lhs xs n) w) (rt .findMark (lhs xs n) (pin 0 w)) := by
  obtain ⟨t,rfl⟩ := hw
  refine (rl _ _ (q:=.first) (a:=.dot) (p:=.rewind) (b:=.cursor) ⟨rfl,rfl⟩).trans ?_
  simpa [pin] using rewind xs n [] t (by simp [clear])

theorem seekCursor (l r : W) (h : clear .cursor u) :
    Quiet (rt .cursor l (u ++ .cursor::r)) (rt .advance ((l++u)++[.dot]) r) := by
  have mv (a : Sym) (ha : a ∈ u) : Goes .cursor a .cursor a true := by
    have e : a ≠ .cursor := by rintro rfl; exact h ha
    cases a <;> first | contradiction | exact ⟨rfl,rfl⟩
  exact (right _ _ _ _ mv).trans (rr _ _ ⟨rfl,rfl⟩)

theorem advance (l r : W) (h : dots u = 0) :
    Quiet (rt .advance l (u ++ .dot::r)) (lt .rewind (l++u) (.cursor::r)) := by
  have mv (a : Sym) (ha : a ∈ u) : Goes .advance a .advance a true := by
    have e : a ≠ .dot := by rintro rfl; exact no_dots h ha
    cases a <;> first | contradiction | exact ⟨rfl,rfl⟩
  exact (right _ _ _ _ mv).trans (rl _ _ ⟨rfl,rfl⟩)

theorem cursor_step (xs : Bits) (n i) (w : W) (hc : clear .cursor w) (hd : clear .dollar w)
    (k : i+1 < dots w) :
    Quiet (rt .cursor (lhs xs n) (pin i w)) (rt .findMark (lhs xs n) (pin (i+1) w)) := by
  obtain ⟨a,b,c,rfl,rfl,hb⟩ := adjacent w i k
  let pre := a ++ Sym.dot::b
  have count : dots a+1=dots pre := by simp [pre,dots_append,dots_cons,hb]
  have shape : a ++ Sym.dot::(b++ .dot::c) = pre ++ .dot::c := by simp [pre]
  rw [pin_at,count,shape,pin_at]
  have e : clear .dollar pre := (clear_append.mp (shape ▸ hd : clear .dollar (pre ++ .dot::c))).1
  refine (seekCursor _ _ (clear_append.mp hc).1).trans ((advance _ _ hb).trans ?_)
  simpa [pre] using rewind xs n pre c e

theorem enter (l : W) (h : clear .cursor u) (v : W) :
    Quiet (rt .enter l (pin (dots u) (u ++ .dot::v)))
      (rt .fetch ((l++u)++[.dot]) v) := by
  have mv (a : Sym) (ha : a ∈ u) : Goes .enter a .enter a true := by
    have e : a ≠ .cursor := by rintro rfl; exact h ha
    cases a <;> first | contradiction | exact ⟨rfl,rfl⟩
  rw [pin_at]
  exact (right _ _ _ _ mv).trans (rr _ _ ⟨rfl,rfl⟩)

end DepthS.Interpreter
