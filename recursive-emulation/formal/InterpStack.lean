import InterpOrient

/-! The two physical stacks. Ordinary stored zeros are different from
blank tape. Empty pops return zero and leave the sentinel in place. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)

def stored (d : Bool) (x : Bits) : W := boundary d :: x.reverse.map Sym.bit
def outer (d : Bool) (x : Bits) (n : Nat) := stored d x ++ gap n
def lhs (x : Bits) (n : Nat) := (outer false x n).reverse
def rhs (x : Bits) (n : Nat) := outer true x n

theorem stored_cons (d a) (x : Bits) :
    stored d (a::x) = stored d x ++ [.bit a] := by simp [stored]

theorem stored_clean (d) (x : Bits) : clean (stored d x) := by
  intro a ha
  rcases List.mem_cons.mp ha with e|h
  · rw [e]; cases d <;> decide
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    simp

def act : Op → Bits → Bool × Bits
  | .pop _,[] => (false,[])
  | .pop _,b::bs => (b,bs)
  | .push _ b,bs => (false,b::bs)

theorem push (d a : Bool) (l : W) (x : Bits) (n : Nat) :
    Quiet (face d (.seek (.push d a)) l (outer d x n))
      (away d (.back d false) l (outer d (a::x) (n-1))) := by
  have move : Goes (.seek (.push d a)) .blank (.back d false) (.bit a) (!d) := ⟨rfl,rfl⟩
  have h := (seek (.push d a) l (gap n) (stored_clean d x)).trans
    ((outermost (d:=d) _ n move).trans (back d false l _ (stored_clean d x)))
  simpa [side,outer,stored_cons] using h

theorem pop_nil (d : Bool) (l : W) (n : Nat) :
    Quiet (face d (.seek (.pop d)) l (outer d [] n))
      (away d (.back d false) l (outer d [] (n-1+1))) := by
  have g : Goes (.seek (.pop d)) .blank (.take d) .blank (!d) := ⟨rfl,rfl⟩
  have t : Goes (.take d) (boundary d) (.back d false) (boundary d) (!d) := by
    cases d <;> exact ⟨rfl,rfl⟩
  have h := (seek (.pop d) l (gap n) (stored_clean d [])).trans
    ((outermost (d:=d) _ n g).trans (inward (d:=d) l _ t))
  simpa [side,outer,stored,gap,List.replicate_succ] using h

theorem pop_cons (d a : Bool) (l : W) (x : Bits) (n : Nat) :
    Quiet (face d (.seek (.pop d)) l (outer d (a::x) n))
      (away d (.back d a) l (outer d x (n-1+2))) := by
  have g : Goes (.seek (.pop d)) .blank (.take d) .blank (!d) := ⟨rfl,rfl⟩
  have t : Goes (.take d) (.bit a) (.back d a) .blank (!d) := ⟨rfl,rfl⟩
  have h := (outermost (d:=d) ((l++stored d x)++[.bit a]) n g).trans
    ((inward (d:=d) (l++stored d x) _ t).trans (back d a l _ (stored_clean d x)))
  have h' := seek (.pop d) l (gap n) (stored_clean d (a::x))
  rw [stored_cons,← List.append_assoc l] at h'
  simpa [side,outer,stored_cons,gap,List.replicate_succ] using h'.trans h

theorem operate (o : Op) (l : W) (x : Bits) (n : Nat) :
    ∃ k, Quiet (face (side o) (.seek o) l (outer (side o) x n))
      (away (side o) (.back (side o) (act o x).1) l (outer (side o) (act o x).2 k)) := by
  cases o with
  | push d b => exact ⟨_,push d b l x n⟩
  | pop d =>
    cases x with
    | nil => exact ⟨_,pop_nil d l n⟩
    | cons a xs => exact ⟨_,pop_cons d a l xs n⟩

theorem trip (o : Op) (l w : W) (x : Bits) (n : Nat) (hw : clean w) :
    ∃ k, Quiet (face (side o) (.seek o) l (w++outer (side o) x n))
      (away (side o) (.back (side o) (act o x).1) l (w++outer (side o) (act o x).2 k)) := by
  obtain ⟨k,h⟩ := operate o (l++w) x n
  exact ⟨k,(seek o l _ hw).trans (h.trans (back _ _ _ _ hw))⟩

end DepthS.Interpreter
