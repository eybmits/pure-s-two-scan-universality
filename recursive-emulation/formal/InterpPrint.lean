import InterpSimulate

/-! The physical output sweep, including explicit stored zeros.
The stop symbol is the first physical blank beyond the left stack. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)
open Live.Stream (Matches frame complete)

def Printed (t : Config) (w : List Token) :=
  Matches (fun i => some (out (clock step i t))) w

def Gives (t : Config) (y : Bits) :=
  complete y (fun i => some (out (clock step i t)))

variable {w : List Token} {t v : Config} {y : Bits}

theorem printed_nil (t : Config) : Printed t [] := by intro i a h; simp at h

theorem printed_cons {a} (h : out t=a) (m : Printed (step t) w) : Printed t (a::w) := by
  intro i b e
  cases i with
  | zero =>
    have ab : a=b := Option.some.inj e
    exact congrArg some (h.trans ab)
  | succ i => exact m i b e

theorem Quiet.gives (h : Quiet t v) (g : Gives v y) : Gives t y := by
  induction h with
  | refl => exact g
  | cons a _ ih =>
    obtain ⟨i,m⟩ := ih g
    refine ⟨i+1,?_⟩
    rw [List.replicate_succ,List.cons_append]
    exact printed_cons a m

theorem emit (xs : Bits) (n : Nat) (r : W) :
    Printed ⟨⟨.emit,false⟩,xs.map Sym.bit ++ gap n,r⟩ (xs.map Token.bit ++ [.stop]) := by
  induction xs generalizing r with
  | nil =>
    apply printed_cons _ (printed_nil _)
    cases n <;> rfl
  | cons a xs ih => exact printed_cons rfl (ih (.bit a::r))

theorem start (xs : Bits) (n : Nat) (r : W) :
    Printed (rt .start (lhs xs n) r) (frame xs) := by
  have eq : (lhs xs n).reverse = .dollar :: (xs.reverse.map Sym.bit ++ gap n) := by
    simp [lhs,outer,stored,boundary]
  unfold rt
  rw [eq]
  exact printed_cons rfl (printed_cons rfl (emit xs.reverse n
    (.dollar::(r.head?.getD .blank)::r.tail)))

theorem haltHome : Home .halt .start := by
  refine ⟨⟨rfl,rfl⟩,?_⟩
  intro a e
  cases a <;> first | contradiction | exact ⟨rfl,rfl⟩

theorem finished {x : Stacks} (f : Finish x t) : Gives t x.l := by
  obtain ⟨n,u,v,hu,hv,rfl⟩ := f
  have e : (v.head?.getD .blank)≠.dollar := by
    cases v with
    | nil => decide
    | cons a v => exact Ne.symm (clear_cons.mp hv).1
  have h : Quiet (rt .halt (lhs x.l n ++ u) v)
      (lt .halt (lhs x.l n ++ u) ((v.head?.getD .blank)::v.tail)) := by
    apply one rfl
    change Heap.tapeAdvance _ (rule .halt (v.head?.getD .blank)) = _
    rw [(haltHome.2 _ e).2]
    rfl
  exact (h.trans (home x.l n u _ haltHome hu)).gives ⟨0,start _ _ _⟩

end DepthS.Interpreter
