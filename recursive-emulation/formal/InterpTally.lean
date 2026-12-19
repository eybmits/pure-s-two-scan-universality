import InterpRewind

/-! The second track crosses one tally per return to the left boundary.
The cursor moves only on dots. The original transfer is restored at exit. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)

def tally (k : Nat) : W := List.replicate k .plus
def marks (k : Nat) : W := List.replicate k .cross
def active (i j : Nat) : W := .mark :: (marks i ++ tally j)
def address (k : Nat) : W := .bar :: tally k

@[simp] theorem dots_tally (k) : dots (tally k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show tally (k+1)=.plus::tally k from List.replicate_succ, dots_cons,ih]; rfl

@[simp] theorem dots_marks (k) : dots (marks k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show marks (k+1)=.cross::marks k from List.replicate_succ, dots_cons,ih]; rfl

@[simp] theorem dots_active (i j) : dots (active i j) = 0 := by simp [active,dots_cons,dots_append]
@[simp] theorem dots_address (k) : dots (address k) = 0 := by simp [address,dots_cons]

theorem clear_active {a : Sym} (x : a ≠ .mark) (y : a ≠ .cross) (z : a ≠ .plus)
    (i j) : clear a (active i j) := by
  simp [clear,active,tally,marks,x,y,z]

variable {x y z : Config} {l r u v w : W} {q p : State} {a b : Sym}

theorem find (l r : W) (h : clear .mark u) (i : Nat) :
    Quiet (rt .findMark l (u ++ .mark::(marks i ++ r)))
      (rt .tick (((l++u)++[.mark])++marks i) r) := by
  have mv (a : Sym) (ha : a ∈ u) : Goes .findMark a .findMark a true := by
    have e : a ≠ .mark := by rintro rfl; exact h ha
    exact ⟨rfl,by simp [rule,e]⟩
  have pass (a : Sym) (ha : a ∈ marks i) : Goes .tick a .tick a true := by
    have e : a = .cross := (List.mem_replicate.mp ha).2
    subst a; exact ⟨rfl,rfl⟩
  exact (right _ _ _ _ mv).trans ((rr _ _ (q:=.findMark) (a:=.mark) (p:=.tick)
    (b:=.mark) ⟨rfl,rfl⟩).trans (right _ _ _ _ pass))

theorem cross (xs : Bits) (n i j) (u v : W) (h : clear .mark u) (d : clear .dollar u) :
    Quiet (rt .findMark (lhs xs n) (u ++ active i (j+1) ++ v))
      (rt .cursor (lhs xs n) (u ++ active (i+1) j ++ v)) := by
  let pre := u ++ Sym.mark::marks i
  have pr : clear .dollar pre := by simpa [pre,marks,clear] using d
  have one : Goes .tick .plus .jump .cross false := ⟨rfl,rfl⟩
  have f := (find (lhs xs n) (.plus::(tally j++v)) h i).trans (rl _ _ one)
  have nx := home xs n pre (.cross::(tally j++v)) jump_home pr
  have g : marks (i+1)=marks i++[.cross] := List.replicate_succ'
  have k : tally (j+1)=.plus::tally j := List.replicate_succ
  simp only [active,g,k,pre,List.append_assoc,List.cons_append,List.nil_append] at f nx ⊢
  exact f.trans nx

theorem restore (l r : W) (i : Nat) :
    Quiet (lt .restore ((l++[.mark])++marks i) r) (lt .finish l (address i++r)) := by
  induction i generalizing r with
  | zero =>
    simp only [show marks 0=[] from rfl,List.append_nil]
    exact ll l r (q:=.restore) (a:=.mark) (p:=.finish) (b:=.bar) ⟨rfl,rfl⟩
  | succ i ih =>
    rw [show marks (i+1)=marks i++[.cross] from List.replicate_succ',← List.append_assoc]
    have h : Goes .restore .cross .restore .plus false := ⟨rfl,rfl⟩
    refine (ll _ r h).trans ?_
    have e : tally (i+1)=tally i++[.plus] := List.replicate_succ'
    simpa [address,e] using ih (.plus::r)

theorem lastTick (l r : W) (h : endsField r) : Quiet (rt .tick l r) (lt .restore l r) := by
  obtain ⟨a,r,rfl,e⟩ := h
  have g : Goes .tick a .restore a false := by
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  exact rl _ _ g

theorem exitField (xs : Bits) (n i) (u v : W) (h : clear .mark u)
    (d : clear .dollar u) (e : endsField v) :
    Quiet (rt .findMark (lhs xs n) (u ++ active i 0 ++ v))
      (rt .enter (lhs xs n) (u ++ address i ++ v)) := by
  have h₁ := (find (lhs xs n) v h i).trans ((lastTick _ _ e).trans
    ((restore _ v i).trans (home xs n u (address i ++ v) finish_home d)))
  simpa [active,tally] using h₁

end DepthS.Interpreter
