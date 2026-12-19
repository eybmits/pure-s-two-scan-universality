import InterpDecision

/-! Transferring halting and divergence to the shorter physical table. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)
namespace Decision

variable {t v : Config} {i : Nat}

theorem forwards (p : Quiet t v) (s : End (clock step i t)) :
    ∃ j ≤ i, End (clock step j v) := by
  induction p generalizing i with
  | refl => exact ⟨i,le_rfl,s⟩
  | cons _ _ ih =>
    cases i with
    | zero => exact ih (i:=0) (closed s)
    | succ i =>
      obtain ⟨j,l,e⟩ := ih (i:=i) s
      exact ⟨j,Nat.le_succ_of_le l,e⟩

theorem progress (p : Later t v) (n : ¬ End t) (s : End (clock step i t)) :
    ∃ j < i, End (clock step j v) := by
  cases i with
  | zero => exact False.elim (n s)
  | succ i =>
    obtain ⟨j,l,e⟩ := forwards (i:=i) p.2 s
    exact ⟨j,Nat.lt_succ_of_le l,e⟩

theorem back (p : Quiet t v) (s : ∃ i, End (clock step i v)) :
    ∃ i, End (clock step i t) := by
  induction p with
  | refl => exact s
  | cons _ _ ih =>
    obtain ⟨i,e⟩ := ih s
    exact ⟨i+1,e⟩

theorem live {p : List Ins} {k} {x} (h : Fetch p k x t) : ¬ End t := by
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := h
  exact fun h => absurd (congrArg Subtype.val h) (show State.fetch≠.halt from by decide)

theorem finalState {x} (h : Finish x t) : End t := by
  obtain ⟨_,_,_,_,_,rfl⟩ := h
  rfl

variable {n : Nat} {g : Guest n} {q : Fin n} {x : Stacks} {y : Bits}

theorem sound (f : Represents g q x t) (s : End (clock step i t)) :
    ∃ y, Result g q x y := by
  induction i using Nat.strong_induction_on generalizing t q x with
  | h i ih =>
    obtain ⟨v,a,b⟩ := simulate f
    obtain ⟨j,d,e⟩ := progress a (live f) s
    rcases h : move g q x with ⟨_|p,z⟩
    · exact ⟨_,.last h⟩
    · rw [h] at b
      obtain ⟨y,r⟩ := ih j d (q:=p) (x:=z) b e
      exact ⟨y,.more h r⟩

theorem reaches (r : Result g q x y) (f : Represents g q x t) :
    ∃ i, End (clock step i t) := by
  induction r generalizing t with
  | last h =>
    obtain ⟨v,a,b⟩ := simulate f
    rw [h] at b
    exact back a.quiet ⟨0,finalState b⟩
  | more h _ ih =>
    obtain ⟨v,a,b⟩ := simulate f
    rw [h] at b
    exact back a.quiet (ih b)

def seed (t : Config) := small.table.seed (project t)

theorem detects (t : Config) :
    (∃ j, beacon <:+: bits 154 (seed t) j) ↔ ∃ i, End (clock step i t) := by
  rw [← size.2.1]
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨i,_,e⟩ := (small.emits (project t) j).mp h
    exact ⟨i,(event t i).mp e⟩
  · rintro ⟨i,h⟩
    exact ⟨_,(small.emits (project t) _).mpr ⟨i,Nat.lt_succ_self _,(event t i).mpr h⟩⟩

theorem halts (g : Guest (n+1)) (xs : Bits) :
    (∃ j, beacon <:+: bits 154 (seed (initial g xs)) j) ↔
      ∃ y, Result g 0 (load xs) y := by
  rw [detects]
  exact ⟨fun ⟨_,h⟩ => sound (initial_ok g xs) h,fun ⟨_,r⟩ => reaches r (initial_ok g xs)⟩

end Decision
end DepthS.Interpreter
