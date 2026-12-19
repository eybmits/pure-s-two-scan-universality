import InterpPrint

/-! Any stop on an initialized interpreter has a finite guest derivation.
The reverse implication also identifies the entire word of output. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)

variable {n : Nat} {t v : Config} {i : Nat} {g : Guest n} {q : Fin n} {x : Stacks} {y : Bits}

theorem produce (h : Result g q x y) (f : Represents g q x t) : Gives t y := by
  induction h generalizing t with
  | last e =>
    obtain ⟨z,p,hz⟩ := simulate f
    rw [e] at hz
    exact p.quiet.gives (finished hz)
  | more e _ ih =>
    obtain ⟨z,p,hz⟩ := simulate f
    rw [e] at hz
    exact p.quiet.gives (ih hz)

theorem later_stop {j : Nat} (a : out t=.go) (s : out (clock step j t)=.stop) :
    ∃ k < j, out (clock step k (step t))=.stop := by
  cases j with
  | zero => cases a.symm.trans s
  | succ k => exact ⟨k,Nat.lt_succ_self k,s⟩

theorem Quiet.stop (a : Quiet t v) (s : out (clock step i t)=.stop) :
    ∃ j ≤ i, out (clock step j v)=.stop := by
  induction a generalizing i with
  | refl => exact ⟨i,le_rfl,s⟩
  | cons h _ ih =>
    obtain ⟨k,l,m⟩ := later_stop h s
    obtain ⟨j,b,f⟩ := ih m
    exact ⟨j,b.trans l.le,f⟩

theorem reflects (f : Represents g q x t) (s : out (clock step i t)=.stop) :
    ∃ y, Result g q x y := by
  induction i using Nat.strong_induction_on generalizing t q x with
  | h i ih =>
    obtain ⟨v,a,b⟩ := simulate f
    obtain ⟨k,l,m⟩ := later_stop a.1 s
    obtain ⟨j,d,e⟩ := a.2.stop m
    rcases h : move g q x with ⟨_|p,z⟩
    · exact ⟨_,.last h⟩
    · rw [h] at b
      obtain ⟨y,r⟩ := ih j (lt_of_le_of_lt d l) (q:=p) (x:=z) b e
      exact ⟨y,.more h r⟩

theorem deterministic (h : Result g q x y) {y'} (h' : Result g q x y') : y=y' := by
  induction h generalizing y' with
  | last e => cases h' with
    | last f => rw [e] at f; cases f; rfl
    | more f _ => rw [e] at f; cases f
  | more e _ ih => cases h' with
    | last f => rw [e] at f; cases f
    | more f u => rw [e] at f; cases f; exact ih u

end DepthS.Interpreter
