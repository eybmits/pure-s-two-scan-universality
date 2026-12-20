import SpineUniversal

/-! Entering the printing routine of the forty-state interpreter
can be detected before reading its finite output. -/
namespace DepthS.Interpreter.ClosedLO
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token frame)

variable {c t : Config} {y : Bits}

theorem emits (l r : W) :
    ∃ k, out (clock step k ⟨⟨.emit,false⟩,l,r⟩)=.stop := by
  induction l generalizing r with
  | nil => exact ⟨0,rfl⟩
  | cons a l ih =>
    obtain ⟨k,h⟩ := ih (a::r)
    exact ⟨k+1,h⟩

theorem stops {n : Nat} (h : (clock step n c).control.state = .start) :
    ∃ k, out (clock step k c)=.stop := by
  induction n generalizing c with
  | zero =>
    rcases c with ⟨⟨q,d⟩,l,r⟩
    change q = .start at h
    subst q
    cases d
    · obtain ⟨k,h⟩ := emits l.tail ((l.head?.getD .blank)::r)
      exact ⟨k+1,h⟩
    · obtain ⟨k,h⟩ := emits r ((l.head?.getD .blank)::l.tail)
      exact ⟨k+1,h⟩
  | succ n ih =>
    obtain ⟨k,h⟩ := ih (c:=step c) h
    exact ⟨k+1,h⟩

theorem goRight (q : State) (a : Sym) :
    (rule q a).nextState=.start → (rule q a).moveRight=true := by
  cases q <;> cases a <;> simp [rule,unwind,fieldRule] <;>
    repeat' first | split | simp_all

theorem orient (h : Quiet c t) (d : c.control.state ≠ .start)
    (s : t.control.state=.start) : t.control.rightward=true := by
  induction h with
  | refl => exact (d s).elim
  | @cons x z a h ih =>
    by_cases b : (step x).control.state = .start
    · cases h with
      | refl => exact goRight x.control.state (x.focus.head?.getD .blank) b
      | cons e _ =>
        unfold out at e
        rw [b] at e
        contradiction
    exact ih b s

theorem splitPrint (g : Gives c y) :
    ∃ t, Quiet c t ∧ t.control.state=.start ∧ Printed t (frame y) := by
  obtain ⟨i,m⟩ := g
  induction i generalizing c with
  | zero =>
    have a : out c=.start := Option.some.inj (m 0 .start rfl)
    refine ⟨c,.refl _,?_,m⟩
    unfold out at a
    cases e : c.control.state <;> rw [e] at a <;> try contradiction
    cases k : c.focus.head?.getD .blank <;> rw [k] at a <;> contradiction
  | succ i ih =>
    rw [List.replicate_succ,List.cons_append] at m
    have a : out c=.go := Option.some.inj (m 0 .go rfl)
    obtain ⟨t,h,q,r⟩ := ih (c:=step c) (fun j x e => m (j+1) x e)
    exact ⟨t,.cons a h,q,r⟩

end DepthS.Interpreter.ClosedLO
