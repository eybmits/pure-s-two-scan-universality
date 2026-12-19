import InterpSource

/-! Forward simulation to a halting configuration and reflection of
finite stop times. The head can change its orientation at every step. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)
namespace Macro
variable {Q : Type}

variable {Γ : Type} [Inhabited Γ] [DecidableEq Γ]

namespace Source
variable (m : Source Q Γ) [DecidableEq Q]
def At (v : Tape Q Γ) := m.net.At (pos v) (m.enc v)
def δ := Heap.tapeStep m.delta default

variable {v w : Tape Q Γ} {t : Config}

theorem one (f : m.At v t) (h : m.δ v=some w) :
    ∃ z, Later t z ∧ m.At w z := by
  obtain ⟨i,e,rfl⟩ := Option.map_eq_some_iff.mp h
  exact m.net.proceed (q:=pos v) (m.advance v i e) f

theorem travel (f : m.At v t) (h : StateTransition.Reaches m.δ v w) :
    ∃ z, Quiet t z ∧ m.At w z := by
  induction h with
  | refl => exact ⟨t,.refl _,f⟩
  | tail _ g ih =>
    obtain ⟨a,p,b⟩ := ih
    obtain ⟨z,k,h⟩ := m.one b g
    exact ⟨z,p.trans k.quiet,h⟩

theorem atEnd (f : m.At v t) (h : w ∈ StateTransition.eval m.δ v) :
    ∃ z, Quiet t z ∧ m.net.At .erase (m.trimmed w) z := by
  obtain ⟨r,e⟩ := StateTransition.mem_eval.mp h
  obtain ⟨a,p,b⟩ := m.travel f r
  have eq : m.delta w.control.state (current w) = none := Option.map_eq_none_iff.mp e
  obtain ⟨z,k,h⟩ := m.net.proceed (q:=pos w) (m.stopped w eq) b
  exact ⟨z,p.trans k.quiet,h⟩

theorem reflect {i : Nat} (f : m.At v t) (s : out (clock step i t)=.stop) :
    ∃ w, w ∈ StateTransition.eval m.δ v := by
  induction i using Nat.strong_induction_on generalizing v t with
  | h i ih =>
    cases h : m.δ v with
    | none => exact ⟨v,StateTransition.mem_eval.mpr ⟨.refl,h⟩⟩
    | some u =>
      obtain ⟨z,a,b⟩ := m.one f h
      obtain ⟨k,l,p⟩ := later_stop a.1 s
      obtain ⟨j,d,e⟩ := a.2.stop p
      rw [StateTransition.reaches_eval (f:=m.δ) (Relation.ReflTransGen.single h)]
      exact ih j (lt_of_le_of_lt d l) b e

def begin (xs : List Γ) : Tape Q Γ := ⟨⟨m.start,true⟩,xs,[]⟩
def init (xs : List Γ) := m.net.init (store m.alpha xs)

theorem loaded (xs : List Γ) : m.At (m.begin xs) (m.init xs) :=
  m.net.loaded (store m.alpha xs)

end Source

end Macro
end DepthS.Interpreter
