import InterpSerial

/-! The halt-only table on 38 states. Up to the halt action, this is
the word interpreter with the last two states removed. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)
namespace Decision

abbrev S := {q : State // q ≠ .start ∧ q ≠ .emit}
abbrev T := Tape S Sym

def stop : S := ⟨.halt,by decide⟩
def cut (q : State) : S := if h : q≠.start ∧ q≠.emit then ⟨q,h⟩ else stop

def names : Alphabet S where
  items := states.items.filterMap fun q =>
    if h : q ≠ .start ∧ q ≠ .emit then some ⟨q,h⟩ else none
  cover := by
    rintro ⟨q,h⟩
    exact List.mem_filterMap.mpr ⟨q,states.cover _,by simp [h]⟩

def transition (q : S) (a : Sym) : Instruction S Sym :=
  if q = stop then ⟨stop,a,true⟩
  else
    let i := rule q.val a
    ⟨cut i.nextState,i.write,i.moveRight⟩

def small : Machine S Sym :=
  ⟨names,symbols,transition,.blank,fun q _ => if q=stop then .stop else .go⟩

theorem size : names.items.length = 38 ∧ small.table.slots=154 ∧ period 154=282 := by
  rw [Machine.capacity]
  decide

def project (t : Config) : T :=
  ⟨⟨cut t.control.state,t.control.rightward⟩,t.focus,t.opposite⟩

def End (t : Config) := (project t).control.state = stop
def tick := Live.tick transition .blank

theorem unfold_cut (q : State) : cut q=stop ↔ q=.halt ∨ q=.start ∨ q=.emit := by
  cases q <;> simp [cut,stop]

theorem closed {t : Config} (h : End t) : End (step t) := by
  change cut t.control.state = stop at h
  change cut (rule t.control.state (t.focus.head?.getD .blank)).nextState = stop
  rcases (unfold_cut _).mp h with d|d|d <;> rw [d]
  · cases t.focus.head?.getD .blank <;> rfl
  · rfl
  · rfl

theorem coincide (t : Config) (h : ¬ End t) : tick (project t)=project (step t) := by
  change cut t.control.state ≠ stop at h
  have k := mt (unfold_cut _).mpr h
  have v : (cut t.control.state).val=t.control.state := by
    rw [cut,dite_eq_left (show t.control.state≠.start ∧ t.control.state≠.emit from
      ⟨fun a => k (.inr (.inl a)),fun a => k (.inr (.inr a))⟩)]
  simp only [tick,step,Live.tick,project,transition,ite_eq_right h,v]
  rfl

theorem stopped {t : T} (h : t.control.state=stop) : (tick t).control.state=stop := by
  change (transition t.control.state _).nextState = stop
  simp [transition,h]

theorem trace (t : Config) (i : Nat) :
    (clock tick i (project t)).control.state=stop ↔ End (clock step i t) := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih =>
    by_cases h : End t
    · have a : ∀ (k : Nat), (clock tick k (project t)).control.state=stop := by
        intro k
        induction k with
        | zero => exact h
        | succ k v => rw [clock_succ]; exact stopped v
      have b : ∀ (k : Nat), End (clock step k t) := by
        intro k
        induction k with
        | zero => exact h
        | succ k v => rw [clock_succ]; exact closed v
      exact iff_of_true (a _) (b _)
    · rw [clock,coincide _ h,ih]
      rfl

theorem event (t : Config) (i : Nat) :
    small.trace (project t) i=.stop ↔ End (clock step i t) := by
  rw [← trace]
  change (if (clock tick i (project t)).control.state=stop then Token.stop else .go)=.stop ↔ _
  simp

end Decision
end DepthS.Interpreter
