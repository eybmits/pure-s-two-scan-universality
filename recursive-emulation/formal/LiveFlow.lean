import LiveStore
import DirectTerminal

/-! The reference heap path for a total instruction function. The default
of getD is unreachable along this path, as shown by flow_step. -/
namespace Live
open DirectMemory
open DirectTerminal (clock clock_succ)
variable {Q Γ : Type}

def delta (δ : Q → Γ → Instruction Q Γ) (q : Q) (c : Γ) := some (δ q c)

def tick (δ : Q → Γ → Instruction Q Γ) (blank : Γ) (x : Tape Q Γ) :=
  Heap.tapeAdvance x (δ x.control.state (x.focus.head?.getD blank))

def flow (δ : Q → Γ → Instruction Q Γ) (blank : Γ) (x : Tape Q Γ) : Nat → Heap Q Γ
  | 0 => Heap.initial x
  | n+1 =>
    let h := flow δ blank x n
    (Heap.machineStep (delta δ) blank h).getD h

theorem tick_extend [Inhabited Γ] (δ : Q → Γ → Option (Instruction Q Γ))
    (x : Tape (DirectTerminal.Phase Q) Γ) :
    tick (DirectTerminal.extend δ) default x = DirectTerminal.step δ x := rfl

variable (δ : Q → Γ → Instruction Q Γ) (blank : Γ) (x : Tape Q Γ)

private theorem next_heap {h : Heap Q Γ} {t : Tape Q Γ} (rep : h.Represents t) :
    ∃ k, Heap.machineStep (delta δ) blank h = some k ∧ k.Represents (tick δ blank t) := by
  have p := Heap.machine_step_correct (delta δ) blank rep
  change Heap.Related Heap.Represents (Heap.machineStep (delta δ) blank h)
    (some (tick δ blank t)) at p
  cases e : Heap.machineStep (delta δ) blank h with
  | none => rw [e] at p; contradiction
  | some k => rw [e] at p; exact ⟨k,rfl,p⟩

theorem flow_rep (n : Nat) :
    (flow δ blank x n).Represents (clock (tick δ blank) n x) := by
  induction n with
  | zero => exact Heap.represents_initial x
  | succ n ih =>
    obtain ⟨k,r,p⟩ := next_heap δ blank ih
    rw [flow,clock_succ]
    simpa only [r,Option.getD_some] using p

theorem flow_lib (n : Nat) : (flow δ blank x n).opposite.hasLibrary = true :=
  (flow_rep δ blank x n).2.1

theorem flow_step (n : Nat) :
    Heap.machineStep (delta δ) blank (flow δ blank x n) = some (flow δ blank x (n+1)) := by
  obtain ⟨k,r,_⟩ := next_heap δ blank (flow_rep δ blank x n)
  rw [flow]
  simp only [r,Option.getD_some]

end Live
