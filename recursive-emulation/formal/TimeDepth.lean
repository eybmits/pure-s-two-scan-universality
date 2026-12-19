import TimeBase
namespace Live.Timing
open TwoScans TwoScans.Term DirectMemory
variable {Q Γ : Type}

/-- Count only generated records, retaining the maximum below every
base cell as well. This makes the tail inequality valid on raw inputs. -/
def height : Desc Q Γ → Nat
  | .base _ _ t => height t
  | .grown _ _ _ a b => max (height a) (height b) + 1
  | _ => 0

theorem depth_le (d : Desc Q Γ) : depth d ≤ height d := by
  induction d with
  | grown _ _ _ a b ih jh => simp only [depth,height]; omega
  | _ => simp [depth]

theorem canonical_le (d : Desc Q Γ) : height d.canonical ≤ height d := by
  unfold Desc.canonical
  split
  · simp [height]
  · exact le_rfl

theorem tail_le (d : Desc Q Γ) : height d.tail ≤ height d := by
  induction d with
  | zero | baseEmpty => exact le_rfl
  | base _ _ t _ => exact canonical_le t
  | grown b _ _ u v ih _ =>
    cases b
    · have h := canonical_le v
      simp only [height,Desc.tail]
      omega
    · simp only [height,Desc.tail]
      omega

theorem initial_zero (m : Mark Q) (xs : List Γ) : height (Desc.initial m xs) = 0 := by
  induction xs <;> simp [Desc.initial,height, *]

theorem depth_at (δ : Q → Γ → Instruction Q Γ) (blank : Γ) (x : Tape Q Γ) (i : Nat) :
    let h := flow δ blank x i
    max (depth h.focus) (depth h.opposite) ≤ i := by
  have high (j : Nat) :
      let h := flow δ blank x j
      height h.focus ≤ j ∧ height h.opposite ≤ j := by
    induction j with
    | zero => simp [flow,Heap.initial,initial_zero]
    | succ j ih =>
      let h := flow δ blank x j
      obtain ⟨hl,hr⟩ := ih
      have advance (b : Bool) (s : Mark Q) (c : Γ) :
          height (h.advance b s c).focus ≤ j+1 ∧ height (h.advance b s c).opposite ≤ j+1 := by
        change height h.focus ≤ j at hl
        change height h.opposite ≤ j at hr
        have := tail_le h.focus
        cases b <;> simp only [Heap.advance,height,Bool.false_eq_true,↓reduceIte] <;> omega
      obtain ⟨m,hm⟩ : ∃ m, h.opposite.mark = some m :=
        ⟨_,(flow_rep δ blank x j).1⟩
      have eq := flow_step δ blank x j
      change Heap.machineStep _ _ h = _ at eq
      simp [Heap.machineStep,hm,delta] at eq
      rw [←eq]
      exact advance _ _ _
  have := high i
  exact max_le ((depth_le _).trans this.1) ((depth_le _).trans this.2)

/-- A convenient upper bound on the time to expose the call at tick k.
The local budget is 13n + 2m + 126 + 60i at tick i. -/
def budget (n m k : Nat) := k * (13*n + 2*m + 96) + 30*k*k

theorem budget_next (n m i : Nat) :
    budget n m (i+1) = budget n m i + (13*n + 2*m + 126 + 60*i) := by
  simp only [budget,Nat.succ_mul,Nat.mul_succ,Nat.add_mul]
  omega

theorem budget_mono (n m : Nat) : Monotone (budget n m) := by
  intro i j le
  induction le with
  | refl => exact le_rfl
  | step _ ih => rw [budget_next]; exact ih.trans (Nat.le_add_right ..)
end Live.Timing
