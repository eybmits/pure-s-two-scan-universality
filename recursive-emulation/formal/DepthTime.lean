import DepthExclusive

/-! Exact step counts and amortization. Credit counts stored writes
that can still contribute to a later pop on the two active stacks. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app

variable {Q Γ : Type}

def credit : Desc Q Γ → Nat
  | .zero | .baseEmpty _ => 0
  | .base _ _ t => credit t
  | .grown true _ _ u _ => credit u + 1
  | .grown false _ _ _ v => credit v + 1

def balance (h : Heap Q Γ) := credit h.focus + credit h.opposite

theorem credit_canonical (u : Desc Q Γ) : credit u.canonical = credit u := by
  cases u <;> rfl

theorem pop_credit (u : Desc Q Γ) : credit u.tail + popDepth u = credit u := by
  induction u with
  | zero | baseEmpty => rfl
  | base => exact credit_canonical _
  | grown b m c u v ih _ =>
    cases b
    · simp [Desc.tail,credit,credit_canonical,popDepth]
    · simp [Desc.tail,credit,popDepth,←Nat.add_assoc,ih]

theorem initial_credit (m : Mark Q) (l : List Γ) : credit (Desc.initial m l)=0 := by
  induction l with
  | nil => rfl
  | cons _ l ih => exact ih

theorem zero_balance (x : Tape Q Γ) : balance (Heap.initial x)=0 := by
  simp [balance,Heap.initial,initial_credit]

theorem advance_cost (N : Nat) (h : Heap Q Γ) (b : Bool) (m : Mark Q) (c : Γ) :
    submitCost N h b + period N * balance (Heap.advance h b m c) ≤
      3*N+416+2*period N+period N * balance h := by
  cases b with
  | true =>
    simp only [balance,Heap.advance,ite_true,credit,submitCost,Nat.mul_add,Nat.mul_one]
    omega
  | false =>
    have eq := congrArg (period N * ·) (pop_credit h.focus)
    rw [Nat.mul_add] at eq
    cases ex : h.focus.tailEmpty <;>
      simp only [balance,Heap.advance,credit,submitCost,ex,Bool.false_eq_true,↓reduceIte,
        Nat.mul_add,Nat.mul_one] <;> omega

theorem charge (N : Nat) (h h' : Heap Q Γ) (δ : Q → Γ → Instruction Q Γ) (blank : Γ)
    (step : Heap.machineStep (Live.delta δ) blank h = some h') :
    libraryDepth h'.opposite = libraryDepth h.opposite + 1 ∧
    5*N+656+period N*libraryDepth h.opposite ≤ tickCost N h h' ∧
    tickCost N h h' + period N * balance h' ≤
      5*N+656+period N*libraryDepth h.opposite + 2*period N + period N*balance h := by
  obtain ⟨m,hm⟩ : ∃ m, h.opposite.mark = some m := by
    cases hm : h.opposite.mark with
    | none => simp [Heap.machineStep,hm] at step
    | some m => exact ⟨m,rfl⟩
  let i := δ m.state (h.focus.top.getD blank)
  let b := i.moveRight != m.rightward
  let m' : Mark Q := ⟨i.nextState,i.moveRight⟩
  have eq : Heap.advance h b m' i.write = h' := by
    simpa [Heap.machineStep,hm,Live.delta,i,b,m'] using step
  subst h'
  have dir : ((Heap.advance h b m' i.write).opposite.kind == Kind.turn) = b := by
    cases b <;> rfl
  have upper := advance_cost N h b m' i.write
  rw [tickCost,dir,dispatchCost]
  refine ⟨rfl,?_,by omega⟩
  unfold submitCost
  split
  · have : 128 ≤ period N := by unfold period; omega
    omega
  · split <;> omega

def triangle : Nat → Nat
  | 0 => 0
  | i+1 => triangle i + i

theorem triangle_eq (i : Nat) : 2*triangle i+i=i*i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [triangle,Nat.mul_add 2,Nat.succ_mul i (i+1),Nat.mul_succ i i]
    omega

def floorTime (N i : Nat) := 25 + (5*N + 656)*i + period N*triangle i

theorem floor_next (N i : Nat) :
    floorTime N (i+1)=floorTime N i+(5*N+656+period N*i) := by
  simp only [floorTime,Nat.mul_succ,triangle,Nat.mul_add]
  omega

end DepthS
