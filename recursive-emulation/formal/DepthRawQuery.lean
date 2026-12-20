import DepthRawAll

/-! A small navigation language. The only test on data is a child
step guarded by the 35-state colour algebra. Each syntax occurrence is
visited at most once in an evaluation. Loops are unrolled by size. -/
namespace Live.Branch.Raw.Query
open TwoScans TwoScans.Term
open DirectMemory MultiwayFork DirectS Shield
open Live.Flow
variable {B a b n m : Nat} {t u : Term} {p q : Sel}

inductive Code where
  | fail
  | stay
  | go (d : Bool)
  | seq (p q : Code)
  | otherwise (p q : Code)
  | guard (p q : Code)

namespace Code
def run : Code → Sel
  | fail => fun _ => none
  | stay => some
  | go d => step d
  | seq p q => seqS p.run q.run
  | otherwise p q => alt p.run q.run
  | guard p q => fun t => if (p.run t).isSome then q.run t else none

def weight : Code → Nat
  | fail | stay | go _ => 1
  | seq p q | otherwise p q | guard p q => p.weight + q.weight + 1

def visits : Code → Term → Nat
  | fail, _ | stay, _ | go _, _ => 1
  | seq p q, x =>
    p.visits x + (match p.run x with | none => 0 | some y => q.visits y) + 1
  | otherwise p q, x =>
    p.visits x + (if (p.run x).isSome then 0 else q.visits x) + 1
  | guard p q, x =>
    p.visits x + (if (p.run x).isSome then q.visits x else 0) + 1

theorem limit (P : Code) (x : Term) : P.visits x ≤ P.weight := by
  induction P generalizing x with
  | fail | stay | go => exact le_rfl
  | seq p q h k | otherwise p q h k | guard p q h k =>
    rw [visits,weight]
    apply Nat.succ_le_succ
    apply Nat.add_le_add (h x)
    split
    · first | exact Nat.zero_le _ | exact k _
    · first | exact Nat.zero_le _ | exact k _

/-- Execute and count in the same pass, retaining the result of the
first subquery. The test only inspects the success bit. -/
def execute : Code → Term → Option Term × Nat
  | fail,_ => (none,1)
  | stay,x => (some x,1)
  | go b,x => (step b x,1)
  | seq p q,x =>
    match p.execute x with
    | (none,i) => (none,i+1)
    | (some y,i) =>
      let (z,j) := q.execute y
      (z,i+j+1)
  | otherwise p q,x =>
    match p.execute x with
    | (some y,i) => (some y,i+1)
    | (none,i) =>
      let (z,j) := q.execute x
      (z,i+j+1)
  | guard p q,x =>
    match p.execute x with
    | (none,i) => (none,i+1)
    | (some _,i) =>
      let (z,j) := q.execute x
      (z,i+j+1)

theorem measured (P : Code) (x : Term) : P.execute x=(P.run x,P.visits x) := by
  induction P generalizing x with
  | fail | stay | go => rfl
  | seq p q h k | otherwise p q h k | guard p q h k =>
    rw [execute,run,visits,h]
    cases e : p.run x <;> simp [k,seqS,alt,e]

theorem smaller {P : Code} (h : P.run t=some u) : size u ≤ size t := by
  induction P generalizing t u with
  | fail => contradiction
  | stay => cases h; exact le_rfl
  | go d => exact (shrink_step d h).le
  | seq p q i j =>
    obtain ⟨_,l,r⟩ := Option.bind_eq_some_iff.mp h
    exact (j r).trans (i l)
  | otherwise p q i j =>
    rw [run,alt] at h
    cases a : p.run t with
    | none => rw [a] at h; exact j h
    | some v => rw [a] at h; cases h; exact i a
  | guard p q i j =>
    simp only [run] at h
    split at h
    · exact j h
    · contradiction

end Code

structure Fits (B : Nat) (p : Sel) (a : Nat) where
  code : Code
  small : code.weight ≤ a
  correct : ∀ t, size t≤B → code.run t=p t

namespace Fits

def relax (h : Fits B p a) (l : a≤b) : Fits B p b := by
  obtain ⟨P,w,e⟩ := h
  exact ⟨P,w.trans l,e⟩

def go (d : Bool) : Fits B (step d) 1 := ⟨.go d,le_rfl,fun _ _ => rfl⟩

def seq (h : Fits B p a) (k : Fits B q b) : Fits B (seqS p q) (a+b+1) := by
  obtain ⟨P,w,e⟩ := h
  obtain ⟨Q,v,f⟩ := k
  refine ⟨.seq P Q,Nat.succ_le_succ (Nat.add_le_add w v),fun t l => ?_⟩
  rw [Code.run,seqS,seqS,← e t l]
  cases hit : P.run t with
  | none => rfl
  | some y => exact f y ((Code.smaller hit).trans l)

def alt (h : Fits B p a) (k : Fits B q b) : Fits B (Flow.alt p q) (a+b+1) := by
  obtain ⟨P,w,e⟩ := h
  obtain ⟨Q,v,f⟩ := k
  refine ⟨.otherwise P Q,Nat.succ_le_succ (Nat.add_le_add w v),fun t l => ?_⟩
  simp only [Code.run,Flow.alt,e t l,f t l]

def test (h : Fits B p a) (k : Fits B q b) :
    Fits B (fun t => if (p t).isSome then q t else none) (a+b+1) := by
  obtain ⟨P,w,e⟩ := h
  obtain ⟨Q,v,f⟩ := k
  refine ⟨.guard P Q,Nat.succ_le_succ (Nat.add_le_add w v),fun t l => ?_⟩
  simp only [Code.run,e t l,f t l]

end Fits

def repeatUntil (P Q : Code) : Nat → Code
  | 0 => .fail
  | j+1 => .otherwise P (.seq Q (repeatUntil P Q j))

theorem repeatWeight (P Q : Code) (j : Nat) :
    (repeatUntil P Q j).weight = (P.weight+Q.weight+2)*j + 1 := by
  induction j with
  | zero => simp [repeatUntil,Code.weight]
  | succ j ih =>
    rw [repeatUntil,Code.weight,Code.weight,ih,Nat.mul_succ]; omega

def Fits.loop (h : Fits B p a) (k : Fits B q b) (down : Shrink q) :
    Fits B (Live.loop p q) ((a+b+2)*B+1) := by
  obtain ⟨P,w,e⟩ := h
  obtain ⟨Q,v,f⟩ := k
  refine ⟨repeatUntil P Q B,?_,?_⟩
  · rw [repeatWeight]; exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (by omega))
  suffices ∀ i≤B, ∀ x, size x≤i → (repeatUntil P Q i).run x=Live.loop p q x from this B le_rfl
  intro i
  induction i with
  | zero => intro _ x l; have := sizePos x; omega
  | succ i ih =>
    intro h x l
    rw [repeatUntil,Code.run,Code.run,Flow.alt,seqS,e _ (l.trans h),f _ (l.trans h),Live.loop]
    cases y : p x with
    | some => rfl
    | none =>
      cases z : q x with
      | none => rfl
      | some v =>
        have s := down z
        simpa [s] using ih (by omega) v (by omega)

end Live.Branch.Raw.Query
