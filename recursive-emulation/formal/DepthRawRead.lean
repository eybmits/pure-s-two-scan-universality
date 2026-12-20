import DepthRawRuns

/-! A simultaneous tree reader. Both children are visited. The number of
displayed nodes is bounded by the number of S leaves, on every input. -/
namespace Live.Branch.Raw
open TwoScans TwoScans.Term
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
open DepthS.Branch (Machine₂)
open DepthS.Branch.Machine₂ (point)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable {s₀ t u v : Term} {w : History} {d : Bool}
variable {n m : Nat}

theorem smaller (n m : Nat) : Shrink (prepare n m) :=
  Shrink.thenS (shrink_step _) (Shrink.thenS seek_shrink
    (Shrink.thenS (router_ok _ _ _).shrink (router_ok _ _ _).shrink))

theorem small_end : Shrink finish :=
  Shrink.thenS (Shrink.thenS (shrink_step _)
    (Shrink.thenS (shrink_step _) (Shrink.thenS (shrink_step _) (shrink_step _))))
    shrink_continueS

theorem separate (h : choose n m false t=some u) (k : choose n m true t=some v) :
    size u + size v < size t := by
  obtain ⟨l,g,b⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r,j,c⟩ := Option.bind_eq_some_iff.mp k
  have e := Option.some.inj (g.symm.trans j)
  subst r
  have small := smaller _ _ g
  obtain ⟨u',hu,b'⟩ := Option.bind_eq_some_iff.mp b
  obtain ⟨v',hv,c'⟩ := Option.bind_eq_some_iff.mp c
  have x := small_end b'
  have y := small_end c'
  cases l with
  | s => contradiction
  | app a c₀ =>
    rw [size] at small
    change step false _=some u' at hu
    change step true _=some v' at hv
    rw [step] at hu hv
    split at hu
    · rename_i dark
      rw [ite_eq_left dark] at hv
      have s : a=u' := Option.some.inj hu
      have k : c₀=v' := Option.some.inj hv
      subst u' v'
      omega
    · contradiction

inductive Image (Y : Type) where
  | empty
  | node (label : Y) (left right : Image Y)

namespace Image
variable {Y : Type}
def lookup : Image Y → History → Option Y
  | .empty,_ => none
  | .node y _ _,[] => some y
  | .node _ l r,b::w => lookup (if b then r else l) w

def count : Image Y → Nat
  | .empty => 0
  | .node _ l r => count l + count r + 1

end Image

variable {Y : Type} (label : Term → Y)

def render (n m : Nat) (t : Term) : Image Y :=
  .node (label t)
    (match _h : choose n m false t with
      | none => .empty
      | some z => render n m z)
    (match _g : choose n m true t with
      | none => .empty
      | some z => render n m z)
termination_by size t
decreasing_by all_goals exact (simple _ _ _).shrink (by assumption)

theorem exact_read (n m : Nat) (t : Term) (w : History) :
    (render label n m t).lookup w = (walk n m w t).map label := by
  induction w generalizing t with
  | nil => rw [render]; rfl
  | cons b w ih =>
    rw [render,Image.lookup,walk,seqS]
    cases b with
    | false =>
      cases h : choose n m false t <;> simp [Image.lookup,ih]
    | true =>
      cases h : choose n m true t <;> simp [Image.lookup,ih]

theorem count_bound (n m : Nat) (t : Term) : (render label n m t).count ≤ size t := by
  induction t using WellFounded.induction (measure size).wf with
  | h t ih =>
    rw [render,Image.count]
    cases h : choose n m false t with
    | none =>
      cases k : choose n m true t with
      | none => exact sizePos _
      | some v =>
        have s := (simple n m true).shrink k
        simpa [Image.count] using (Nat.succ_le_of_lt (lt_of_le_of_lt (ih v s) s))
    | some u =>
      have s := (simple n m false).shrink h
      cases k : choose n m true t with
      | none => exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih u s) s)
      | some v =>
        have q := (simple n m true).shrink k
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.add_le_add (ih u s) (ih v q))
          (separate h k))

def display (a : Tags Q Γ) (t : Term) :=
  render (readCall a) a.items.length (width a) t

theorem display_iff (a : Tags Q Γ) (t : Term) (w : History) :
    ((display a t).lookup w).isSome=true ↔ view a t w := by
  simp [display,exact_read,view,visible]

theorem display_read (a : Tags Q Γ) (t : Term) (w : History) :
    ((display a t).lookup w).join=inspect a w t := by
  rw [display,exact_read,inspect]
  cases walk _ _ _ t <;> rfl

end Live.Branch.Raw
