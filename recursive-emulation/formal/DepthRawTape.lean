import DepthRawCost
import DepthSharing
import LiveSize

/-! A lookup by unary length with validation. Each stack has an
explicit structural budget. Even malformed terms respect both budgets. -/
namespace Live.Branch.Raw.Labels
open TwoScans TwoScans.Term
open DirectMemory MultiwayFork DirectS Shield
open DirectMemory.Compiled (marker)
open DirectMemory.Decode (basePath atPath_strict)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable (a : Tags Q Γ) {t : Term} {B : Nat}

def lookup (t : Term) : Option (Desc.Tag Q Γ) :=
  match a.items[size t - 1]? with
  | none => none
  | some k => if marker a k = t then some k else none

theorem fast (t : Term) : lookup a t=Decode.lookup a t := by
  cases h : Decode.lookup a t with
  | some k =>
    have e : marker a k=t := of_decide_eq_true (List.find?_some
      (p:=fun j => decide (marker a j=t)) h)
    rw [← e,lookup]
    simp only [marker,Compiled.markerNat_size,Nat.add_sub_cancel,
      List.getElem?_idxOf (a.cover k),↓reduceIte]
  | none =>
    rw [lookup]
    split
    · rfl
    · split
      · rename_i k _ e
        rw [← e,Decode.lookup_marker] at h
        contradiction
      · rfl

def head (t : Term) := lookup a (right (right (right (right (right (left t))))))
theorem head_eq (t : Term) : head a t=peek a t := fast a _

def scan : Nat → Term → Option (List Γ)
  | 0,_ => none
  | n+1,t =>
    match head a t with
    | none => none
    | some tag =>
      match tag.k with
      | .zero | .baseEmpty => some []
      | .base => do return (← tag.head) :: (← scan n (← atPath t basePath))
      | .straight => do return (← tag.head) :: (← scan n (← atPath t straightPath))
      | .turn => do return (← tag.head) :: (← scan n (← atPath t turnPath)).tail

theorem scan_eq (s : size t≤B) : scan a B t=stack a t := by
  induction B generalizing t with
  | zero => have := sizePos t; omega
  | succ n ih =>
    rw [scan,head_eq,stack]
    cases e : peek a t with
    | none => rfl
    | some tag =>
      cases f : tag.k with
      | zero | baseEmpty => simp [f]
      | base =>
        cases h : atPath t basePath with
        | none => cases eh : tag.head <;> simp [f,eh]
        | some z =>
          have le := atPath_strict h
          simp [f,ih (t:=z) (by omega)]
      | straight =>
        cases h : atPath t straightPath with
        | none => cases eh : tag.head <;> simp [f,eh]
        | some z =>
          have le := atPath_strict h
          simp [f,ih (t:=z) (by omega)]
      | turn =>
        cases h : atPath t turnPath with
        | none => cases eh : tag.head <;> simp [f,eh]
        | some z =>
          have le := atPath_strict h
          simp [f,ih (t:=z) (by omega)]

def read (B : Nat) (t : Term) : Option (Tape Q Γ) := do
  let k ← head a (stacksAt t).2
  let m ← k.control
  let l ← scan a B (stacksAt t).1
  let r ← scan a B (stacksAt t).2
  return ⟨m,l,r⟩

theorem read_eq (s : size t≤B) : read a B t=readCall a t := by
  have e := stacksAt_occ t
  rw [read,readCall,decodeStacks,head_eq,scan_eq a ((DepthS.size_occ e.1).trans s),
    scan_eq a ((DepthS.size_occ e.2).trans s)]

theorem scan_bound {y : List Γ} (e : scan a B t=some y) : y.length≤B := by
  induction B generalizing t y with
  | zero => contradiction
  | succ n ih =>
    rw [scan] at e
    cases h : head a t with
    | none => rw [h] at e; contradiction
    | some tag =>
      rw [h] at e
      cases f : tag.k <;> simp only [f,Option.bind_eq_bind,Option.bind_eq_some_iff,
        pure,Option.some.injEq] at e
      · subst y; simp
      · subst y; simp
      all_goals
        obtain ⟨_,_,_,_,l,h,rfl⟩ := e
        have := ih h
        simp only [List.length_cons,List.length_tail]
        omega

theorem read_bound {x : Tape Q Γ} (e : read a B t=some x) :
    x.focus.length≤B ∧ x.opposite.length≤B := by
  simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at e
  obtain ⟨_,_,_,_,_,l,_,r,rfl⟩ := e
  exact ⟨scan_bound a l,scan_bound a r⟩

theorem label_bound {x : Tape Q Γ} (e : readCall a t=some x) :
    x.focus.length≤size t ∧ x.opposite.length≤size t :=
  read_bound a ((read_eq a le_rfl).trans e)

end Live.Branch.Raw.Labels
