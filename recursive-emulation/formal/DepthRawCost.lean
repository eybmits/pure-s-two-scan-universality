import DepthRawPorts

/-! A bounded evaluation of the entire labelled tree, with an explicit
count of navigation instructions and a separate charge for label reading. -/
namespace Live.Branch.Raw.Query
open TwoScans TwoScans.Term
open DirectMemory MultiwayFork DirectS Shield
open Live.Flow
variable {B a b n m : Nat} {t u : Term} {p q : Sel}

variable {Y : Type}

structure Program (B n m : Nat) where
  code : Bool → Code
  small : ∀ d, (code d).weight ≤ bound B n m
  exact : ∀ d t, size t≤B → (code d).run t=choose n m d t

def compile (B n m : Nat) : Program B n m :=
  ⟨fun d => (chooseFits B n m d).code,fun d => (chooseFits B n m d).small,
    fun d => (chooseFits B n m d).correct⟩

abbrev Answer (Y : Type) := Image Y × Nat

def descend (next : Term → Answer Y) : Option Term → Answer Y
  | none => (.empty,0)
  | some t => next t

def build (label : Term → Y) (charge : Term → Nat) (c : Bool → Code) :
    Nat → Term → Answer Y
  | 0,_ => (.empty,0)
  | j+1,t =>
    let (a,i) := (c false).execute t
    let (b,k) := (c true).execute t
    let l := descend (build label charge c j) a
    let r := descend (build label charge c j) b
    (.node (label t) l.1 r.1, i + k + charge t + l.2 + r.2)

variable (label : Term → Y) (charge : Term → Nat) (P : Program B n m)
    (cost : ∀ z, size z≤B → charge z≤a)

include cost in
theorem evaluate (j : Nat) (t : Term) (s : size t≤B) (l : size t≤j) :
    (build label charge P.code j t).1 = render label n m t ∧
    (build label charge P.code j t).2 ≤ (2*bound B n m + a)*(render label n m t).count := by
  induction j generalizing t with
  | zero => have := sizePos t; omega
  | succ j ih =>
    let next := build label charge P.code j
    have children (d : Bool) :
        let v := descend next (choose n m d t)
        let w := match choose n m d t with
          | none => Image.empty
          | some z => render label n m z
        v.1=w ∧ v.2 ≤ (2*bound B n m + a)*w.count := by
      cases h : choose n m d t with
      | none => exact ⟨rfl,Nat.zero_le _⟩
      | some z =>
        have := (simple n m d).shrink h
        exact ih z (by omega) (by omega)
    have c := ((P.code false).limit t).trans (P.small false)
    have d := ((P.code true).limit t).trans (P.small true)
    have k := cost t s
    rw [build,render,Code.measured,Code.measured]
    simp only [P.exact _ _ s]
    have left := children false
    have right := children true
    cases h : choose n m false t <;> cases f : choose n m true t <;>
      simp only [next,h,f,descend,Image.count,Nat.mul_add,Nat.mul_one] at left right ⊢ <;>
      exact ⟨by simp only [left.1,right.1],by omega⟩

include cost in
theorem budget (t : Term) (s : size t≤B) :
    (build label charge P.code B t).1 = render label n m t ∧
    (build label charge P.code B t).2 ≤ (2*bound B n m + a)*B := by
  obtain ⟨eq,h⟩ := evaluate label charge P cost B t s s
  exact ⟨eq,h.trans (Nat.mul_le_mul_left _ ((count_bound ..).trans s))⟩

end Live.Branch.Raw.Query
