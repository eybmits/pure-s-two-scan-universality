import DepthLimits
import DepthRawSpectrum

/-!
A quantitative obstruction to causal single-valued decoding. Even an
arbitrary update rule with full access to the redex and its context
needs many distinguishable internal states at one and the same term.
-/
namespace DepthS.Memory
open TwoScans Relation
open Branch Branch.Machine₂
variable {M V I : Type} {R : Term → Term → Prop}
abbrev Confluent (R : Term → Term → Prop) :=
  ∀ {s₀ x y}, ReflTransGen R s₀ x → ReflTransGen R s₀ y →
    ∃ z, ReflTransGen R x z ∧ ReflTransGen R y z

/-- An observer may have internal state and nondeterministic updates.
Totality only requires that no physical transition is vetoed. -/
structure Monitor (M : Type) (R : Term → Term → Prop) where
  edge : Term × M → Term × M → Prop
  project : ∀ {x y}, edge x y → R x.1 y.1
  total : ∀ {t u} (a : M), R t u → ∃ b, edge (t,a) (u,b)

namespace Monitor
variable (A : Monitor M R) (s : Term × M)
abbrev run := ReflTransGen A.edge

theorem forget {u v} (h : A.run u v) : ReflTransGen R u.1 v.1 := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (A.project e)

theorem lift {u v} (a : M) (h : ReflTransGen R u v) :
    ∃ b, A.run (u,a) (v,b) := by
  induction h with
  | refl => exact ⟨_,.refl⟩
  | tail _ e ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨c,hc⟩ := A.total b e
    exact ⟨c,hb.tail hc⟩

theorem common (join : Confluent R) {t : Term} (f : I → Term)
    (h : ∀ i, ReflTransGen R t (f i)) (D : Finset I) :
    ∃ z, ReflTransGen R t z ∧ ∀ i ∈ D, ReflTransGen R (f i) z := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨t,.refl,by simp⟩
  | insert i D _ ih =>
    obtain ⟨u,hu,gu⟩ := ih
    obtain ⟨z,p,q⟩ := join hu (h i)
    refine ⟨z,hu.trans p,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|e
    · exact q
    · exact (gu j e).trans p

variable (read : Term × M → Option V) (future : V → V → Prop)
def Live := ∀ u, A.run s u → ∃ v y, A.run u v ∧ read v=some y
def Sound := ∀ u v x y, A.run s u → A.run u v → read u=some x →
    read v=some y → future x y

/-- A single raw term forces simultaneous distinguishability of all the
histories. This does not assume any upper bound on the time until a read. -/
theorem distinguish [Fintype I] (join : Confluent R)
    (live : A.Live s read) (sound : A.Sound s read future) (f : I → V)
    (seen : ∀ i, ∃ u, A.run s u ∧ read u=some (f i))
    (separate : ∀ i j y, future (f i) y → future (f j) y → i=j) :
    ∃ z : Term, ∃ g : I → M, Function.Injective g ∧
      ∀ i, ∃ u, A.run s u ∧ read u=some (f i) ∧ A.run u (z,g i) := by
  choose u h e using seen
  obtain ⟨z,_,p⟩ := common join (fun i => (u i).1) (fun i => A.forget (h i)) Finset.univ
  have ext (i) : ∃ b, A.run (u i) (z,b) :=
    A.lift (u i).2 (p i (Finset.mem_univ _))
  choose g q using ext
  refine ⟨z,g,?_,fun i => ⟨_,h i,e i,q i⟩⟩
  intro i j eq
  obtain ⟨v,y,r,l⟩ := live _ ((h i).trans (q i))
  refine separate i j y (sound _ _ _ _ (h i) ((q i).trans r) (e i) l) ?_
  rw [eq] at r
  exact sound _ _ _ _ (h j) ((q j).trans r) (e j) l
end Monitor

open Live.Branch.Raw.Uniform (Letters alphabet Cfg)
open Turing (ListBlank)

/-- One state and three symbols. Symbol 0 is blank. -/
def mark (d : Bool) : Letters 2 := if d then 2 else 1
def writer : Machine₂ (Letters 0) (Letters 2) where
  states := alphabet 0
  symbols := alphabet 2
  blank := 0
  delta := fun d _ _ => ⟨0,mark d,true⟩
  label := fun d _ _ => .bit d

def start : Cfg 0 2 := ⟨0,Turing.Tape.mk₁ []⟩
def written (w : List Bool) := writer.walk start w
def follows (x y : Cfg 0 2) := ∃ w, writer.walk x w=y
def stack (v : List Bool) := ListBlank.mk (v.map mark)

theorem stack_inj : Function.Injective stack := by
  intro x y e
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons b y =>
      have h := congrArg ListBlank.head e
      change (0 : Letters 2) = mark b at h
      cases b <;> exact absurd h (by decide)
  | cons a x ih =>
    cases y with
    | nil =>
      have h := congrArg ListBlank.head e
      change mark a = (0 : Letters 2) at h
      cases a <;> exact absurd h (by decide)
    | cons b y =>
      have h := congrArg ListBlank.head e
      change mark a = mark b at h
      have g : a=b := by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
      rw [g,ih (congrArg ListBlank.tail e)]

theorem tape (v w : List Bool) (x : Cfg 0 2) (h : x.Tape.left=stack v) :
    (writer.walk x w).Tape.left=stack (w.reverse++v) := by
  induction w generalizing v x with
  | nil => exact h
  | cons d w ih =>
    rw [walk,List.reverse_cons,List.append_assoc,List.singleton_append]
    apply ih
    change ListBlank.cons (mark d) x.Tape.left=_
    rw [h]; rfl

theorem recover (w u : List Bool) :
    (writer.walk (written w) u).Tape.left=stack (w++u).reverse := by
  rw [List.reverse_append]
  apply tape
  simpa only [List.append_nil,written] using tape [] w start rfl

theorem disjoint {w v : List Bool} (k : w.length=v.length)
    (y : Cfg 0 2) (i : follows (written w) y) (j : follows (written v) y) : w=v := by
  obtain ⟨l,rfl⟩ := i
  obtain ⟨r,e⟩ := j
  have h := recover v r
  rw [e,recover] at h
  have f := congrArg (List.take w.length) (List.reverse_injective (stack_inj h))
  rwa [List.take_left,k,List.take_left] at f

def digits : (n : Nat) → Fin (2^n) → List Bool
  | 0, _ => []
  | n+1, i => decide (i.val % 2 = 1) :: digits n ⟨i.val / 2,by
      have h : i.val < 2 ^ n * 2 := i.isLt.trans_eq (pow_succ 2 n)
      omega⟩

@[simp] theorem digits_length (n) (i : Fin (2^n)) : (digits n i).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [digits,ih]

theorem digits_inj (n) : Function.Injective (digits n) := by
  induction n with
  | zero => intro i j _; exact Subsingleton.elim (α:=Fin 1) i j
  | succ n ih =>
    intro i j e
    rw [digits,digits] at e
    obtain ⟨a,b⟩ := List.cons.inj e
    have d := congrArg Fin.val (ih b)
    simp only [decide_eq_decide] at a
    simp only at d
    exact Fin.ext (by omega)

variable (A : Monitor M R) (s : Term × M) (read : Term × M → Option (Cfg 0 2))

theorem common_memory (join : Confluent R)
    (live : A.Live s read) (sound : A.Sound s read follows) (n : Nat)
    (seen : ∀ w : List Bool, w.length=n → ∃ u, A.run s u ∧ read u=some (written w)) :
    ∃ z : Term, ∃ g : Fin (2^n) → M, Function.Injective g ∧
      ∀ i, ∃ u, A.run s u ∧ read u=some (written (digits n i)) ∧ A.run u (z,g i) :=
  A.distinguish s read follows join live sound (written ∘ digits n)
    (fun i => seen _ (digits_length n i))
    (fun _ _ y p q => digits_inj n (disjoint (by simp) y p q))

theorem lower_bound [Fintype M] (join : Confluent R)
    (live : A.Live s read) (sound : A.Sound s read follows) (n : Nat)
    (seen : ∀ w : List Bool, w.length=n → ∃ u, A.run s u ∧ read u=some (written w)) :
    2^n ≤ Fintype.card M := by
  obtain ⟨_,g,ig,_⟩ := common_memory A s read join live sound n seen
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g ig

theorem impossible [Fintype M] (join : Confluent R) (live : A.Live s read)
    (sound : A.Sound s read follows)
    (all : ∀ w, ∃ u, A.run s u ∧ read u=some (written w)) : False :=
  (Nat.not_le_of_lt (Nat.lt_two_pow_self (n:=Fintype.card M)))
    (lower_bound A s read join live sound _ (fun w _ => all w))

theorem unrestricted [Fintype M] (h : R=Step ∨ R=Inner)
    (live : A.Live s read) (sound : A.Sound s read follows)
    (all : ∀ w, ∃ u, A.run s u ∧ read u=some (written w)) : False := by
  apply impossible A s read _ live sound all
  rcases h with rfl|rfl
  · exact MultiwayObstruction.confluent
  · exact Inner.confluent

end DepthS.Memory
