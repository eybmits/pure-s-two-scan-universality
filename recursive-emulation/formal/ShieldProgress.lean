import ShieldAll
namespace Shield
open TwoScans TwoScans.Term TwoScans.Frames DirectS
open MultiwayObstruction (Reach)
open DirectMemory MultiwayFork
local infixl:70 " ⋄ " => Term.app
open MultiwayProduct (SetOfWords History)
open DirectMemory.Compiled (Key marker resultTag directory address)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
open MultiwayPermissions (rootAnd empty_node left_node right_node)
variable {tags : Tags Q Γ} {δ : Choices Q Γ} {blank : Γ} {x y : Tape Q Γ} {t u : Term}
open MultiwayProduct (PrefixClosed)

open MultiwayObstruction (develop)
open MultiwayChain (full full_cofinal develop_mono)

theorem Dark.can_step (h : Dark t) : ∃ v, Step t v := by
  by_contra z
  exact cool ((nf_iff_normal _).mpr (fun v st => z ⟨v,st⟩)) h

theorem infinite_left (h : Dark t) : ∃ p : Nat → Term, p 0 = t ∧ ∀ i, Step (p i) (p (i+1)) := by
  let next : {d : Term // Dark d} → {d : Term // Dark d} :=
    fun d => ⟨d.2.can_step.choose,d.2.after d.2.can_step.choose_spec⟩
  let path : Nat → {d : Term // Dark d} := Nat.rec ⟨t,h⟩ (fun _ a => next a)
  exact ⟨fun i => (path i).1,rfl,fun i => (path i).2.can_step.choose_spec⟩

theorem along {p : Nat → Term} (st : ∀ i, Step (p i) (p (i+1))) (n) : Reach (p 0) (p n) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact ih.tail (st n)

/-- An actual infinite sequence of individual contractions, even on a live machine. -/
theorem starvation (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (x : Tape Q Γ) :
    ∃ p : Nat → Term, p 0 = input tags δ blank x ∧ (∀ i, Step (p i) (p (i+1))) ∧
      (∀ i, report tags (p i) = if i < 2 then ∅ else {[]}) := by
  let h := Heap.initial x
  let e := book tags δ blank
  let m := cellG (e.enc h.opposite)
  let a := (s ⋄ cap ⋄ m) ⋄ e.ctx h
  obtain ⟨q,hq,sq⟩ := infinite_left (hot_cap (e.ctx h))
  let p : Nat → Term := fun i => match i with
    | 0 => input tags δ blank x
    | 1 => a
    | j+2 => q j ⋄ e.next h
  refine ⟨p,rfl,?_,?_⟩
  · intro i
    match i with
    | 0 => exact Step.root .. 
    | 1 =>
      change Step a (q 0 ⋄ e.next h)
      rw [hq]
      exact Step.root .. 
    | j+2 => exact Step.left _ (sq j)
  · intro i
    match i with
    | 0 => exact node_blank tags δ blank h
    | 1 => exact congrArg Snapshot.words (quiet tags cp a (cold_pair _ _ _))
    | j+2 =>
      have path := along sq j
      rw [hq] at path
      have emit := seeKey e.tags (r:=e.next h) ((hot_cap _).future path) (e.key_read h path)
      have silent := (e.seek h (Heap.represents_initial x).2.1).src
      rw [silent] at emit
      rw [ite_eq_right (by omega : ¬ j+2 < 2)]
      exact congrArg Snapshot.words emit

/-- Sufficient scheduling condition. A path periodically catches up with the
complete development of each visited snapshot. This is stronger than merely
requiring infinitely many contractions. -/
def DevelopmentFair (p : Nat → Term) :=
  ∀ i, ∃ j, i ≤ j ∧ Reach (develop (p i)) (p j)

theorem catch_up {p : Nat → Term} (fair : DevelopmentFair p) (n) :
    ∃ i, Reach (full (p 0) n) (p i) := by
  induction n with
  | zero => exact ⟨0,.refl⟩
  | succ n ih =>
    obtain ⟨i,h⟩ := ih
    obtain ⟨j,_,r⟩ := fair i
    exact ⟨j,(develop_mono h).trans r⟩

theorem fair_progress {p : Nat → Term} (start : p 0 = input tags δ blank x)
    (step : ∀ i, Reach (p i) (p (i+1))) (fair : DevelopmentFair p) {w} (ok : Legal δ blank x w) :
    ∃ n, ∀ j ≥ n, w ∈ report tags (p j) := by
  obtain ⟨z,hz,hw⟩ := occurs tags ok
  have pz : Reach (p 0) z := start.symm ▸ hz
  obtain ⟨m,reach⟩ := full_cofinal pz
  obtain ⟨i,r⟩ := catch_up fair m
  refine ⟨i,?_⟩
  intro j ij
  have toJ : Reach (p i) (p j) := by
    induction ij with
    | refl => exact .refl
    | step _ ih => exact ih.trans (step _)
  exact persist hz ((reach.trans r).trans toJ) hw

theorem canonical_progress (tags : Tags Q Γ) {w} (ok : Legal δ blank x w) :
    ∃ n, ∀ j ≥ n, w ∈ report tags (full (input tags δ blank x) j) := by
  apply fair_progress (p:=full (input tags δ blank x)) rfl _ _ ok
  · exact fun i => MultiwayChain.develops (Nat.le_succ i)
  · exact fun i => ⟨i+1,Nat.le_succ i,.refl⟩

end Shield
