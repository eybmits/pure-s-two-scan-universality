import MultiwayExhibit
import MultiwayFinitePast
import Mathlib.Data.Fintype.Card

/-! A finite cutoff on searching for a physical macro occurrence in a
potential ancestor of a target with a given S-leaf budget. -/
namespace MultiwayFuel
open TwoScans TwoScans.Term TwoScans.Frames DirectMemory DirectMemory.Encoding
open MultiwayCuts MultiwayExhibit MultiwayFinitePast

theorem rounds_reach (t : Term) (n : Nat) : Reach t (rounds n t) := by
  have lift {a b : Term} {xs} (path : SerialTableau.Path a xs b) : Reach a b := by
    induction path with
    | nil => exact .refl
    | cons step _ ih => exact (Relation.ReflTransGen.single (SerialReadout.one_is_step step)).trans ih
  exact lift (SerialReadout.prefix_path _ _)

theorem rounds_size {i j : Nat} (t : Term) (le : i ≤ j) : size (rounds i t) ≤ size (rounds j t) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [rounds_add]
  exact size_reachable (rounds_reach _ k)

theorem snapshot_eq {u t : Term} (h : Native t u) : (place h).fill u = rounds (Nat.find (present h)) t := by
  let n := Nat.find (present h)
  let w := (locate u (rounds n t)).get (Nat.find_spec (present h))
  have hw : locate u (rounds n t) = some w := (Option.some_get _).symm
  unfold locate at hw
  have eq : w.1=u := of_decide_eq_true (List.find?_some (p:=fun row : Term × Context => decide (row.1=u)) hw)
  change w.2.fill u = _
  exact (congrArg w.2.fill eq.symm).trans (entries_fill (List.mem_of_find?_eq_some hw))

def fuel (B : Nat) := (boundedTerms B).length

theorem search_cap {u t : Term} (h : Native t u) (B : Nat) (cap : size ((place h).fill u) ≤ B) :
    Nat.find (present h) < fuel B := by
  let n := Nat.find (present h)
  have good : (locate u (rounds n t)).isSome = true := Nat.find_spec (present h)
  have unique {i j : Nat} (lt : i<j) (le : j≤n) : rounds i t ≠ rounds j t := by
    intro eq
    let rest := n-j
    have jj : j+rest=n := by dsimp [rest]; omega
    have earlier : i+rest<n := by dsimp [rest]; omega
    have ev : rounds (i+rest) t = rounds n t := by
      rw [←jj,rounds_add,rounds_add,eq]
    have found : (locate u (rounds (i+rest) t)).isSome = true := by rw [ev]; exact good
    exact Nat.find_min (present h) earlier found
  let s := (boundedTerms B).toFinset
  let map (i : Fin (n+1)) : s :=
    ⟨rounds i t,by
      have hcap := (rounds_size t (show i.val≤n by omega)).trans
        (show size (rounds n t) ≤ B by simpa [snapshot_eq h] using cap)
      exact List.mem_toFinset.mpr ((mem_boundedTerms B _).mpr hcap)⟩
  have inj : Function.Injective map := by
    intro a b eq
    have same : rounds a t = rounds b t := congrArg Subtype.val eq
    apply Fin.ext
    rcases lt_trichotomy a.val b.val with lt|ss|gt
    · exact False.elim (unique lt (by omega) same)
    · exact ss
    · exact False.elim (unique gt (by omega) same.symm)
  have bound := Fintype.card_le_of_injective map inj
  simp only [Fintype.card_fin,Fintype.card_coe] at bound
  have total := (boundedTerms B).toFinset_card_le
  change n < (boundedTerms B).length
  change n+1 ≤ (boundedTerms B).toFinset.card at bound
  omega

/-- The budget counts actual deterministic parallel rounds; comparisons
within a round and the search for an address are structural. -/
def seek (u : Term) : Nat → Term → Option Context
  | 0,_ => none
  | k+1,t => match locate u t with
    | some w => some w.2
    | none => seek u k (pi t)

theorem seek_first {u : Term} (n : Nat) (t : Term) {row : Term × Context}
    (earlier : ∀ j<n, locate u (rounds j t) = none)
    (found : locate u (rounds n t) = some row) {k : Nat} (limit : n<k) :
    seek u k t = some row.2 := by
  induction n generalizing t k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => simp [seek,show locate u t = some row from found]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [seek,show locate u t = none from earlier 0 (by omega)]
      exact ih (pi t) (fun j hj => earlier (j+1) (by omega)) found (by omega)

theorem seek_agrees {u t : Term} (h : Native t u) (B : Nat) (cap : size ((place h).fill u) ≤ B) :
    seek u (fuel B) t = some (place h) := by
  let n := Nat.find (present h)
  let row := (locate u (rounds n t)).get (Nat.find_spec (present h))
  have found : locate u (rounds n t) = some row := (Option.some_get _).symm
  apply seek_first n t (row:=row) _ found (search_cap h B cap)
  intro j hj
  have tooEarly := Nat.find_min (present h) hj
  cases hv : locate u (rounds j t) with
  | none => rfl
  | some v => exact False.elim (tooEarly (by simp [hv]))

open MultiwayFork DirectS
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

theorem inner_size (c : Context) (t : Term) : size t ≤ size (c.fill t) := by
  induction c with
  | hole => rfl
  | left _ r ih => change _ ≤ _ + size r; omega
  | right l _ ih => change _ ≤ size l + _; omega

def gate (B : Nat) (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (r : Result Q Γ) (b : Bool) :=
  let e := compiled tags δ blank
  let H := contextArg e r.heap
  let G := (Compiled.encoding tags (δ b) blank).table
  match Heap.machineStep (δ b) blank r.heap with
  | none => false
  | some h => (seek (e.table.app H) (fuel B) (e.checkpoint r.heap)).isSome &&
              (seek (e.checkpoint h) (fuel B) (G.app H)).isSome

theorem gate_passes (B : Nat) (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (r : Result Q Γ)
    (b : Bool) {s : Result Q Γ} (step : advance tags δ blank r b = some s)
    (bound : size (raw (compiled tags δ blank) s) ≤ B) : gate B tags δ blank r b = true := by
  let e := compiled tags δ blank
  let H := contextArg e r.heap
  let G := fun bit => (Compiled.encoding tags (δ bit) blank).table
  obtain ⟨n,p,_,track⟩ := fork_call e r.heap r.represents.2.1
  have toFork : Native (e.checkpoint r.heap) (e.table.app H) := ⟨n,p,track⟩
  unfold advance at step
  split at step
  next h t mv tv =>
    cases step
    let afterFork := child tags δ blank b r.heap h r.represents.2.1 mv
    let final := e.checkpoint h
    let piece := (place afterFork).fill final
    let side := if b then Context.right ((G false).app H) (place afterFork)
                else Context.left (place afterFork) ((G true).app H)
    change size ((join r.outer (join (place toFork) side)).fill final) ≤ B at bound
    rw [join_fill,join_fill] at bound
    have capPart := (inner_size r.outer _).trans bound
    have capSide := (inner_size (place toFork) _).trans capPart
    have edge : Reach (e.table.app H) (((G false).app H).app ((G true).app H)) :=
      Relation.ReflTransGen.single (Step.root ..)
    have branch : Reach (((G false).app H).app ((G true).app H)) (side.fill final) := by
      cases b with
      | false => exact pair_reach (place_correct afterFork) .refl
      | true => exact pair_reach .refl (place_correct afterFork)
    have capPre := (size_reachable ((place toFork).lift (edge.trans branch))).trans capPart
    have capEnd : size piece ≤ B := by
      cases b <;> simp only [side, Bool.false_eq_true, ↓reduceIte,Context.fill,size] at capSide <;>
        dsimp [piece] <;> omega
    simp only [gate,mv]
    rw [seek_agrees toFork B capPre,seek_agrees afterFork B capEnd]
    rfl
  next => contradiction

/-- Check the two finite orbit searches *before* evaluating advance. If this
guard passes, any Nat.find re-run inside advance takes at most fuel B trials.
Size checks also exclude prefixes that have already left the target's finite
ancestor region. -/
def followBounded (B : Nat) (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ)
    (r : Result Q Γ) : List Bool → Option (Result Q Γ)
  | [] => if size (raw (compiled tags δ blank) r) ≤ B then some r else none
  | b::bs => if gate B tags δ blank r b then
      (advance tags δ blank r b).bind (fun s => followBounded B tags δ blank s bs)
    else none

theorem bounded_correct (B : Nat) (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ)
    (r : Result Q Γ) (w : List Bool) (s : Result Q Γ) :
    followBounded B tags δ blank r w = some s ↔
      follow tags δ blank r w = some s ∧ size (raw (compiled tags δ blank) s) ≤ B := by
  induction w generalizing r with
  | nil =>
    simp only [followBounded,follow,Option.some.injEq]
    split
    · constructor
      · intro eq; cases eq; exact ⟨rfl,by assumption⟩
      · rintro ⟨rfl,_⟩; rfl
    · constructor
      · intro eq; contradiction
      · rintro ⟨rfl,h⟩; contradiction
  | cons b bs ih =>
    constructor
    · intro good
      unfold followBounded at good
      split at good
      next =>
        obtain ⟨mid,mv,target⟩ := Option.bind_eq_some_iff.mp good
        obtain ⟨ok,cap⟩ := (ih mid).mp target
        exact ⟨Option.bind_eq_some_iff.mpr ⟨mid,mv,ok⟩,cap⟩
      next => contradiction
    · rintro ⟨old,cap⟩
      obtain ⟨mid,mv,tail⟩ := Option.bind_eq_some_iff.mp old
      have midcap := (size_reachable (follow_movement tags δ blank bs tail).1).trans cap
      simp only [followBounded,gate_passes B tags δ blank r b mv midcap,↓reduceIte]
      exact Option.bind_eq_some_iff.mpr ⟨mid,mv,(ih mid).mpr ⟨tail,cap⟩⟩

def witnessAtMost (B : Nat) (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ)
    (x : Tape Q Γ) (w : List Bool) :=
  (followBounded B tags δ blank (MultiwayExhibit.root x) w).map (raw (compiled tags δ blank))

theorem witnessAtMost_spec (B : Nat) (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ)
    (x : Tape Q Γ) (w : List Bool) (t : Term) :
    witnessAtMost B tags δ blank x w = some t ↔ witness tags δ blank x w = some t ∧ size t ≤ B := by
  constructor
  · intro found
    obtain ⟨s,ok,rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨h,cap⟩ := (bounded_correct B tags δ blank _ w s).mp ok
    exact ⟨Option.map_eq_some_iff.mpr ⟨s,h,rfl⟩,cap⟩
  · rintro ⟨h,cap⟩
    obtain ⟨s,ok,rfl⟩ := Option.map_eq_some_iff.mp h
    exact Option.map_eq_some_iff.mpr ⟨s,(bounded_correct B tags δ blank _ w s).mpr ⟨ok,cap⟩,rfl⟩

theorem seek_implies_bound {u t : Term} (h : Native t u) {k : Nat} {c : Context}
    (out : seek u k t = some c) : Nat.find (present h) < k := by
  suffices good : ∀ k t c, seek u k t = some c → ∃ j<k, (locate u (rounds j t)).isSome = true by
    obtain ⟨j,lt,ok⟩ := good k t c out
    exact Nat.lt_of_le_of_lt (Nat.find_min' (present h) ok) lt
  intro k
  induction k with
  | zero => intro t c h; cases h
  | succ k ih =>
    intro t c h
    unfold seek at h
    split at h
    next w eq => exact ⟨0,by omega,by simp [rounds,eq]⟩
    next eq =>
      obtain ⟨j,lt,hj⟩ := ih (pi t) c h
      exact ⟨j+1,by omega,hj⟩

end MultiwayFuel
#print axioms MultiwayFuel.search_cap
#print axioms MultiwayFuel.seek_agrees
#print axioms MultiwayFuel.witnessAtMost_spec
#print axioms MultiwayFuel.seek_implies_bound
