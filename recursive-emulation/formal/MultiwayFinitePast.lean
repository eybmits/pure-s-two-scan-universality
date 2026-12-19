import Frames
import Mathlib.Logic.Relation

/-! Decidable reachability of one *specified finite ground S term* in the full,
unrestricted single-contraction reduction graph. Leaf count never decreases,
so the ancestors of a target come from a computably bounded finite boundedTerms.
A vertex-elimination recurrence admits cycles and includes the zero-step path. -/

namespace MultiwayFinitePast
open TwoScans TwoScans.Term TwoScans.Frames Relation

def successors : Term → List Term
  | .s => []
  | .app a b => (root a b).toList ++
      (successors a).map (fun u => app u b) ++ (successors b).map (app a)

theorem step_mem {a b : Term} (edge : Step a b) : b ∈ successors a := by
  induction edge with
  | root x y z => simp [successors,root]
  | left r edge ih => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩))
  | right l edge ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

theorem mem_step (a b : Term) (member : b ∈ successors a) : Step a b := by
  induction a generalizing b with
  | s => contradiction
  | app f v lf lv =>
    simp only [successors,List.mem_append,List.mem_map] at member
    rcases member with ((top | ⟨u,edge,rfl⟩) | ⟨u,edge,rfl⟩)
    · exact root_sound (by simpa using top)
    · exact .left _ (lf u edge)
    · exact .right _ (lv u edge)

def boundedTerms : Nat → List Term
  | 0 => []
  | n+1 => let old := boundedTerms n
           s :: old.flatMap fun a => ((old.filter fun b => size a + size b ≤ n+1).map (app a))

theorem mem_boundedTerms (n : Nat) (t : Term) : t ∈ boundedTerms n ↔ size t ≤ n := by
  induction n generalizing t with
  | zero => simp only [boundedTerms,List.not_mem_nil,false_iff]; have h := sizePos t; omega
  | succ n ih =>
    cases t with
    | s => simp [boundedTerms,size]
    | app a b =>
      have amin := sizePos a
      have bmin := sizePos b
      simp only [boundedTerms,List.mem_cons,reduceCtorEq,false_or,List.mem_flatMap,
        List.mem_map,List.mem_filter,decide_eq_true_eq,Term.app.injEq,size]
      constructor
      · rintro ⟨u,hu,v,⟨hv,cap⟩,rfl,rfl⟩; exact cap
      · intro cap; exact ⟨a,(ih a).mpr (by omega),b,⟨(ih b).mpr (by omega),cap⟩,rfl,rfl⟩

/-- Allowed interior vertices are in ls. Starting and ending vertices never
need to be tested for membership. Repeated visits to a split vertex can be
removed, which makes this recurrence terminate on finite graphs with cycles. -/
def via : List Term → Term → Term → Bool
  | [], x, y => decide (x = y) || (successors x).contains y
  | k::ks, x, y => via ks x y || (via ks x k && via ks k y)

theorem via_refl (ls : List Term) (a : Term) : via ls a a = true := by
  induction ls with
  | nil => simp [via]
  | cons k ks ih => simp [via,ih]

theorem via_edge (ls : List Term) {a b : Term} (edge : Step a b) : via ls a b = true := by
  induction ls with
  | nil => simp [via,step_mem edge]
  | cons k ks ih => simp [via,ih]

theorem via_join (ls : List Term) {a b c : Term} (middle : b ∈ ls)
    (ab : via ls a b = true) (bc : via ls b c = true) : via ls a c = true := by
  induction ls generalizing a b c with
  | nil => contradiction
  | cons k ks ih =>
    simp only [via,Bool.or_eq_true,Bool.and_eq_true] at ab bc ⊢
    rcases List.mem_cons.mp middle with rfl | smaller
    · right
      exact ⟨ab.elim id (·.1),bc.elim id (·.2)⟩
    · rcases ab with ab | ⟨ak,kb⟩ <;> rcases bc with bc | ⟨bk,kc⟩
      · exact Or.inl (ih smaller ab bc)
      · exact Or.inr ⟨ih smaller ab bk,kc⟩
      · exact Or.inr ⟨ak,ih smaller kb bc⟩
      · exact Or.inr ⟨ak,kc⟩

theorem via_sound (ls : List Term) {a b : Term} (answer : via ls a b = true) :
    ReflTransGen Step a b := by
  induction ls generalizing a b with
  | nil =>
    simp only [via,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at answer
    rcases answer with rfl | edge
    · exact .refl
    · exact .single (mem_step a b edge)
  | cons k ks ih =>
    simp only [via,Bool.or_eq_true,Bool.and_eq_true] at answer
    rcases answer with same | ⟨left,right⟩
    · exact ih same
    · exact (ih left).trans (ih right)

theorem via_complete (n : Nat) {a b : Term} (path : ReflTransGen Step a b) (cap : size b ≤ n) :
    via (boundedTerms n) a b = true := by
  induction path with
  | refl => exact via_refl _ _
  | @tail mid last route edge ih =>
    have midcap := Nat.le_trans (sizeStep edge) cap
    exact via_join _ ((mem_boundedTerms n mid).mpr midcap) (ih midcap) (via_edge _ edge)

def reachable (a b : Term) : Bool := via (boundedTerms (size b)) a b

theorem reachable_iff (a b : Term) : reachable a b = true ↔ ReflTransGen Step a b :=
  ⟨via_sound _,fun path => via_complete (size b) path (Nat.le_refl _)⟩

/-- The entire finite set of raw ancestors of a given ground term is computable.
This applies to arbitrary finite snapshots, without assumptions on term shape. -/
def ancestors (target : Term) := (boundedTerms (size target)).filter (fun a => reachable a target)

theorem size_reachable {a b : Term} (p : ReflTransGen Step a b) : size a ≤ size b := by
  induction p with
  | refl => exact Nat.le_refl _
  | tail _ one ih => exact Nat.le_trans ih (sizeStep one)

theorem ancestors_exact (a b : Term) : a ∈ ancestors b ↔ ReflTransGen Step a b := by
  simp only [ancestors,List.mem_filter,mem_boundedTerms,reachable_iff]
  exact ⟨And.right, fun path => ⟨size_reachable path,path⟩⟩

end MultiwayFinitePast
#print axioms MultiwayFinitePast.reachable_iff
#print axioms MultiwayFinitePast.ancestors_exact
