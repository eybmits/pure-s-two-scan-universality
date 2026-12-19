import DepthStream
import DepthAny
import Mathlib.Data.Nat.Find

/-! Exact infinite observations. A collection of histories is the
union of a run's observations precisely when it is prefix-closed and
has unbounded length. One possible realization always chooses a shortest
missing word. This policy witnesses existence only. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
variable {X : Type} {N p q n : Nat} {t u v l r a b : Term}
variable {h : X} {d : Bool} {C D : Cut} {s₀ : Sector X} {M : Protocol N X}
open Sector Cut
variable {f : X → Bool → Nat}

structure InfiniteTree (P : List Bool → Prop) : Prop where
  closed : ∀ w v, P (w++v) → P w
  unbounded : ∀ n, ∃ w, n ≤ List.length w ∧ P w

structure Level (P : List Bool → Prop) (N : Nat) (t : Term) : Prop where
  good : ∀ w, visible N t w=true → P w
  earlier : ∀ w, visible N t w=true → ∀ v, P v → List.length v < w.length → visible N t v=true

variable {P : List Bool → Prop}

theorem InfiniteTree.initial (T : InfiniteTree P) (z : Align M (.root h) bud 0 t) :
    Level P N t := by
  obtain ⟨v,_,x⟩ := T.unbounded 0
  have empty : P [] := T.closed [] v x
  have just (w) (k : visible N t w=true) : w=[] := by
    rw [z.visible_iff] at k
    cases w <;> simp [Cut.bud,Cut.contains] at *
  refine ⟨fun w g => (just w g).symm ▸ empty,?_⟩
  intro w g v _ len
  rw [just w g] at len; simp at len

theorem Level.replace (z : Level P N t) (e : ∀ w, visible N u w=visible N t w) : Level P N u :=
  ⟨fun w k => z.good w ((e w).symm.trans k),fun w k v x j =>
    (e v).trans (z.earlier w ((e w).symm.trans k) v x j)⟩

theorem InfiniteTree.move (T : InfiniteTree P) (ok : M.Simulates)
    (z : Align M (.root h) C 0 t) (s : Level P N t) :
    ∃ u, Race N 0 t u ∧ Level P N u := by
  classical
  let missing (n : Nat) := ∃ w, List.length w=n ∧ P w ∧ visible N t w=false
  have large : ∃ n, missing n := by
    obtain ⟨w,le,k⟩ := T.unbounded C.height
    refine ⟨_,w,rfl,k,?_⟩
    rw [z.visible_iff]
    cases a : C.contains w
    · rfl
    · have := C.depth w a; omega
  obtain ⟨w,len,pw,absent⟩ := Nat.find_spec large
  have earlier (v) (x : P v) (lt : List.length v < w.length) : visible N t v=true := by
    cases a : visible N t v
    · have := Nat.find_min' large (show missing v.length from ⟨v,rfl,x,a⟩)
      omega
    · rfl
  have ne : w ≠ [] := by rintro rfl; contradiction
  obtain ⟨a,d,rfl⟩ := snoc w ne
  have parent := earlier a (T.closed a [d] pw) (by simp)
  obtain ⟨u,path,g,_⟩ := z.one ok a d parent absent
  cases path with
  | last _ step =>
    refine ⟨_,step,?_,?_⟩
    · intro v x
      rw [g, Bool.or_eq_true,decide_eq_true_eq] at x
      rcases x with rfl|e
      · exact pw
      · exact s.good v e
    · intro w x v y j
      rw [g,Bool.or_eq_true,decide_eq_true_eq] at x
      rw [g,Bool.or_eq_true]
      right
      rcases x with rfl|e
      · exact earlier v y j
      · exact s.earlier w e v y j
  | @more _ v _ _ step tail =>
    have k : Align M (.root h) C 0 v := by
      cases tail with
      | last j _ | more j _ _ => exact j
    exact ⟨_,step,s.replace (fun w => (k.visible_iff w).trans (z.visible_iff w).symm)⟩

theorem Align.realize (ok : M.Simulates) (z : Align M (.root h) bud 0 t)
    (P : List Bool → Prop) :
    (∃ r, Run N t r ∧ ∀ w, seen N r w ↔ P w) ↔ InfiniteTree P := by
  constructor
  · rintro ⟨r,path,g⟩
    constructor
    · intro w v eq
      obtain ⟨i,e⟩ := (g _).mpr eq
      obtain ⟨_,a,_⟩ := z.path ok (path.prefix i)
      rw [a.visible_iff] at e
      exact (g _).mp ⟨_,(a.visible_iff w).trans (Cut.prefix _ _ _ e)⟩
    · intro n
      obtain ⟨β,a⟩ := z.infinite ok path
      exact ⟨_,(stem_length β n).symm.le,(g _).mp (a n)⟩
  · intro T
    let W (u : Term) := Reach N 0 t u ∧ Level P N u
    have base : W t := ⟨.refl,T.initial z⟩
    have serial (v) (g : W v) : ∃ u, Race N 0 v u ∧ W u := by
      obtain ⟨_,a,_⟩ := z.path ok g.1
      obtain ⟨u,s,k⟩ := T.move ok a g.2
      exact ⟨_,s,g.1.tail s,k⟩
    obtain ⟨r,x,steps,levels⟩ := path_of_serial (Race N 0) W base serial
    have run : Run N t r := ⟨x,steps⟩
    refine ⟨r,run,fun w => ⟨fun ⟨i,g⟩ => (levels i).2.good w g,fun pw => ?_⟩⟩
    obtain ⟨β,f⟩ := z.infinite ok run
    obtain ⟨i,k⟩ := f (w.length+1)
    exact ⟨i,(levels i).2.earlier _ k w pw (by simp)⟩

end Branch
end DepthS
