import DepthLiveness

/-! Any prescribed infinite bit stream can be followed exactly. There
is no requirement that an application of this theorem know its future
answers. At each visible tip just the next requested bit is needed. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
variable {X : Type} {N p q n : Nat} {t u v l r a b : Term}
variable {h : X} {d : Bool} {C D : Cut} {s₀ : Sector X} {M : Protocol N X}
open Sector Cut
variable {f : X → Bool → Nat}

def Cut.height : Cut → Nat
  | empty => 0
  | node l r => max (height l) (height r) + 1

theorem Cut.depth (C : Cut) (w : List Bool) (x : C.contains w=true) : w.length < C.height := by
  induction C generalizing w with
  | empty => simp [contains] at x
  | node l r ih jh =>
    cases w with
    | nil => simp [height]
    | cons b w =>
      rw [List.length_cons,height]
      cases b
      · have := ih w x; omega
      · have := jh w x; omega

theorem Cut.vacancy (C : Cut) (start : C ≠ empty) (β : Nat → Bool) :
    ∃ n, C.contains (stem β n)=true ∧ C.contains (stem β (n+1))=false := by
  by_contra opposite
  have all (n) : C.contains (stem β n)=true := by
    induction n with
    | zero =>
      cases C with
      | empty => contradiction
      | node => rfl
    | succ n ih =>
      cases e : C.contains (stem β (n+1))
      · exact False.elim (opposite ⟨_,ih,e⟩)
      · rfl
  have h := C.depth _ (all C.height)
  rw [stem_length] at h; omega

def Tracks (N : Nat) (β : Nat → Bool) (t : Term) :=
  ∀ w, visible N t w=true → w=stem β w.length

variable {β : Nat → Bool}

theorem Tracks.bud (z : Align M (.root h) Cut.bud 0 t) (β) : Tracks N β t := by
  intro w x
  rw [z.visible_iff] at x
  cases w with
  | nil => rfl
  | cons b w => simp [Cut.bud,Cut.contains] at x

theorem Align.continue (ok : M.Simulates) (z : Align M (.root h) C 0 t)
    (a : Tracks N β t) : ∃ u, Race N 0 t u ∧ Tracks N β u := by
  obtain ⟨n,parent,next⟩ := Cut.vacancy C z.nonempty β
  rw [stem] at next
  obtain ⟨u,path,g,_⟩ := z.one ok (stem β n) (β n)
    ((z.visible_iff _).trans parent) ((z.visible_iff _).trans next)
  cases path with
  | last _ step =>
    refine ⟨_,step,fun w hit => ?_⟩
    rw [g, Bool.or_eq_true,decide_eq_true_eq] at hit
    rcases hit with rfl|e
    · change stem β (n+1)=stem β (stem β (n+1)).length
      rw [stem_length]
    · exact a w e
  | @more _ v _ _ step tail =>
    have k : Align M (.root h) C 0 v := by
      cases tail with
      | last j _ | more j _ _ => exact j
    exact ⟨_,step,fun w x => a w (by rw [z.visible_iff,←k.visible_iff]; exact x)⟩

theorem path_of_serial {T : Type} {x : T} (R : T → T → Prop) (P : T → Prop)
    (base : P x) (serial : ∀ t, P t → ∃ u, R t u ∧ P u) :
    ∃ r : Nat → T, r 0=x ∧ (∀ i, R (r i) (r (i+1))) ∧ ∀ i, P (r i) := by
  let next (t : {x // P x}) := Classical.choose (serial t.val t.property)
  have spec (t : {x // P x}) : R t.val (next t) ∧ P (next t) :=
    Classical.choose_spec (serial t.val t.property)
  let step (t : {x // P x}) : {x // P x} := ⟨next t,(spec t).2⟩
  let chain (i : Nat) := step^[i] ⟨x,base⟩
  refine ⟨fun i => (chain i).val,rfl,?_,fun i => (chain i).property⟩
  intro i
  dsimp only
  rw [show chain (i+1)=step (chain i) from Function.iterate_succ_apply' ..]
  exact (spec (chain i)).1

theorem Align.stream (ok : M.Simulates) (z : Align M (.root h) bud 0 t) (β) :
    ∃ r, Run N t r ∧ ∀ w, seen N r w ↔ w=stem β w.length := by
  let P (u : Term) := Reach N 0 t u ∧ Tracks N β u
  have base : P t := ⟨.refl, Tracks.bud z β⟩
  have serial (v) (g : P v) : ∃ u, Race N 0 v u ∧ P u := by
    obtain ⟨_,a,_⟩ := z.path ok g.1
    obtain ⟨u,s,k⟩ := a.continue ok g.2
    exact ⟨u,s,g.1.tail s,k⟩
  obtain ⟨r,x,steps,fair⟩ := path_of_serial (Race N 0) P base serial
  have run : Run N t r := ⟨x,steps⟩
  refine ⟨r,run,fun w => ?_⟩
  have exact0 (v) : seen N r v → v=stem β v.length :=
    fun ⟨i,g⟩ => (fair i).2 v g
  refine ⟨exact0 w,fun eq => ?_⟩
  obtain ⟨σ,b⟩ := z.infinite ok run
  have a := exact0 _ (b w.length)
  rw [stem_length] at a
  exact (a.trans eq.symm) ▸ (b w.length)

end Branch
end DepthS
