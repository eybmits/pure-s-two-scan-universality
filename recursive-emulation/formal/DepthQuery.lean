import DepthGraph

/-! Regular questions about both the history and its output.
The path language is a finite word automaton. The test on the stored
label is an arbitrary finite tree automaton. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
variable {X : Type} {N p q n : Nat} {t u v l r a b : Term}
open TwoScans.Automata
open DirectReader (normalFold normalFold_run)
open Generation (Phase pos next_pos)
variable {I Q : Type} {P : Term → Prop}

def isLabel (P : Term → Prop) (l : Term) := ∃ z, l=badge z ∧ nf z=true ∧ P z

theorem regular_label (reg : Regular P) : Regular (isLabel P) := by
  obtain ⟨Q,sq,A,g,q⟩ := reg
  have := sq
  have both : Regular (fun t => nf t=true ∧ P t) :=
    ⟨_,inferInstance,normalFold.zip A,(fun x => x.1.2 && g x.2),
      fun t => by simp [Fold.zip_run,normalFold_run,q]⟩
  have test := regular_app (regular_app regular_leaf
    (regular_app regular_leaf (regular_app regular_leaf both))) regular_leaf
  obtain ⟨R,sr,B,h,j⟩ := test
  refine ⟨R,sr,B,h,fun t => ?_⟩
  rw [j]
  constructor
  · rintro ⟨l,r,rfl,⟨a,b,rfl,rfl,⟨u,v,rfl,rfl,⟨c,z,rfl,rfl,n,k⟩⟩⟩,rfl⟩
    exact ⟨z,rfl,n,k⟩
  · rintro ⟨z,rfl,n,k⟩
    exact ⟨_,_,rfl,⟨_,_,rfl,rfl,⟨_,_,rfl,rfl,⟨_,_,rfl,rfl,n,k⟩⟩⟩,rfl⟩

theorem label_iff (P : Term → Prop) (l r : Term) :
    (∃ e ∈ entryAt l r, P e.1) ↔ isLabel P l := by
  cases h : badgeOf l with
  | none =>
    simp [entryAt,h]
    rintro ⟨z,rfl,_,_⟩
    contradiction
  | some z =>
    rw [badgeOf_iff.mp h]
    have eq : isLabel P (badge z) ↔ nf z=true ∧ P z := by simp [isLabel,badge,pair]
    rw [eq]
    cases n : nf z <;> simp [entryAt,event,eye,show badgeOf (badge z)=some z from rfl,n]

structure DFA (I : Type) where
  read : I → Bool → I
  accept : I → Bool

variable (A : DFA I) (P : Term → Prop)

def query (N p : Nat) (i : I) (t : Term) :=
  ∃ w, A.accept (w.foldl A.read i)=true ∧ ∃ e ∈ collect N p t w, P e.1

theorem two (i : I) (j : junction N p l r=true) :
    query A P N p i (l ⋄ r) ↔
      query A P N (p+1) (A.read i false) l ∨ query A P N (p+1) (A.read i true) r := by
  have g (w) : collect N p (l ⋄ r) w = match w with
      | [] => []
      | false::v => collect N (p+1) l v
      | true::v => collect N (p+1) r v := by
    rw [collect.eq_def]; dsimp only; rw [j]; rfl
  constructor
  · rintro ⟨w,ok,e,h,k⟩
    rw [g] at h
    cases w with
    | nil => contradiction
    | cons b w =>
      cases b
      · exact .inl ⟨w,ok,e,h,k⟩
      · exact .inr ⟨w,ok,e,h,k⟩
  · rintro (⟨w,ok,e,h,k⟩|⟨w,ok,e,h,k⟩)
    · exact ⟨false::w,ok,e,by rw [g]; exact h,k⟩
    · exact ⟨true::w,ok,e,by rw [g]; exact h,k⟩

theorem each (i : I) (j : junction N p l r=false) :
    query A P N p i (l ⋄ r) ↔
      (query A P N (p+1) i l ∨ A.accept i=true ∧ isLabel P l) ∨ query A P N (p+1) i r := by
  have g (w) (e : Event) : e ∈ collect N p (l ⋄ r) w ↔
      (e ∈ collect N (p+1) l w ∨ w=[] ∧ e ∈ entryAt l r) ∨ e ∈ collect N (p+1) r w := by
    rw [collect.eq_def]; dsimp only; rw [j]
    cases w <;> simp [takeHere,or_assoc]
  rw [←label_iff P l r]
  constructor
  · rintro ⟨w,ok,e,h,k⟩
    rcases (g _ _).mp h with (left|⟨rfl,z⟩)|right
    · exact .inl (.inl ⟨w,ok,e,left,k⟩)
    · exact .inl (.inr ⟨ok,e,z,k⟩)
    · exact .inr ⟨w,ok,e,right,k⟩
  · rintro ((⟨w,ok,e,h,k⟩|⟨ok,e,h,k⟩)|⟨w,ok,e,h,k⟩)
    · exact ⟨w,ok,e,(g _ _).mpr (.inl (.inl h)),k⟩
    · exact ⟨[],ok,e,(g _ _).mpr (.inl (.inr ⟨rfl,h⟩)),k⟩
    · exact ⟨w,ok,e,(g _ _).mpr (.inr h),k⟩

end Branch
end DepthS
