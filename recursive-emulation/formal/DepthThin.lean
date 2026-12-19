import DepthLine

/-! How a local preference preserves a unique path. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
variable {X : Type} {N p q n : Nat} {t u v l r a b : Term}
variable {h : X} {d : Bool} {C D : Cut} {s₀ : Sector X} {M : Protocol N X}
open Sector Cut

def Thin : Cut → Prop
  | empty => True
  | node l r => Thin l ∧ Thin r ∧ (l=empty ∨ r=empty)

theorem thinBud : Thin bud := by simp [bud,Thin]

theorem Align.arm_empty (a : Align M (.arm h d) C 2 t) :
    deep t=false ↔ C=empty := by
  cases a with
  | fresh =>
    exact iff_of_true (by simp [Protocol.fresh,Protocol.cmd,deep,M.labNF,M.argNF,M.bodyNF]) rfl
  | done z => simp [deep,z.busy,z.nonempty]

theorem Align.arm_after (a : Align M (.arm h d) C 2 t) (m : Race N 2 t u)
    (b : Align M (.arm h d) D 2 u) : D ≠ empty := by
  unfold Ne
  rw [←b.arm_empty]
  cases a with
  | fresh =>
    rw [(commitMove M h d).2.2 _ m]
    have off : nf (M.stamp h d)=false := nf_redex ..
    simp [deep,off]
  | done z =>
    obtain ⟨_,rfl,_⟩ := m.onlyR z.busy (.inl (at_two _))
    have off : nf (M.stamp h d)=false := nf_redex ..
    simp [deep,off]

theorem eligible_left (x : Align M (.arm h false) C 2 l)
    (y : Align M (.arm h true) D 2 r)
    (thin : Thin (node C D)) : eligible N 1 l r ↔ D=empty := by
  constructor
  · rintro (off|hi|lo)
    · exact False.elim (off (tie_one _))
    · exact thin.2.2.resolve_left (by rw [←x.arm_empty,hi]; decide)
    · exact y.arm_empty.mp lo
  · exact fun g => .inr (.inr (y.arm_empty.mpr g))

theorem eligible_right (x : Align M (.arm h false) C 2 l)
    (y : Align M (.arm h true) D 2 r)
    (thin : Thin (node C D)) : eligible N 1 r l ↔ C=empty := by
  constructor
  · rintro (off|hi|lo)
    · exact False.elim (off (tie_one _))
    · exact thin.2.2.resolve_right (by rw [←y.arm_empty,hi]; decide)
    · exact x.arm_empty.mp lo
  · exact fun g => .inr (.inr (x.arm_empty.mpr g))

theorem Align.linear (ok : M.Simulates) (z : Align M s₀ C p t)
    (g : Thin C) (m : Race N p t u) :
    ∃ D, Align M s₀ D p u ∧ (Line N p t u ↔ Thin D) := by
  induction z generalizing u with
  | fresh h d =>
    have k := commitMove M h d
    rw [k.2.2 _ m]
    exact ⟨_,commitNext ok _ _,iff_of_true (forced_line k) thinBud⟩
  | done a ih =>
    obtain ⟨_,rfl,k⟩ := m.onlyR a.busy (.inl (at_two _))
    obtain ⟨_,b,c⟩ := ih g k
    refine ⟨_,.done b,?_⟩
    rw [Race.atRight k (.inl (at_two _)),c]
    simp [eligR (.inl (at_two N))]
  | split x y ih jh =>
    cases m with
    | root a _ => have := x.busy; rw [a] at this; contradiction
    | left j a =>
      obtain ⟨_,k,f⟩ := ih g.1 a
      refine ⟨_,.split k y,?_⟩
      rw [Race.atLeft a j,eligible_left x y g,f,Thin]
      simp [x.arm_after a k,g.2.1,and_comm]
    | right j a =>
      obtain ⟨_,k,f⟩ := jh g.2.1 a
      refine ⟨_,.split x k,?_⟩
      rw [Race.atRight a j,eligible_right x y g,f,Thin]
      simp [y.arm_after a k,g.1,and_comm]
  | silent f x a _ =>
    rw [f.2.2 _ m]
    exact ⟨_,a,iff_of_true (forced_line f) thinBud⟩
  | left j e a ih =>
    obtain ⟨_,rfl,k⟩ := m.onlyL a.busy j
    obtain ⟨_,b,c⟩ := ih g k
    refine ⟨_,.left j e b,?_⟩
    rw [Race.atLeft k (relax j),c]
    simp [eligL j]
  | right j e f a ih =>
    obtain ⟨_,rfl,k⟩ := m.onlyR a.busy j
    obtain ⟨_,b,c⟩ := ih g k
    refine ⟨_,.right j e f b,?_⟩
    rw [Race.atRight k (allowR j),c]
    simp [eligR j]
  | shift j _ ih =>
    obtain ⟨_,b,c⟩ := ih g (m.phase j.symm)
    exact ⟨_,.shift j b,⟨fun a => c.mp (a.phase j.symm),fun a => (c.mpr a).phase j⟩⟩

end Branch
end DepthS
