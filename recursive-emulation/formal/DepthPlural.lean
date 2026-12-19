import DepthTwinsRun

/-! Any finite enlargement of a visible cut can be realized from
the current term itself. There is no choice of representatives. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
variable {X : Type} {N p q n : Nat} {t u v l r a b : Term}
variable {h : X} {d : Bool} {C D : Cut} {s₀ : Sector X} {M : Protocol N X}
open Sector Cut

namespace Cut

def Includes (C D : Cut) := ∀ w, C.contains w=true → D.contains w=true

abbrev Grows := Relation.ReflTransGen grow

theorem graft_left (r : Cut) (h : Grows C D) : Grows (node C r) (node D r) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨_,m⟩ := e
    exact ih.tail ⟨_,.left m⟩

theorem graft_right (l : Cut) (h : Grows C D) : Grows (node l C) (node l D) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨_,m⟩ := e
    exact ih.tail ⟨_,.right m⟩

theorem empty_includes (D) : Includes empty D := by
  intro w g; simp [contains] at g

theorem grows_iff : Grows C D ↔ Includes C D := by
  constructor
  · intro g
    induction g with
    | refl => exact fun _ a => a
    | tail _ e ih =>
      obtain ⟨w,m⟩ := e
      exact fun v a => by rw [m.exact v,ih v a,Bool.or_true]
  · intro g
    induction D generalizing C with
    | empty => cases C with
      | empty => exact .refl
      | node => have := g [] rfl; contradiction
    | node l r ih jh =>
      cases C with
      | empty =>
        have a : Grows empty bud := .single ⟨_,.here⟩
        exact a.trans ((graft_left empty (ih (empty_includes _))).trans
          (graft_right l (jh (empty_includes _))))
      | node l₀ r₀ =>
        have i : Includes l₀ l := fun w a => g (false::w) a
        have j : Includes r₀ r := fun w a => g (true::w) a
        exact (graft_left r₀ (ih i)).trans (graft_right l (jh j))

theorem initial_le (ne : D ≠ empty) : Includes bud D := by
  cases D with
  | empty => contradiction
  | node l r =>
    rintro (_|⟨b,w⟩) g
    · rfl
    · cases b <;> simp [bud,contains] at g

end Cut

/-- Each cut query is a function of the S term alone. -/
def shows (N : Nat) (t : Term) (C : Cut) := ∀ w, visible N t w = C.contains w

theorem shows.unique (a : shows N t C) (b : shows N t D) : C=D :=
  Cut.ext (fun w => (a w).symm.trans (b w))

theorem Align.exact (z : Align M (.root h) C 0 t) (ok : M.Simulates) (D) :
    (∃ u, Reach N 0 t u ∧ shows N u D) ↔ Includes C D := by
  constructor
  · rintro ⟨u,path,read⟩
    obtain ⟨E,k,g⟩ := z.path ok path
    have e : D=E := read.unique k.visible_iff
    exact e.symm ▸ grows_iff.mp g
  · intro incl
    obtain ⟨u,path,k⟩ := z.extend ok (grows_iff.mpr incl)
    exact ⟨_,path,k.visible_iff⟩

theorem Align.step (z : Align M (.root h) C 0 t) (ok : M.Simulates)
    (m : Race N 0 t u) :
    shows N u C ∨ ∃ D w d, C.contains w=true ∧ Add C (w++[d]) D ∧ shows N u D := by
  obtain ⟨D,k,g⟩ := z.sound ok m
  rcases g with rfl|⟨w,add⟩
  · exact .inl k.visible_iff
  obtain ⟨v,d,rfl,parent⟩ := add.parent z.nonempty
  exact .inr ⟨_,_,_,parent,add,k.visible_iff⟩

theorem Align.one (z : Align M (.root h) C 0 t) (ok : M.Simulates)
    (w : List Bool) (d : Bool) (parent : visible N t w=true)
    (fresh : visible N t (w++[d])=false) :
    ∃ u, Burst M (.root h) C 0 t u ∧
      (∀ v, visible N u v = (decide (w++[d]=v) || visible N t v)) ∧
      collect N 0 u (w++[d]) = [M.item (M.follow h w) d] := by
  rw [z.visible_iff] at parent fresh
  obtain ⟨D,add⟩ := edge parent d fresh
  obtain ⟨u,path,g⟩ := z.lift ok add
  exact ⟨_,path,fun v => by rw [z.visible_iff,g.visible_iff,add.exact],
    by rw [g.event,g.visible_iff,add.exact]; simp⟩

end Branch
end DepthS
