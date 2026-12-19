import DepthBisim
import MultiwayObstruction

/-! Why the single-valued graph theorem needs an order restriction.
Allowing every innermost contraction already makes the relation confluent.
A three-state total binary machine has two disjoint future cones. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
open Relation
variable {t u v : Term}

theorem Inner.active (m : Inner t u) : nf t=false := by
  induction m with
  | root => exact nf_redex ..
  | left _ _ ih | right _ _ ih => simp [nf,ih]

theorem Inner.diamond (a : Inner t u) (b : Inner t v) :
    u=v ∨ ∃ w, Inner u w ∧ Inner v w := by
  induction a generalizing v with
  | root l r =>
    cases b with
    | root => exact .inl rfl
    | left _ k => rw [k.active] at l; contradiction
    | right _ k => rw [k.active] at r; contradiction
  | left r g ih =>
    cases b with
    | root n _ => rw [g.active] at n; contradiction
    | left _ k =>
      rcases ih k with eq|⟨w,i,j⟩
      · rw [eq]; exact .inl rfl
      · exact .inr ⟨_,i.left r,j.left r⟩
    | right _ k => exact .inr ⟨_,k.right _,g.left _⟩
  | right l g ih =>
    cases b with
    | root _ n => rw [g.active] at n; contradiction
    | left _ k => exact .inr ⟨_,k.left _,g.right _⟩
    | right _ k =>
      rcases ih k with eq|⟨w,i,j⟩
      · rw [eq]; exact .inl rfl
      · exact .inr ⟨_,i.right l,j.right l⟩

theorem Inner.confluent (a : ReflTransGen Inner t u) (b : ReflTransGen Inner t v) :
    ∃ w, ReflTransGen Inner u w ∧ ReflTransGen Inner v w := by
  refine church_rosser (r:=Inner) ?_ a b
  intro _ _ _ l r
  rcases l.diamond r with rfl|⟨w,i,j⟩
  · exact ⟨_,.refl,.refl⟩
  · exact ⟨_,.single i,.single j⟩

namespace Limits
open Branch Branch.Machine₂ Live.Stream
abbrev State := Option Bool
abbrev V := Turing.TM0.Cfg Unit State

def latch : Machine₂ State Unit where
  states := Alphabet.bools.option
  symbols := ⟨[()],by intro u; cases u; simp⟩
  blank := ()
  delta := fun d q s => ⟨some (q.getD d),s,true⟩
  label := fun d _ _ => .bit d

def start : V := ⟨none,Turing.Tape.mk₁ []⟩

theorem locked (y : V) (b : Bool) (e : y.q=some b) (w : List Bool) :
    (latch.walk y w).q=some b := by
  induction w generalizing y with
  | nil => exact e
  | cons d w ih =>
    rw [walk]
    exact ih _ (by change some (y.q.getD d)=some b; rw [e]; rfl)

theorem split :
    ¬∃ z, (∃ w, latch.walk (latch.move start false) w=z) ∧
      (∃ w, latch.walk (latch.move start true) w=z) := by
  rintro ⟨z,⟨l,a⟩,⟨r,b⟩⟩
  have i := locked (latch.move start false) false rfl l
  have j := locked (latch.move start true) true rfl r
  rw [a] at i
  rw [b,i] at j
  contradiction

/-- A partial decoder may withhold a result while internal work takes
place. It must still be possible to observe some future state from every
reachable term. No bound on time or computational power is required. -/
def Faithful (R : Term → Term → Prop) (seed : Term) (read : Term → Option V) :=
  (∀ d, ∃ t, ReflTransGen R seed t ∧ read t=some (latch.move start d)) ∧
  (∀ t, ReflTransGen R seed t → ∃ u y, ReflTransGen R t u ∧ read u=some y) ∧
  (∀ t u x y, ReflTransGen R seed t → ReflTransGen R t u → read t=some x →
    read u=some y → ∃ w, latch.walk x w=y)

theorem obstruction (R : Term → Term → Prop)
    (join : ∀ {seed x y}, ReflTransGen R seed x → ReflTransGen R seed y →
      ∃ z, ReflTransGen R x z ∧ ReflTransGen R y z)
    (seed : Term) (read : Term → Option V) : ¬ Faithful R seed read := by
  rintro ⟨a,b,c⟩
  obtain ⟨l,p,v⟩ := a false
  obtain ⟨r,q,w⟩ := a true
  obtain ⟨u,i,j⟩ := join p q
  obtain ⟨t,y,h,k⟩ := b u (p.trans i)
  exact split ⟨y,c l t _ _ p (i.trans h) v k,c r t _ _ q (j.trans h) w k⟩

theorem unrestricted (seed : Term) (read : Term → Option V) :
    ¬Faithful Step seed read ∧ ¬Faithful Inner seed read :=
  ⟨obstruction Step MultiwayObstruction.confluent seed read,obstruction Inner Inner.confluent seed read⟩

def startTape : Tape State Unit := ⟨⟨none,true⟩,[],[]⟩

/-- On the very same example the line projection meets all three clauses. -/
theorem ordered :
    Faithful (Line latch.slots 0) (latch.framedSeed startTape) (readCfg latch.layout) := by
  have cfg : point startTape=start := rfl
  refine ⟨?_,?_,?_⟩
  · intro d
    have v := latch.source_future rfl startTape (t:=latch.framedSeed startTape)
      .refl (latch.first_cfg startTape) (latch.move start d)
    exact v.mpr ⟨[d],by rw [cfg]; rfl⟩
  · intro t h
    exact ⟨t,_,.refl,(latch.snapshot_cfg rfl startTape (t:=t) h).1⟩
  · intro t u x y p h a b
    exact (latch.source_future rfl startTape (t:=t) p a y).mp ⟨u,h,b⟩

end Limits
end DepthS
