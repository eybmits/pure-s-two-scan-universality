import DepthCanonical

/-! Exact labelled quotient of the single-contraction relation. Every
visible edge in the quotient is induced by a single ordinary innermost
S contraction. Every allowed edge can be reached from each representative
by silent steps followed by that contraction. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
open Physical Cut
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable {N p q : Nat} {t u v : Term}
namespace Machine₂
variable (m : Machine₂ Q Γ)
local notation "Key" => Desc.Tag Q Γ
open Live.Stream (Token)
variable [Inhabited Γ]
local notation "Vertex" => Turing.TM0.Cfg Γ Q

/-- Only line reduction, the term and its table-free observations are
used to define the graph. The edge witness is one contraction. -/
def edge (N : Nat) (a : KeyList Q Γ) (seed : Term)
    (y : Vertex) (d : Bool) (o : Token) (z : Vertex) :=
  ∃ t u, Travel N 0 seed t ∧ Line N 0 t u ∧ readCfg a t=some y ∧
    choices u=choices t++[d] ∧ readCfg a u=some z ∧ outputs u=outputs t++[o]

theorem before {w : List Bool} (k : Jump N w t u) :
    ∃ v, Travel N 0 t v ∧ tip N v w ∧ Line N 0 v u := by
  induction k with
  | last a g => exact ⟨_,.refl,a,g⟩
  | more _ g _ ih =>
    obtain ⟨_,h,i,j⟩ := ih
    exact ⟨_,.head g h,i,j⟩

variable (blank : m.blank=default) (x : Tape Q Γ)

theorem first_cfg : readCfg m.layout (m.framedSeed x)=some (point x) := by
  rw [readCfg,(m.initial_display x).1]; rfl

include blank in
theorem realize_from {y : Turing.TM0.Cfg Γ Q} (p : m.accessible x t) (k : readCfg m.layout t=some y) (d : Bool) :
    ∃ v u, Travel m.slots 0 t v ∧ choices v=choices t ∧ readCfg m.layout v=some y ∧
      Line m.slots 0 v u ∧ choices u=choices v++[d] ∧
      readCfg m.layout u=some (m.move y d) ∧ outputs u=outputs v++[m.emit y d] := by
  obtain ⟨u,b,c⟩ := m.backward x p d
  obtain ⟨v,h,i,j⟩ := before b
  have r : m.accessible x v := Relation.ReflTransGen.trans p h
  have f := (m.screen x r).1
  have e : choices v=choices t := tip.unique f.visible_iff i
  have cfg : readCfg m.layout v=some y := by
    rw [(m.snapshot_cfg blank x r).1,e,←(m.snapshot_cfg blank x p).1,k]
  rw [←e] at c
  refine ⟨v,u,h,e,cfg,j,c,?_⟩
  rcases m.single_contraction blank x r cfg j with a|⟨d',eq,l⟩
  · have z := congrArg List.length (a.1.symm.trans c)
    simp at z
  · have same := (List.cons.inj (List.append_cancel_left (eq.symm.trans c))).1
    subst d'; exact l

include blank in
/-- Exact ordinary configuration graph, including merging equal
two-sided tapes with different orientations or redundant blanks. -/
theorem configuration_graph (y z : Vertex) (d : Bool) (o : Token) :
    edge m.slots (interface m.states m.symbols m.blank) (m.framedSeed x) y d o z ↔
      (∃ w, m.walk (point x) w=y) ∧ z=m.move y d ∧ o=m.emit y d := by
  have reach := m.source_future blank x (t:=m.framedSeed x) (Relation.ReflTransGen.refl)
    (m.first_cfg x) y
  constructor
  · rintro ⟨t,u,p,j,k,a,b,c⟩
    refine ⟨reach.mp ⟨t,p,k⟩,?_⟩
    rcases m.single_contraction blank x (t:=t) p k j with l|⟨d',eq,v,w⟩
    · have h := congrArg List.length (l.1.symm.trans a)
      simp at h
    · have same := (List.cons.inj (List.append_cancel_left (eq.symm.trans a))).1
      subst d'
      exact ⟨Option.some.inj (b.symm.trans v),
        (List.cons.inj (List.append_cancel_left (c.symm.trans w))).1⟩
  · rintro ⟨r,rfl,rfl⟩
    obtain ⟨t,p,k⟩ := reach.mpr r
    obtain ⟨v,u,h,_,i,j,a,b,c⟩ := m.realize_from blank x (t:=t) p k d
    exact ⟨v,u,p.trans h,j,i,a,b,c⟩

def tracksCfg (m : Machine₂ Q Γ) (x : Tape Q Γ) (r : Nat → Term) (β : Nat → Bool) :=
  let step := fun i n => choices (r i)=stem β n ∧
    readCfg m.layout (r i)=some (m.walk (point x) (stem β n)) ∧
    outputs (r i)=m.streamOut (point x) (stem β n)
  (∀ i, ∃ n, step i n) ∧ (∀ n, ∃ i, step i n)

include blank in
theorem path_both (r : Nat → Term) (g : LineRun m.slots (m.framedSeed x) r) (β) :
    m.follows x r β ↔ m.tracksCfg x r β := by
  have f (i n : Nat) :
      (choices (r i)=stem β n ∧ display m.layout (r i)=some (m.path x (stem β n)) ∧
        outputs (r i)=m.transcript x (stem β n)) ↔
      (choices (r i)=stem β n ∧ readCfg m.layout (r i)=some (m.walk (point x) (stem β n)) ∧
        outputs (r i)=m.streamOut (point x) (stem β n)) := by
    obtain ⟨_,j,k⟩ := m.screen x (t:=r i) (g.to_at i)
    obtain ⟨b,c⟩ := m.snapshot_cfg blank x (t:=r i) (g.to_at i)
    exact ⟨fun h => ⟨h.1,by rw [b,h.1],by rw [c,h.1]⟩,
      fun h => ⟨h.1,by rw [j,h.1],by rw [k,h.1]⟩⟩
  simp only [follows,tracksCfg,f]

include blank in
theorem configuration_runs :
    (∀ β, ∃ r, LineRun m.slots (m.framedSeed x) r ∧ m.tracksCfg x r β) ∧
    ∀ r, LineRun m.slots (m.framedSeed x) r → ∃! β, m.tracksCfg x r β := by
  constructor
  · intro β
    obtain ⟨r,g,k⟩ := m.all_paths x β
    exact ⟨r,g,(m.path_both blank x r g β).mp k⟩
  · intro r g
    obtain ⟨β,k,h⟩ := m.only_paths x g
    exact ⟨β,(m.path_both blank x r g β).mp k,fun γ c =>
      h γ ((m.path_both blank x r g γ).mpr c)⟩

end Machine₂
end Branch
end DepthS
