import DepthProject

/-! Quotient the line relation by equality of the displayed tape. For every
reachable representative of a vertex, the labelled successor set and all
future reachable vertices coincide exactly with those of the source. -/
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
variable (x : Tape Q Γ) {y v' : Tape Q Γ}

theorem finite_future (p : m.accessible x t) (k : display m.layout t=some y)
    (w : List Bool) :
    ∃ u, Travel m.slots 0 t u ∧ choices u=choices t++w ∧
      display m.layout u=some (m.path y w) := by
  obtain ⟨a,b,_⟩ := m.screen x p
  obtain ⟨u,h,i⟩ := (a.endpoints m.twin.simulates _).mpr (List.prefix_append _ w)
  obtain ⟨f,g,_⟩ := m.screen x (t:=u) (Relation.ReflTransGen.trans p h)
  have eq := tip.unique f.visible_iff i
  exact ⟨u,h,eq,by rw [g,eq,path_cat,Option.some.inj (b.symm.trans k)]⟩

theorem reached (p : m.accessible x t) (k : display m.layout t=some y) (z : Tape Q Γ) :
    (∃ u, Travel m.slots 0 t u ∧ display m.layout u=some z) ↔
      ∃ w, m.path y w=z := by
  constructor
  · rintro ⟨u,h,j⟩
    obtain ⟨a,b,_⟩ := m.screen x p
    obtain ⟨f,g,_⟩ := m.screen x (t:=u) (Relation.ReflTransGen.trans p h)
    obtain ⟨w,e⟩ := (a.endpoints m.twin.simulates (choices u)).mp ⟨u,h,f.visible_iff⟩
    refine ⟨w,?_⟩
    rw [←Option.some.inj (b.symm.trans k),←path_cat,e,Option.some.inj (g.symm.trans j)]
  · rintro ⟨w,rfl⟩
    obtain ⟨u,h,_,v⟩ := m.finite_future x p k w
    exact ⟨u,h,v⟩

/-- All representatives agree on the outgoing labelled edges, including
the two edges of a loop or two edges that lead to the same vertex. -/
theorem outgoing (p : m.accessible x t) (k : display m.layout t=some y)
    (d : Bool) (z : Tape Q Γ) (o : Token) :
    (∃ u, action m.slots t d u ∧ display m.layout u=some z ∧ outputs u=outputs t++[o]) ↔
      z=Live.tick (m.delta d) m.blank y ∧ o=m.token y [] d := by
  have grow (u) (a : action m.slots t d u) :
      display m.layout u=some (Live.tick (m.delta d) m.blank y) ∧
      outputs u=outputs t++[m.token y [] d] := by
    obtain ⟨_,b,c⟩ := m.screen x p
    obtain ⟨_,h,i⟩ := m.screen x (t:=u) (Relation.ReflTransGen.trans p a.1.travel)
    rw [h,i,c,a.2,path_cat,transcript_one,Option.some.inj (b.symm.trans k)]
    exact ⟨rfl,rfl⟩
  constructor
  · rintro ⟨u,a,f,g⟩
    obtain ⟨i,j⟩ := grow u a
    exact ⟨Option.some.inj (f.symm.trans i),
      (List.cons.inj (List.append_cancel_left (g.symm.trans j))).1⟩
  · rintro ⟨rfl,rfl⟩
    obtain ⟨u,a⟩ := m.backward x p d
    exact ⟨u,a,grow u a⟩

theorem same_vertex {s₀ : Term} (p : m.accessible x t) (q : m.accessible x s₀)
    (h : display m.layout t=display m.layout s₀) (d : Bool) (z : Tape Q Γ) (o : Token) :
    (∃ u, action m.slots t d u ∧ display m.layout u=some z ∧ outputs u=outputs t++[o]) ↔
    (∃ u, action m.slots s₀ d u ∧ display m.layout u=some z ∧ outputs u=outputs s₀++[o]) := by
  have a := (m.screen x q).2.1
  exact (m.outgoing x p (h.trans a) d z o).trans (m.outgoing x q a d z o).symm

/-- The displayed graph is defined from the seed, key lists and S order.
Restrict to reachable states to exclude vacuous source vertices. -/
def graph (N : Nat) (a : KeyList Q Γ) (seed : Term)
    (y : Tape Q Γ) (d : Bool) (o : Token) (z : Tape Q Γ) :=
  ∃ t u, Travel N 0 seed t ∧ display a t=some y ∧ action N t d u ∧
    display a u=some z ∧ outputs u=outputs t++[o]

theorem quotient_graph (y z : Tape Q Γ) (d : Bool) (o : Token) :
    graph m.slots (interface m.states m.symbols m.blank) (m.framedSeed x) y d o z ↔
    (∃ w, m.path x w=y) ∧ z=Live.tick (m.delta d) m.blank y ∧ o=m.token y [] d := by
  have init := (m.initial_display x).1
  have reach := m.reached x (t:=m.framedSeed x) (Relation.ReflTransGen.refl) init y
  constructor
  · rintro ⟨t,u,p,a,b,k,h⟩
    exact ⟨reach.mp ⟨t,p,a⟩,(m.outgoing x (t:=t) p a d z o).mp ⟨u,b,k,h⟩⟩
  · rintro ⟨r,k⟩
    obtain ⟨t,p,a⟩ := reach.mpr r
    obtain ⟨u,b,l,h⟩ := (m.outgoing x (t:=t) p a d z o).mpr k
    exact ⟨t,u,p,a,b,l,h⟩

end Machine₂
end Branch
end DepthS
