import DepthPlural
import DepthCompact

/-! Exact multiway simulation of total binary write-and-move machines under
one periodic innermost relation. A visible branch reports its physical
action token. The result is a statement about finite cuts of the history
tree, including arbitrary interleavings within the specified relation. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
variable {X : Type} {N p q n : Nat} {t u v l r a b : Term}
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
local notation "Key" => Desc.Tag Q Γ
open DirectMemory.Compiled (resultTag)
open Live.Stream (Token)
open Cut

structure Machine₂ (Q Γ : Type) where
  states : Alphabet Q
  symbols : Alphabet Γ
  delta : Bool → Q → Γ → Instruction Q Γ
  blank : Γ
  label : Bool → Q → Γ → Token

namespace Machine₂
variable (m : Machine₂ Q Γ)

def component (b : Bool) : Machine Q Γ :=
  ⟨m.states,m.symbols,m.delta b,m.blank,m.label b⟩

def compiler : Twins Q Γ where
  book := fun d => (m.component d).table
  coords := fun _ => rfl
  capacity := fun _ => rfl

abbrev slots := m.compiler.N₀
def seed := m.compiler.seed

def path (m : Machine₂ Q Γ) (x : Tape Q Γ) : List Bool → Tape Q Γ
  | [] => x
  | d::w => m.path (Live.tick (m.delta d) m.blank x) w

def token (x : Tape Q Γ) (w : List Bool) (d : Bool) :=
  let v := m.path x w
  m.label d v.control.state (v.focus.head?.getD m.blank)

omit [DecidableEq Q] [DecidableEq Γ] in
theorem capacity : m.slots =
    max (2*(m.symbols.items.length+1)) (2*(2*m.states.items.length+1)) :=
  (m.component false).capacity

omit [DecidableEq Q] [DecidableEq Γ] in
theorem route (x : Tape Q Γ) (w : List Bool) : m.compiler.steps x w=m.path x w := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    rw [Twins.steps,path,ih]
    rfl

theorem token_eq (x : Tape Q Γ) (w : List Bool) (d : Bool) :
    let M := m.compiler.protocol
    (M.item (M.follow (initial x) w) d).1=glyph (m.token x w d) := by
  let c := m.compiler.protocol.follow (initial x) w
  have rep : c.heap.Represents (m.path x w) := by
    rw [←m.route]; exact (m.compiler.exact_source x w d).1
  obtain ⟨mark,_,focus,_⟩ := rep
  change (m.component d).table.label c.heap.focus.tag c.heap.opposite.tag=_
  simp only [Machine.table,component,Desc.tag,mark,token,←focus,Desc.top_contents]

variable (x : Tape Q Γ)

theorem at_state (m₀ : Reach m.slots 0 (m.seed x) t) :
    ∃ C, Align m.compiler.protocol (.root (initial x)) C 0 t :=
  let ⟨_,g,_⟩ := (m.compiler.start x).path m.compiler.simulates m₀
  ⟨_,g⟩

theorem observes (m₀ : Reach m.slots 0 (m.seed x) t) (w : List Bool) (d : Bool) :
    (collect m.slots 0 t (w++[d])).map Prod.fst =
      if visible m.slots t (w++[d]) then [glyph (m.token x w d)] else [] := by
  obtain ⟨_,k⟩ := m.at_state x m₀
  rw [k.event w d]
  split <;> simp [m.token_eq]

/-- Every step of the stated S relation is either invisible or one
new action of the source. All available actions can be taken from this
very tree, even if other actions have been partially prepared. -/
theorem multiway (m₀ : Reach m.slots 0 (m.seed x) t) :
    ∃ C, shows m.slots t C ∧ C ≠ empty ∧
      (∀ u, Race m.slots 0 t u → shows m.slots u C ∨
        ∃ D w d, C.contains w=true ∧ Add C (w++[d]) D ∧ shows m.slots u D) ∧
      (∀ w d, visible m.slots t w=true → visible m.slots t (w++[d])=false →
        ∃ u, Burst m.compiler.protocol (.root (initial x)) C 0 t u ∧
          (∀ v, visible m.slots u v = (decide (w++[d]=v) || visible m.slots t v)) ∧
          (collect m.slots 0 u (w++[d])).map Prod.fst=[glyph (m.token x w d)]) ∧
      (∀ D, (∃ u, Reach m.slots 0 t u ∧ shows m.slots u D) ↔ Includes C D) := by
  obtain ⟨C,z⟩ := m.at_state x m₀
  have ok := m.compiler.simulates
  refine ⟨_,z.visible_iff,z.nonempty,fun _ => z.step ok,?_,z.exact ok⟩
  intro w d parent absent
  obtain ⟨u,steps,g,b⟩ := z.one ok w d parent absent
  exact ⟨u,steps,g,by rw [b]; simp [m.token_eq]⟩

theorem every_cut (C : Cut) :
    (∃ t, Reach m.slots 0 (m.seed x) t ∧ shows m.slots t C) ↔ C ≠ empty := by
  refine ((m.compiler.start x).exact m.compiler.simulates C).trans ?_
  exact ⟨fun g a => by subst C; have := g [] rfl; contradiction, initial_le⟩

end Machine₂
end Branch
end DepthS
