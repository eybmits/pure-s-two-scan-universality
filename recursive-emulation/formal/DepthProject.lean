import DepthScreen

/-! The projection to configurations identifies different paths ending
in the same oriented tape. It uses no source transition table. -/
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
variable (x : Tape Q Γ) {w : List Bool}

def accessible (t : Term) := Travel m.slots 0 (m.framedSeed x) t

theorem aligned (p : m.accessible x t) :
    ∃ w, Align m.twin.protocol (.root (initial x)) (chain w) 0 t := by
  obtain ⟨_,z,g⟩ := (m.beginning x).travel m.twin.simulates thinBud p
  obtain ⟨w,rfl⟩ := g.maximal z.nonempty
  exact ⟨_,z⟩

theorem last_tape (p : m.accessible x t)
    (z : Align m.twin.protocol (.root (initial x)) (chain w) 0 t) :
    display m.layout t=some (m.path x w) := by
  rw [display,z.chain_output]
  cases w with
  | nil => exact m.first_tape x p
  | cons d w =>
    have e := m.last_event (initial x) (d::w)
    rw [m.twin.follow,m.current_path] at e
    simp only [List.isEmpty_cons,Bool.false_eq_true,↓reduceIte] at e
    cases a : (m.twin.protocol.events (initial x) (d::w)).getLast? with
    | none => rw [a] at e; contradiction
    | some r => rw [a] at e; exact e

theorem screen (p : m.accessible x t) :
    Align m.twin.protocol (.root (initial x)) (chain (choices t)) 0 t ∧
    display m.layout t=some (m.path x (choices t)) ∧
    outputs t=m.transcript x (choices t) := by
  obtain ⟨w,z⟩ := m.aligned x p
  obtain ⟨a,b⟩ := m.field_events (initial x) w
  have h : choices t=w := by rw [choices,z.chain_output]; exact a
  rw [h,outputs,z.chain_output]
  exact ⟨z,m.last_tape x p z,b⟩

theorem initial_display : display m.layout (m.framedSeed x)=some x ∧
    choices (m.framedSeed x)=[] ∧ outputs (m.framedSeed x)=[] := by
  have c := m.beginning x
  have a : receipts (m.framedSeed x)=[] := c.chain_output (w:=[])
  refine ⟨m.last_tape x (w:=[]) .refl c,?_⟩
  simp [choices,outputs,a]

omit [DecidableEq Q] [DecidableEq Γ] in
theorem path_cat (w r : List Bool) :
    m.path x (w++r)=m.path (m.path x w) r := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    rw [List.cons_append,path,path,ih]

omit [DecidableEq Q] [DecidableEq Γ] in
theorem transcript_one (w : List Bool) (d : Bool) :
    m.transcript x (w++[d])=m.transcript x w ++ [m.token (m.path x w) [] d] := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    rw [List.cons_append,transcript,transcript,List.cons_append,path,ih]

/-- Every single S contraction is silent or realizes the specified
action with the correct control, both full stacks and output. -/
theorem forward (p : m.accessible x t) {y : Tape Q Γ} (k : display m.layout t=some y)
    (g : Line m.slots 0 t u) :
    (choices u=choices t ∧ display m.layout u=some y ∧ outputs u=outputs t) ∨
    ∃ d, choices u=choices t++[d] ∧ display m.layout u=some (Live.tick (m.delta d) m.blank y) ∧
      outputs u=outputs t++[m.token y [] d] := by
  obtain ⟨a,b,c⟩ := m.screen x p
  obtain ⟨f,h,i⟩ := m.screen x (t:=u) (Relation.ReflTransGen.tail p g)
  have ey := Option.some.inj (k.symm.trans b)
  subst y
  rcases a.advance m.twin.simulates g with z|⟨d,z⟩
  · have eq := tip.unique f.visible_iff z
    left; rw [h,i,c,eq]; exact ⟨rfl,rfl,rfl⟩
  · have eq := tip.unique f.visible_iff z
    right; refine ⟨d,eq,?_,?_⟩
    · rw [h,eq,path_cat]; rfl
    · rw [i,c,eq,transcript_one]

/-- A transition between observable configurations. The source machine
and its control table are absent from this definition. -/
def action (N : Nat) (t : Term) (d : Bool) (u : Term) :=
  Jump N (choices t) t u ∧ choices u=choices t++[d]

theorem backward (p : m.accessible x t) (d : Bool) :
    ∃ u, action m.slots t d u := by
  have a := (m.screen x p).1
  obtain ⟨u,b,c⟩ := a.choose m.twin.simulates d
  have f := (m.screen x (t:=u) (Relation.ReflTransGen.trans p b.travel)).1
  exact ⟨u,b,tip.unique f.visible_iff c⟩

end Machine₂
end Branch
end DepthS
