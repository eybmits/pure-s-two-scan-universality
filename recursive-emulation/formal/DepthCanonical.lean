import DepthRuns

/-! Forget the orientation and finite blank padding. Use Mathlib's ordinary
two-sided tape and state as the actual vertices of the simulated graph. -/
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

def point (x : Tape Q Γ) : Turing.TM0.Cfg Γ Q :=
  ⟨x.control.state, DirectPost.view x⟩

def readCfg (a : KeyList Q Γ) (t : Term) := (display a t).map point

def move (y : Turing.TM0.Cfg Γ Q) (d : Bool) : Turing.TM0.Cfg Γ Q :=
  let e := m.delta d y.q y.Tape.head
  ⟨e.nextState,(y.Tape.write e.write).move (if e.moveRight then .right else .left)⟩
def emit (y : Turing.TM0.Cfg Γ Q) (d : Bool) := m.label d y.q y.Tape.head

def walk (m : Machine₂ Q Γ) (y : Turing.TM0.Cfg Γ Q) : List Bool → Turing.TM0.Cfg Γ Q
  | [] => y
  | d::w => m.walk (m.move y d) w

def streamOut (m : Machine₂ Q Γ) (y : Turing.TM0.Cfg Γ Q) : List Bool → List Token
  | [] => []
  | d::w => m.emit y d :: m.streamOut (m.move y d) w

variable (blank : m.blank=default)
variable (x : Tape Q Γ)

include blank
omit [DecidableEq Q] [DecidableEq Γ] in
theorem point_step (d : Bool) :
    point (Live.tick (m.delta d) m.blank x) = m.move (point x) d := by
  rw [blank,Live.tick,point,DirectPost.view_advance]
  rfl

omit [DecidableEq Q] [DecidableEq Γ] in
theorem emit_here (d : Bool) : m.token x [] d=m.emit (point x) d := by
  rw [token,blank]
  rfl

omit [DecidableEq Q] [DecidableEq Γ] in
theorem point_path (w : List Bool) :
    point (m.path x w)=m.walk (point x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    rw [path,walk,ih,m.point_step blank]

omit [DecidableEq Q] [DecidableEq Γ] in
theorem point_output (w : List Bool) :
    m.transcript x w=m.streamOut (point x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    rw [transcript,streamOut,ih,m.point_step blank,m.emit_here blank]

theorem snapshot_cfg (p : m.accessible x t) :
    readCfg m.layout t=some (m.walk (point x) (choices t)) ∧
    outputs t=m.streamOut (point x) (choices t) := by
  obtain ⟨_,i,j⟩ := m.screen x p
  rw [readCfg,i,j,Option.map_some,m.point_path blank,m.point_output blank]
  exact ⟨rfl,rfl⟩

variable {y : Turing.TM0.Cfg Γ Q}
theorem source_future (p : m.accessible x t) (k : readCfg m.layout t=some y)
    (z : Turing.TM0.Cfg Γ Q) :
    (∃ u, Travel m.slots 0 t u ∧ readCfg m.layout u=some z) ↔
      ∃ w, m.walk y w=z := by
  have b := (m.screen x p).2.1
  rw [readCfg,b,Option.map_some] at k
  have eq := Option.some.inj k
  subst y
  constructor
  · rintro ⟨u,h,i⟩
    have j := (m.screen x (t:=u) (Relation.ReflTransGen.trans p h)).2.1
    rw [readCfg,j,Option.map_some] at i
    obtain ⟨w,e⟩ := (m.reached x p b _).mp ⟨u,h,j⟩
    refine ⟨w,?_⟩
    rw [←m.point_path blank,e,Option.some.inj i]
  · rintro ⟨w,rfl⟩
    obtain ⟨u,h,_,v⟩ := m.finite_future x p b w
    exact ⟨u,h,by rw [readCfg,v,Option.map_some,m.point_path blank]⟩

theorem single_contraction (p : m.accessible x t) (k : readCfg m.layout t=some y)
    (g : Line m.slots 0 t u) :
    (choices u=choices t ∧ readCfg m.layout u=some y ∧ outputs u=outputs t) ∨
    ∃ d, choices u=choices t++[d] ∧ readCfg m.layout u=some (m.move y d) ∧
      outputs u=outputs t++[m.emit y d] := by
  have b := (m.screen x p).2.1
  rw [readCfg,b,Option.map_some] at k
  have eq := Option.some.inj k
  subst y
  rcases m.forward x p b g with ⟨a,i,j⟩|⟨d,a,i,j⟩
  · exact .inl ⟨a,by rw [readCfg,i,Option.map_some],j⟩
  · exact .inr ⟨d,a,by rw [readCfg,i,Option.map_some,m.point_step blank],
      by rw [j,m.emit_here blank]⟩

end Machine₂
end Branch
end DepthS
