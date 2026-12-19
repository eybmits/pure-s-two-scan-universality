import DepthNotice

/-! A passive initial field and a table-free decoder of the *current*
configuration. The last receipt suffices even before construction of the
following call has finished. -/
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

theorem projected (c : Config Q Γ) (d : Bool) :
    project m.layout (m.twin.protocol.item c d)=some (m.twin.next c d).tape := by
  obtain ⟨_,tr,_,ctrl,head⟩ := m.message_contents c d
  obtain ⟨_,_,a,b⟩ := c.rep
  have bothStacks :
      m.layout.stack (leftStack (m.twin.protocol.item c d).2)=c.tape.focus ∧
      m.layout.stack (rightStack (m.twin.protocol.item c d).2)=c.tape.opposite := by
    change m.layout.stack (leftStack (m.twin.board.argument c.heap))=_ ∧
      m.layout.stack (rightStack (m.twin.board.argument c.heap))=_
    rw [m.layout_keys]
    simp only [Device.argument,Device.saved,unbox_left,unbox_right,stack_enc,a,b,and_self]
  rw [project,ctrl,head,tr,bothStacks.1,bothStacks.2]
  rfl

def nest : Nat → Term → Term
  | 0,t => t
  | n+1,t => s ⋄ nest n t

variable {X : Type} {M : Protocol N X} {h : X} {C : Cut}

theorem nested (n : Nat) (z : Align M (.root h) C (p+n) t) :
    Align M (.root h) C p (nest n t) := by
  induction n generalizing p with
  | zero => exact z
  | succ n ih =>
    refine .right (.inr nf_s) (eye_raw raw_s) rfl (ih ?_)
    rw [show p+1+n=p+(n+1) by omega]
    exact z

def frame (N : Nat) (a t : Term) := (s ⋄ a) ⋄ nest (N+127) t

theorem framed (a : Term) (na : nf a=true) (z : Align M (.root h) C 0 t) :
    Align M (.root h) C 0 (frame N a t) := by
  have i : nf (s ⋄ a)=true := by simp [na]
  refine .right (.inr i) (eye_raw (raw_s1 a)) (scan_nf i)
    (nested _ (.shift ?_ z))
  rw [show 0+1+(N+127)=period N by unfold period; omega]
  simp

theorem first_unchanged {a y u : Term} (na : nf a=true) (k : Reach N 0 ((s ⋄ a) ⋄ y) u) :
    ∃ r, u=(s ⋄ a) ⋄ r := by
  induction k with
  | refl => exact ⟨_,rfl⟩
  | tail _ step ih =>
    obtain ⟨_,rfl⟩ := ih
    cases step with
    | left _ k =>
      have : nf (s ⋄ a)=true := by simp [na]
      rw [k.busy] at this; contradiction
    | right => exact ⟨_,rfl⟩

def launchField (x : Tape Q Γ) := m.twin.board.argument (Heap.initial x)
def framedSeed (x : Tape Q Γ) := frame m.slots (m.launchField x) (m.twin.seed x)

theorem beginning (x : Tape Q Γ) :
    Align m.twin.protocol (.root (initial x)) bud 0 (m.framedSeed x) :=
  framed _ (m.twin.board.pArgument _).normal (m.twin.start x)

theorem first_tape (x : Tape Q Γ) (k : Travel m.slots 0 (m.framedSeed x) t) :
    m.layout.extract (first t)=some x := by
  have i : nf (m.launchField x)=true := (m.twin.board.pArgument _).normal
  obtain ⟨_,rfl⟩ := first_unchanged i (travel_reach k)
  rw [m.layout_keys]
  exact Physical.tape m.twin.board (Heap.represents_initial x)

def display (a : KeyList Q Γ) (t : Term) : Option (Tape Q Γ) :=
  match (receipts t).getLast? with
  | none => a.extract (first t)
  | some e => project a e

def choices (t : Term) := (receipts t).map fun e => branch e.1
def outputs (t : Term) := (receipts t).filterMap fun e => value e.1

theorem last_event (x : Config Q Γ) (w : List Bool) :
    ((m.twin.protocol.events x w).getLast?.bind (project m.layout)) =
      if w.isEmpty then none else some (m.twin.protocol.follow x w).tape := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    rw [Protocol.events,Protocol.follow]
    cases w with
    | nil => exact m.projected x d
    | cons b w =>
      rw [Protocol.events,List.getLast?_cons_cons]
      exact ih (m.twin.next x d)

theorem field_events (c : Config Q Γ) (w : List Bool) :
    ((m.twin.protocol.events c w).map fun e => branch e.1)=w ∧
    ((m.twin.protocol.events c w).filterMap fun e => value e.1)=m.transcript c.tape w := by
  induction w generalizing c with
  | nil => exact ⟨rfl,rfl⟩
  | cons d w ih =>
    obtain ⟨l,r⟩ := ih (m.twin.protocol.next c d)
    obtain ⟨a,_,b,_⟩ := m.message_contents c d
    rw [Protocol.events,List.map_cons,List.filterMap_cons,a,b,l,r,transcript]
    exact ⟨rfl,rfl⟩

theorem current_path (x : Tape Q Γ) (w : List Bool) : m.twin.steps x w=m.path x w := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    rw [Twins.steps,path,ih]
    rfl

end Machine₂
end Branch
end DepthS
