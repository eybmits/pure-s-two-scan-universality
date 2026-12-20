import SpineUniversal

/-! A fixed source for the binary stack compiler. Two extra states sweep
the input and reverse direction. From that point the source executes the
40-state interpreter with its physical directions interchanged. -/
namespace DepthS.Interpreter.ClosedLO
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)
open Macro
open StateTransition

def plusNone {α : Type} (a : Alphabet α) : Alphabet (Option α) :=
  ⟨none :: a.items.map some, by
    intro x
    cases x with
    | none => exact .head _
    | some x => exact .tail _ (List.mem_map_of_mem (a.cover x))⟩

abbrev Control := Option (Option State)
abbrev Letter := Option Sym
abbrev Mirrored := Tape Control Letter

def turn (a : Action) : Instruction Control Letter :=
  ⟨some (some a.nextState), some a.write, !a.moveRight⟩

def delta : Control → Letter → Option (Instruction Control Letter)
  | none, some a => some ⟨none,some a,true⟩
  | none, none => some ⟨some none,some .dollar,false⟩
  | some none, _ => some ⟨some (some .fetch),some .dot,false⟩
  | some (some q), a =>
    if q = .start then none else some (turn (rule q (a.getD .blank)))

def render : Letter → Token
  | some .dollar => .bit true
  | some (.bit b) => .bit b
  | _ => .stop

def source : Source Control Letter :=
  ⟨none,plusNone (plusNone states),plusNone symbols,delta,render⟩

def mirror (c : Config) : Mirrored :=
  ⟨⟨some (some c.control.state),!c.control.rightward⟩,
    c.focus.map some,c.opposite.map some⟩

def tape (w : W) : List Letter := (Sym.dot :: w).reverse.map some

theorem size : source.states.items.length=42 ∧ source.alpha.items.length=21 := by decide

def sweep (left right : W) : Mirrored :=
  ⟨⟨none,true⟩,right.map some,left.map some⟩

theorem scanned (left right : W) :
    Reaches source.δ (sweep left right) (sweep (right.reverse ++ left) []) := by
  induction right generalizing left with
  | nil => exact .refl
  | cons a r ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .head rfl (ih (a::left))

theorem loaded (w : W) :
    Reaches source.δ (source.begin (tape w)) (mirror (rt .fetch [.dollar,.dot] w)) := by
  have h := scanned [] (Sym.dot::w).reverse
  rw [List.reverse_reverse,List.append_nil] at h
  let mid : Mirrored := ⟨⟨some none,false⟩,(Sym.dot::w).map some,[some .dollar]⟩
  exact h.trans (.head (b:=mid) rfl (.single rfl))

theorem turn_ok (c : Config) (a : Action) :
    Heap.tapeAdvance (mirror c) (turn a)=mirror (Heap.tapeAdvance c a) := by
  rcases c with ⟨⟨q,d⟩,f,o⟩
  rcases a with ⟨p,b,e⟩
  cases d <;> cases e <;> cases f <;> rfl

theorem reading (l : W) :
    (((l.map some).head?).getD none).getD .blank=l.head?.getD .blank := by
  cases l <;> rfl

theorem mirror_step (c : Config) (h : c.control.state ≠ .start) :
    source.δ (mirror c)=some (mirror (step c)) := by
  change (delta (some (some c.control.state)) ((c.focus.map some).head?.getD none)).map
    (Heap.tapeAdvance (mirror c)) = _
  rw [delta,ite_eq_right h,reading,Option.map_some,turn_ok]
  rfl

theorem mirror_halt (c : Config) (h : c.control.state = .start) :
    source.δ (mirror c)=none := by
  change (delta (some (some c.control.state)) ((c.focus.map some).head?.getD none)).map
    (Heap.tapeAdvance (mirror c)) = _
  rw [delta,ite_eq_left h]
  rfl

theorem simulate {c d : Config} (q : Quiet c d) :
    Reaches source.δ (mirror c) (mirror d) := by
  induction q with
  | refl => exact .refl
  | @cons c d e _ ih =>
    refine .head (mirror_step c ?_) ih
    intro h
    rw [out,h] at e
    contradiction

theorem trace {c : Config} {u : Mirrored} (r : Reaches source.δ (mirror c) u) :
    ∃ n, u=mirror (clock step n c) := by
  induction r with
  | refl => exact ⟨0,rfl⟩
  | tail _ e ih =>
    obtain ⟨n,rfl⟩ := ih
    by_cases h : (clock step n c).control.state = .start
    · rw [mirror_halt _ h] at e
      contradiction
    rw [mirror_step _ h] at e
    exact ⟨n+1,by rw [clock_succ]; exact (Option.some.inj e).symm⟩

theorem dom (c : Config) (h : (eval source.δ (mirror c)).Dom) :
    ∃ n, (clock step n c).control.state = .start := by
  obtain ⟨u,hu⟩ := Part.dom_iff_mem.mp h
  obtain ⟨r,s⟩ := mem_eval.mp hu
  obtain ⟨n,rfl⟩ := trace r
  refine ⟨n,?_⟩
  by_contra e
  rw [mirror_step _ e] at s
  contradiction

theorem run_iff (c : Config) :
    (eval source.δ (mirror c)).Dom ↔ ∃ n, (clock step n c).control.state = .start := by
  refine ⟨dom c,?_⟩
  rintro ⟨n,h⟩
  induction n generalizing c with
  | zero => exact Part.dom_iff_mem.mpr ⟨_,mem_eval.mpr ⟨.refl,mirror_halt c h⟩⟩
  | succ n ih =>
    by_cases e : c.control.state = .start
    · exact Part.dom_iff_mem.mpr ⟨_,mem_eval.mpr ⟨.refl,mirror_halt c e⟩⟩
    rw [reaches_eval (f:=source.δ) (Relation.ReflTransGen.single (mirror_step c e))]
    exact ih _ h

theorem loaded_iff (w : W) :
    (eval source.δ (source.begin (tape w))).Dom ↔
      ∃ n, (clock step n (rt .fetch [.dollar,.dot] w)).control.state = .start := by
  rw [reaches_eval (loaded w),run_iff]

end DepthS.Interpreter.ClosedLO
