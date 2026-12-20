import SpineSignals

/-!
Recover every signal emitted so far from one current tree. The observer
has one recursive state, descends only the left edge, and tests fixed
patterns of bounded depth. Each descent emits at most one letter before
continuing. The pending half of a two-step wrapper is included, so the
snapshot agrees with the event history even between the two contractions.
-/
namespace SpineSnapshot
open SpineOrbit SpineOrbit.Seed SpineSignals Live.HeadOrder TwoScans TwoScans.Term
local infixl:70 " ◇ " => Term.app
local infixr:52 " ▷ " => Plan.seq

/-- Recognize tag applied to a compound chain operand. The additional
shape test excludes the short unary payload of D r in the active head. -/
def pending : Term → List Signal
  | app a (app (app _ _) _) => (untag a).toList
  | _ => []

def frozen : Term → List Signal
  | app l _ => pending l
  | s => []

/-- Frozen arguments are encountered oldest first. At the active redex
there can also be one letter whose wrapper has only just opened. -/
def snapshot : Term → List Signal
  | app (app (app s _) b) _ => pending b
  | app l r => frozen r ++ snapshot l
  | s => []

variable {a b c : Term} {p q : Plan Term}

theorem suffix (h : Fire a b) (w : Term) :
    snapshot (a ◇ w)=frozen w ++ snapshot a := by
  obtain ⟨f,x,y,z,rfl⟩ := h.deep
  rfl

def stored : Plan Term → List Signal
  | .skip => []
  | .one _ none => []
  | .one _ (some w) => frozen w
  | .seq p q => stored p ++ stored q

theorem stored_act (C : Plan Term) (e : Fire a b) :
    snapshot (C.act app a)=stored C ++ snapshot a := by
  induction C generalizing a b with
  | skip => rfl
  | one t w => cases w; rfl; exact suffix e _
  | seq p q ip iq =>
    rw [Plan.act,Function.comp_apply,stored,List.append_assoc]
    exact (ip (q.keeps e)).trans (congrArg (stored p ++ ·) (iq e))

/-- A compositional invariant for all pre-step snapshots, also after
arbitrary previously frozen arguments have been attached. -/
def Good (p : Plan Term) : Prop :=
  stored p=reports p ∧ ∀ ⦃a b⦄, Executes p a b → ∀ (C : Plan Term) (i : Nat), i<p.cost →
    snapshot (run (C.act app a) i)=stored C ++ events (C.act app a) i

theorem good_skip : Good .skip := ⟨rfl,fun _ _ _ _ i h => (Nat.not_lt_zero i h).elim⟩

theorem Good.seq (g : Good p) (h : Good q) : Good (p ▷ q) := by
  refine ⟨by rw [stored,reports,g.1,h.1],?_⟩
  intro a b e C i hi
  cases e with
  | seq l r =>
    by_cases small : i<p.cost
    · exact g.2 l C i small
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt small)
    rw [Plan.cost] at hi
    have later := h.2 r (C ▷ p) j (by omega)
    rw [stored,Plan.act,Function.comp_apply,List.append_assoc,g.1] at later
    rw [events_add,tail_run,(l.actual _ C.keeps).1,ordered l _ C.keeps (transparent C)]
    exact later

theorem good_quiet (t : Term) (w : Option Term) (a : snapshot t=[])
    (b : SpineSignals.read t=none) (c : stored (.one t w)=[]) : Good (.one t w) := by
  refine ⟨by rw [c,reports,b]; rfl,?_⟩
  intro x y e C i hi
  cases e with
  | one _ f =>
    have eq : i=0 := Nat.lt_one_iff.mp hi
    subst i
    rw [run,stored_act C f,a,events]

def Wide (u : Term) := ∃ x y z, u=x ◇ y ◇ z

theorem wide_chain (u : Chain) : Wide (seed.chain u) := by
  cases u <;> exact ⟨_,_,_,rfl⟩

theorem pending_tag (x : Signal) : pending (tag x)=[] := by
  cases x with
  | bit d => cases d <;> rfl
  | _ => rfl

theorem pending_operand (x : Signal) (h : Wide a) :
    pending (tag x ◇ a)=[x] := by
  obtain ⟨u,v,z,rfl⟩ := h
  rw [pending,untag_tag]; rfl

theorem good_double (x : Signal) {u w : Term} (wide : Wide u) (off : frozen w=[]) :
    Good (double (tag x) u w) := by
  have ne : u≠s := by obtain ⟨_,_,_,rfl⟩ := wide; intro e; contradiction
  have hit := pending_operand x wide
  refine ⟨?_,?_⟩
  · rw [double_reports _ _ _ ne,double,simple,stored,stored,stored,frozen,hit]; rfl
  intro a b e C i hi
  unfold double at e
  cases e with
  | seq l r =>
    cases l
    have f : Fire (D (tag x) ◇ u ◇ w) (s ◇ u ◇ (tag x ◇ u) ◇ w) :=
      .left w (.root _ _ _)
    have g : Fire (s ◇ u ◇ (tag x ◇ u) ◇ w) (u ◇ w ◇ (tag x ◇ u ◇ w)) :=
      .root _ _ _
    have a₀ : snapshot (D (tag x) ◇ u ◇ w)=[] := by
      rw [D,suffix (.root s (tag x) u) w,off,List.nil_append]
      exact pending_tag _
    have b₀ : snapshot (s ◇ u ◇ (tag x ◇ u) ◇ w)=[x] := hit
    have k : SpineSignals.read (D (tag x) ◇ u ◇ w)=some x :=
      (SpineSignals.suffix (.root s (tag x) u) w).trans (by rw [redex]; simp)
    change i<2 at hi
    rcases (show i=0 ∨ i=1 from by omega) with rfl|rfl
    · rw [run,stored_act C f,a₀,events]
    · simp only [run,(C.keeps f).lo,Option.getD_some,events,
        transparent C f,k,Option.toList_some,List.nil_append,stored_act C g,b₀]

theorem good_scan (l : List Signal) {w : Term} (off : frozen w=[]) :
    Good (seed.scan (encode l) w) := by
  induction l with
  | nil => exact good_skip
  | cons h l ih =>
    rw [encode,scan]
    exact .seq (good_double h (wide_chain _) off) ih

theorem good_block (data : List Bool) (i : Nat) :
    Good (seed.block (stage data i)) := by
  let v := seed.chain (seed.turn (stage data i))
  let yv := seed.y ◇ v
  let yyv := seed.y ◇ yv
  have quiet (z : Term) : Good (.one (seed.x ◇ z) none) := good_quiet _ _ rfl rfl rfl
  have a : Good (seed.scan (stage data i) v) := good_scan _ rfl
  have b : Good (seed.scan (seed.turn (stage data i)) yv) := by
    rw [turn_stage]; exact good_scan _ rfl
  have c : Good (double seed.m (seed.chain (stage data i)) v) :=
    good_double .m (wide_chain _) rfl
  have d : Good (double seed.l v yv) := good_double .l (wide_chain _) rfl
  have e : Good (double seed.l yv yyv) := good_double .l ⟨_,_,_,rfl⟩ rfl
  have f : Good (.one (yv ◇ yyv) (some yyv)) := good_quiet _ _ rfl rfl rfl
  exact c.seq (a.seq ((quiet v).seq (d.seq (b.seq ((quiet yv).seq (e.seq f))))))

theorem good_plan (data : List Bool) (n : Nat) : Good (plan data n) := by
  induction n with
  | zero => exact good_skip
  | succ n ih => exact ih.seq (good_block data n)

/-- At every physical time, even in the middle of any wrapper, one
snapshot reproduces all the events emitted by prior LO contractions. -/
theorem history (data : List Bool) (t : Nat) :
    snapshot (run (input data) t)=events (input data) t := by
  have le := time_ge data (t+1)
  rw [← plan_time] at le
  exact (good_plan data (t+1)).2 (executes data (t+1)) .skip t le

theorem exact (data : List Bool) (n : Nat) :
    snapshot (run (input data) (time data n))=blocks data n :=
  (history data _).trans (SpineSignals.exact data n)

theorem complete (data : List Bool) (n : Nat) :
    ∃ t≥n, snapshot (run (input data) t)=blocks data n :=
  ⟨_,time_ge data n,exact data n⟩

theorem sound (data : List Bool) (t : Nat) :
    ∃ n, snapshot (run (input data) t) <+: blocks data n := by
  rw [history]
  exact SpineSignals.sound data t

theorem persistent (data : List Bool) {i j : Nat} (le : i≤j) :
    snapshot (run (input data) i) <+: snapshot (run (input data) j) := by
  rw [history,history]
  exact events_mono _ le

/-! Finite lookahead and a single noncopying output pass. -/
namespace Transducer
open TwoScans.Automata

inductive Width where
  | zero | one | two | more
  deriving DecidableEq

def inc : Width → Width
  | .zero => .one
  | .one => .two
  | _ => .more

def width : Term → Width
  | s => .zero
  | app l _ => inc (width l)

def next : Option Signal → Option Signal
  | some .l => some .m
  | some .m => some .r
  | some .r => some (.bit false)
  | some (.bit false) => some (.bit true)
  | _ => none

def wide : Width → Bool
  | .zero | .one => false
  | _ => true

local instance : FinStates Width :=
  ⟨[.zero,.one,.two,.more],by intro i; cases i <;> simp⟩
local instance : FinStates Signal :=
  ⟨[.l,.m,.r,.bit false,.bit true],by
    intro i
    cases i with
    | bit b => cases b <;> simp
    | _ => simp⟩

/-- Left-spine width capped at three and four optional signals. -/
abbrev Color := Width × Option Signal × Option Signal × Option Signal × Option Signal

def mark : Fold Color where
  leaf := (.zero,some .l,none,none,none)
  fork l r :=
    (inc l.1,
     if l.1=.zero then next r.2.1 else none,
     if wide r.1 then l.2.1 else none,
     l.2.2.1,
     r.2.2.1)

theorem finite : Nonempty (FinStates Color) := ⟨inferInstance⟩

def last : Term → List Signal
  | app _ r => pending r
  | s => []

def color (t : Term) : Color :=
  (width t,untag t,(pending t).head?,(frozen t).head?,(last t).head?)

theorem next_ok (l r : Term) :
    (if width l=.zero then next (untag r) else none) = untag (l ◇ r) := by
  cases l with
  | s =>
    change next (untag r)=_
    unfold untag
    split <;> first | rfl | (split <;> simp_all [next])
  | app a b =>
    have h : width (a ◇ b)≠.zero := by rw [width]; cases width a <;> decide
    rw [ite_eq_right h]; rfl

theorem wide_ok (l r : Term) :
    (if wide (width r) then untag l else none)=(pending (l ◇ r)).head? := by
  cases r with
  | s => rfl
  | app a b =>
    cases a with
    | s => rfl
    | app a c =>
      have e : wide (width (a ◇ c ◇ b))=true := by
        rw [width,width]; cases width a <;> rfl
      rw [ite_eq_left e,pending]
      cases untag l <;> rfl

theorem mark_ok (t : Term) : mark.run t=color t := by
  induction t with
  | s => rfl
  | app l r il ir =>
    rw [Fold.run,il,ir]
    simp only [mark,color,next_ok,wide_ok]
    rfl

/-- With the two finite child colors available, emit at most one
letter. Either stop or continue exactly once on the left child. -/
def pass : Term → List Signal
  | s => []
  | app l r =>
    if (mark.run l).1=.two then (mark.run l).2.2.2.2.toList
    else (mark.run r).2.2.2.1.toList ++ pass l

theorem pending_one (t : Term) : (pending t).head?.toList=pending t := by
  unfold pending
  split
  · rename_i a _ _ _
    cases untag a <;> rfl
  · rfl

theorem frozen_one (t : Term) : (frozen t).head?.toList=frozen t := by
  cases t with
  | s => rfl
  | app l r => exact pending_one l

theorem pass_ok (t : Term) : pass t=snapshot t := by
  induction t with
  | s => rfl
  | app l r il _ =>
    rw [pass,mark_ok,mark_ok,il]
    simp only [color,frozen_one]
    cases l with
    | s => rfl
    | app a b =>
      cases a with
      | s => rfl
      | app a c =>
        cases a with
        | s => exact pending_one b
        | app d e =>
          have h : width (d ◇ e ◇ c ◇ b)≠.two := by
            rw [width,width,width]; cases width d <;> decide
          rw [ite_eq_right h]; rfl

variable {Q : Type} (step : Q → Signal → Q)

/-- Compiling any finite-state consumer gives a finite bottom-up
automaton directly on unannotated S trees. -/
def consume : Fold (Color × (Q → Q)) :=
  mark.extend id (fun l r q =>
    if l.1.1=.two then l.1.2.2.2.2.toList.foldl step q
    else l.2 (r.1.2.2.2.1.toList.foldl step q))

theorem consume_ok (t : Term) (q : Q) :
    (consume step |>.run t).2 q=(snapshot t).foldl step q := by
  rw [← pass_ok]
  induction t generalizing q with
  | s => rfl
  | app l r il _ =>
    have base (v : Term) : ((consume step).run v).1=mark.run v := Fold.extend_base ..
    rw [Fold.run,pass]
    change (if ((consume step).run l).1.1=.two then
      ((consume step).run l).1.2.2.2.2.toList.foldl step q
      else ((consume step).run l).2 (((consume step).run r).1.2.2.2.1.toList.foldl step q))=_
    rw [base,base,il]
    split <;> simp_all only [List.foldl_append]

theorem regular [FinStates Q] [DecidableEq Q] [Inhabited Q] (q : Q) (accept : Q → Bool) :
    Regular (fun t => accept ((snapshot t).foldl step q)=true) :=
  ⟨_,inferInstance,consume step,fun y => accept (y.2 q),fun t => by simp only [consume_ok]⟩

end Transducer
end SpineSnapshot
