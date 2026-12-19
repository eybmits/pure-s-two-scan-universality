import DepthCompact

/-! A direct compiler for individual partial tables. A stop label is sent
by exactly those rows at which the source transition is undefined. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
open TwoScans.Automata
open DirectTerminal (clock clock_succ)
open Shield.Universal (code)
open Live.Stream (Token)
variable {Q Γ : Type} (q : Alphabet Q) (g : Alphabet Γ)
  (δ : Q → Γ → Option (Instruction Q Γ)) (blank : Γ)

def total (s : Q) (x : Γ) : Instruction Q Γ := (δ s x).getD ⟨s,x,true⟩

def halter : Machine Q Γ where
  states := q
  symbols := g
  delta := total δ
  blank := blank
  output := fun s x => if (δ s x).isNone then .stop else .go

theorem halter_trace (v : Tape Q Γ) (i : Nat) :
    (halter q g δ blank).trace v i = .stop ↔
      Heap.tapeStep δ blank (clock (Live.tick (total δ) blank) i v) = none := by
  simp [Machine.trace,halter,Heap.tapeStep]

theorem ticking (v : Tape Q Γ) :
    (∃ i, Heap.tapeStep δ blank (clock (Live.tick (total δ) blank) i v) = none) ↔
    (StateTransition.eval (Heap.tapeStep δ blank) v).Dom := by
  have move {t u : Tape Q Γ} (e : Heap.tapeStep δ blank t = some u) :
      Live.tick (total δ) blank t=u := by
    obtain ⟨a,ok,rfl⟩ := Option.map_eq_some_iff.mp e
    simp [Live.tick,total,ok]
  constructor
  · rintro ⟨i,h⟩
    induction i generalizing v with
    | zero => exact Part.dom_iff_mem.mpr ⟨v,StateTransition.mem_eval.mpr ⟨.refl,h⟩⟩
    | succ i ih =>
      cases e : Heap.tapeStep δ blank v with
      | none => exact Part.dom_iff_mem.mpr ⟨v,StateTransition.mem_eval.mpr ⟨.refl,e⟩⟩
      | some u =>
        rw [StateTransition.reaches_eval (f:=Heap.tapeStep δ blank) (Relation.ReflTransGen.single e)]
        rw [clock,move e] at h
        exact ih u h
  · intro h
    obtain ⟨w,hw⟩ := Part.dom_iff_mem.mp h
    obtain ⟨path,halt⟩ := StateTransition.mem_eval.mp hw
    have pathTime : ∃ i, clock (Live.tick (total δ) blank) i v=w := by
      clear hw halt
      induction path with
      | refl => exact ⟨0,rfl⟩
      | tail _ e ih =>
        obtain ⟨i,k⟩ := ih
        exact ⟨i+1,by rw [clock_succ,k,move e]⟩
    obtain ⟨i,k⟩ := pathTime
    exact ⟨i,by rw [k,halt]⟩

variable [DecidableEq Q] [DecidableEq Γ]

theorem direct_halt (v : Tape Q Γ) :
    let e := (halter q g δ blank).table
    (∃ j, beacon <:+: code (e.snapshot v j)) ↔
      (StateTransition.eval (Heap.tapeStep δ blank) v).Dom := by
  rw [←ticking δ blank]
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨i,_,tok⟩ := ((halter q g δ blank).emits v j).mp h
    exact ⟨i,(halter_trace q g δ blank v i).mp tok⟩
  · rintro ⟨i,h⟩
    let m := halter q g δ blank
    exact ⟨m.table.fire v i+1,(m.emits v _).mpr ⟨i,Nat.lt_succ_self _,
      (halter_trace q g δ blank v i).mpr h⟩⟩

open Turing DirectPost
variable {P : Type} [Inhabited P] [Inhabited Γ] [DecidableEq P]
variable (a : Alphabet P) (M : TM0.Machine Γ P)

def compileTM := (halter (a.prod Alphabet.bools) g (instruction M) default).table

/-- No existential universal table in this interface. The input is an
arbitrary ordinary finite Post machine and a finite tape word. -/
theorem post_halt (w : List Γ) :
    let e := compileTM g a M
    (∃ j, beacon <:+: code (run e.slots 0 j (e.seed (start w)))) ↔
      (TM0.eval M w).Dom := by
  refine (direct_halt (a.prod Alphabet.bools) g (instruction M) default (start w)).trans ?_
  constructor
  · intro h
    obtain ⟨t,ht⟩ := Part.dom_iff_mem.mp h
    exact ((eval_tape M w _).mpr ⟨t,ht,rfl⟩).1
  · intro h
    obtain ⟨w',mem⟩ := Part.dom_iff_mem.mp h
    obtain ⟨t,ht,_⟩ := (eval_tape M w w').mp mem
    exact ht.1

end DepthS
