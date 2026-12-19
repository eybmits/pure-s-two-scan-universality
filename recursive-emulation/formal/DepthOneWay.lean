import DepthTransducer
import DepthUniversal
import DepthAddress

/-! Universal computation with ordinary single contractions, a fixed total order
on addresses and one-way finite-state word interfaces. Input and output bit
order are handled by the simulated program. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Automata
open Live.Stream (Token)
open Shield.Universal (code)
namespace SerialIO

inductive Input where
  | data
  | program (held : Option Bool)
  | error

instance : FinStates Input :=
  ⟨[.data,.program none,.program (some false),.program (some true),.error],by
    intro q
    cases q with
    | program a =>
      cases a with
      | none => simp
      | some b => cases b <;> simp
    | _ => simp⟩

/-- Ordinary data bits, a separator and ordinary program bits, all in forward order. -/
def wire (p x : Word) : List (Option Bool) := x.map some ++ none :: p.map some

def release (d : Dictionary) (a : Option Bool) := a.elim d.sep d.data

def writer (d : Dictionary) : Transducer (Option Bool) Input where
  start := d.start
  init := .data
  step
    | .data,some b => (.data,d.data b)
    | .data,none => (.program none,[])
    | .program a,some b => (.program (some b),release d a)
    | _,_ => (.error,[])
  finish
    | .program a => some (d.last a)
    | _ => none

theorem pending (d : Dictionary) (a : Option Bool) (v : Word) (b : Bool) :
    (writer d).fromState (.program a) ((v ++ [b]).map some) =
      some (release d a ++ v.flatMap d.data ++ d.last (some b)) := by
  induction v generalizing a with
  | nil => simp [Transducer.fromState,writer]
  | cons c v ih =>
    rw [List.cons_append,List.map_cons,Transducer.fromState]
    change ((writer d).fromState (.program (some c)) _).map (release d a ++ ·) = _
    rw [ih]
    simp [release]

theorem wrote (d : Dictionary) (p x : Word) :
    (writer d).fromState .data (wire p.reverse x) = some (x.flatMap d.data ++ d.close p) := by
  induction x with
  | nil =>
    cases p with
    | nil => rfl
    | cons b p =>
      rw [wire,List.reverse_cons,List.map_nil,List.nil_append,Transducer.fromState]
      change ((writer d).fromState (.program none) _).map ([] ++ ·) = _
      rw [pending]
      simp [Dictionary.close,release]
  | cons b x ih =>
    change (writer d).fromState .data (some b :: wire p.reverse x) = _
    rw [Transducer.fromState]
    change ((writer d).fromState .data _).map (d.data b ++ ·) = _
    rw [ih]
    simp

theorem write_all (d : Dictionary) (p x : Word) :
    (writer d).run (wire p x) = some (d.write p.reverse x.reverse) := by
  have h := wrote d p.reverse x
  rw [List.reverse_reverse] at h
  change ((writer d).fromState .data _).map (d.start ++ ·) = _
  rw [h]
  simp [Dictionary.write]

def output (N : Nat) (t : Term) (j : Nat) := reader.run (bits N t j)

/-- Full correctness from the first marker, stability of answers and completeness. -/
def Realizes (N : Nat) (t : Term) (a : Part Word) : Prop :=
  (∀ j, beacon <:+: bits N t j ↔ ∃ y, output N t j = some y) ∧
  (∀ j y, output N t j = some y → y ∈ a ∧ ∀ k ≥ j, output N t k = some y) ∧
  (∀ y, y ∈ a → ∃ j, output N t j = some y)

theorem Realizes.domain {N t a} (h : Realizes N t a) :
    (∃ j, beacon <:+: bits N t j) ↔ a.Dom := by
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨y,e⟩ := (h.1 j).mp hj
    exact (h.2.1 j y e).1.1
  · intro ha
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp ha
    obtain ⟨j,e⟩ := h.2.2 _ hy
    exact ⟨j,(h.1 j).mpr ⟨y,e⟩⟩

theorem Realizes.permanent {N t a} (h : Realizes N t a) (y : Word) :
    (∃ j, ∀ k ≥ j, output N t k = some y) ↔ y ∈ a := by
  constructor
  · rintro ⟨j,hj⟩
    exact (h.2.1 j y (hj j le_rfl)).1
  · intro hy
    obtain ⟨j,e⟩ := h.2.2 _ hy
    exact ⟨j,(h.2.1 j y e).2⟩

theorem realizes {N t} {a : Part Word}
    (h : Computes N t (a.map List.reverse)) : Realizes N t a := by
  refine ⟨fun j => ?_,fun j y hy => ?_,fun y hy => ?_⟩
  · rw [h.1]
    simp [output,read_all,Option.map_eq_some_iff]
  · unfold output at hy
    rw [read_all] at hy
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨hv',hs⟩ := h.2.1 j _ hv
    obtain ⟨z,hz,rfl⟩ := (Part.mem_map_iff _).mp hv'
    refine ⟨by simpa using hz,fun k le => ?_⟩
    rw [output,read_all,hs k le]
    rfl
  · obtain ⟨j,hj⟩ := h.2.2 _ (Part.mem_map _ hy)
    exact ⟨j,by simp [output,read_all,hj]⟩

theorem first_at {N j t} (h : Inner (run N 0 j t) (run N 0 (j+1) t)) :
    Address.First N 0 (run N 0 j t) (run N 0 (j+1) t) := by
  rw [← Address.first_iff,run_succ]
  cases e : contract N 0 (run N 0 j t) with
  | some => rfl
  | none =>
    obtain ⟨p,hp⟩ := Address.sites.mp h.step
    have := stopping N 0 (run N 0 j t)
    rw [e,hp.busy] at this
    contradiction

/-- Both transducers and the order precede all programs and all input words. -/
theorem one_way :
    ∃ (N : Nat) (E : Word → Word → Term) (d : Dictionary),
      (∀ p x, (writer d).run (wire p x) = some (code (E p x))) ∧
      (∀ p x j, Address.First N 0 (run N 0 j (E p x)) (run N 0 (j+1) (E p x))) ∧
      (∀ f : Word →. Word, Partrec f → ∃ p, ∀ x, Realizes N (E p x) (f x)) := by
  obtain ⟨N,E,d,hw,hi,h⟩ := universality
  refine ⟨N,(fun p x => E p.reverse x.reverse),d,
    fun p x => by rw [write_all,hw],fun _ _ _ => first_at (hi _ _ _),?_⟩
  intro f hf
  let g (x : Word) := (f x.reverse).map List.reverse
  have hg : Partrec g := (hf.comp Primrec.list_reverse.to_comp).map
    (Primrec.list_reverse.to_comp.comp Computable.snd).to₂
  obtain ⟨p,hp⟩ := h g hg
  refine ⟨p.reverse,fun x => realizes ?_⟩
  simpa [g] using hp x.reverse

end SerialIO
end DepthS
