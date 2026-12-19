import LiveOrbit
import ShieldRun
namespace Live.Universal
open TwoScans TwoScans.Term TwoScans.Automata Turing
open DirectMemory DirectTerminal DirectPost DirectOutput MultiwayFork
open MultiwayObstruction (Reach)
open DirectCertified (symbols)
open Shield.Universal (TM)
variable {P : Type} [FinStates P] [DecidableEq P] [Inhabited P]

def seed (M : TM P) (p x : List Bool) : Term :=
  input (symbols P) (extend (instruction M)) default (liftTape (start (BinaryInput.tape p x)))

theorem linear (M : TM P) :
    ∃ a b, ∀ p x, size (seed M p x) ≤ a + b*(p.length+x.length) := by
  obtain ⟨a,b,cap⟩ := Live.linear_size (store (symbols P) (extend (instruction M)) default)
  refine ⟨a+b*3,b,?_⟩
  intro p x
  have z := cap (liftTape (start (P:=P) (BinaryInput.tape p x)))
  simpa [seed,input,node,liftTape,start,BinaryInput.tape_size,Nat.mul_add,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using z

def returned (P : Type) [FinStates P] [DecidableEq P] (t : Term) (y : List Bool) : Prop :=
  ∃ i c, query (symbols P) t i = some c ∧ c.control.state = .signal ∧
    DirectCertified.outputBits c = y

def outputs (P : Type) [FinStates P] [DecidableEq P] (t : Term) : List (List Bool) :=
  (List.range (size t)).filterMap fun i => do
    let c ← query (symbols P) t i
    if c.control.state = .signal then some (DirectCertified.outputBits c) else none

omit [Inhabited P] in
theorem outputs_iff (t : Term) (y : List Bool) :
    y ∈ outputs P t ↔ returned P t y := by
  unfold outputs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i,_,hit⟩
    obtain ⟨c,q,h⟩ := Option.bind_eq_some_iff.mp hit
    split at h
    · exact ⟨i,c,q,by assumption,Option.some.inj h⟩
    · contradiction
  · rintro ⟨i,c,q,h,rfl⟩
    refine ⟨i,List.mem_range.mpr (query_bound _ q),?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨c,q,ite_eq_left h⟩

theorem via_clock (M : TM P) (a : SourceTape P) (y : List Bool) :
    (∃ t, Reach (input (symbols P) (extend (instruction M)) default a) t ∧ returned P t y) ↔
    ∃ i, let v := clock (DirectTerminal.step (instruction M)) i a
         v.control.state = .signal ∧ DirectCertified.outputBits v = y := by
  constructor
  · rintro ⟨t,rt,i,c,h,hs,hb⟩
    have r : clock (DirectTerminal.step (instruction M)) i a = c :=
      query_sound _ _ _ _ rt h
    exact ⟨i,by rw [r]; exact ⟨hs,hb⟩⟩
  · rintro ⟨i,hs,hb⟩
    obtain ⟨t,rt,h⟩ := (exact_reach (symbols P) (extend (instruction M)) default a i _).mpr rfl
    exact ⟨t,rt,i,_,h,hs,hb⟩

theorem via_sweep (M : TM P) (p x y : List Bool) (f : Shield.Sweep) :
    (∃ t, Reach (seed M p x) t ∧ returned P t y) ↔
      ∃ n, ∀ k, returned P (f.atTime (n+k) (seed M p x)) y := by
  constructor
  · unfold seed
    rw [via_clock]
    rintro ⟨i,hs,hb⟩
    obtain ⟨n,k⟩ := read_prefix (symbols P) (extend (instruction M)) default
      (liftTape (start (BinaryInput.tape p x))) f i
    exact ⟨n,fun j => ⟨i,_,k j i le_rfl,hs,hb⟩⟩
  · rintro ⟨n,k⟩
    exact ⟨_,f.later _ _,k 0⟩

set_option linter.style.haveILetI false
theorem all_functions :
    ∃ (P : Type) (fp : FinStates P) (dp : DecidableEq P) (st : Inhabited P)
      (M : @TM0.Machine UniversalPost.Cell P st), letI := fp; letI := dp; letI := st
      ∀ f : List Bool →. List Bool, Partrec f → ∃ p : List Bool, ∀ x y,
        (∃ t, Reach (seed M p x) t ∧ returned P t y) ↔ y ∈ f x := by
  obtain ⟨P,fp,dp,st,M,univ⟩ := Shield.Universal.all_functions
  letI := fp
  letI := dp
  letI := st
  refine ⟨P,fp,dp,st,M,?_⟩
  intro f hf
  obtain ⟨p,hp⟩ := univ f hf
  refine ⟨p,fun x y => ?_⟩
  rw [← hp x y]
  unfold seed Shield.Universal.seed
  rw [via_clock,Shield.Universal.via_clock]
end Live.Universal
