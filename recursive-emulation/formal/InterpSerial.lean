import InterpAdequate
import DepthOneWay

/-! Composition with the serial pure-S theorem. The word function is
specified by finite guest derivations independently of S and of the
40-state interpreter. Only this semantic specification uses choice. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)
open Shield.Universal (code)
open TwoScans (Term)

variable {n : Nat}

noncomputable def answer (g : Guest n) (q : Fin n) (x : Stacks) : Part Bits :=
  ⟨∃ y, Result g q x y,fun h => Classical.choose h⟩

theorem mem_answer (g : Guest n) (q : Fin n) (x : Stacks) (y : Bits) :
    y ∈ answer g q x ↔ Result g q x y := by
  constructor
  · rintro ⟨h,rfl⟩
    exact Classical.choose_spec h
  · intro h
    have d : ∃ z, Result g q x z := ⟨_,h⟩
    exact ⟨d,deterministic (Classical.choose_spec d) h⟩

def raw (t : Config) (j : Nat) := code (machine.table.snapshot t j)

theorem marker (t : Config) (j : Nat) :
    beacon <:+: raw t j ↔ Token.stop ∈ samples (machine.trace t) (machine.table.doneCount t j) := by
  rw [← machine.exact,slide_iff]; rfl

theorem from_table {A : Part Bits} {t : Config}
    (pr : ∀ y, y ∈ A → Gives t y)
    (rf : ∀ i, out (clock step i t)=.stop → A.Dom) :
    Computes machine.table.slots (machine.table.seed t) A := by
  have on_stop (j : Nat) (m : beacon <:+: raw t j) :
      ∃ y, y ∈ A ∧ decode (raw t j)=some y := by
    obtain ⟨i,_,h⟩ := (machine.emits t j).mp m
    obtain ⟨y,r⟩ := Part.dom_iff_mem.mp (rf i h)
    refine ⟨y,r,?_⟩
    rw [decode,raw,machine.exact]
    exact first_stop (g:=machine.trace t) (pr y r) ((marker t j).mp m)
  have observed (j) (y) (a : decode (raw t j)=some y) : beacon <:+: raw t j := by
    rw [decode,raw,machine.exact] at a
    exact (marker t j).mpr (parse_stop a)
  refine ⟨fun j => ⟨?_,fun ⟨y,h⟩ => observed j y h⟩,?_,?_⟩
  · intro m
    obtain ⟨y,_,h⟩ := on_stop j m
    exact ⟨y,h⟩
  · intro j y a
    change decode (raw t j)=some y at a
    obtain ⟨v,h,e⟩ := on_stop j (observed j y a)
    have vy := Option.some.inj (e.symm.trans a)
    subst v
    refine ⟨h,fun k le => ?_⟩
    change decode (raw t k) = some y
    rw [decode,raw,machine.exact] at a ⊢
    exact parse_persistent (samples_mono (machine.table.count_mono t le)) a
  · intro y h
    obtain ⟨i,read⟩ := parse_total (g:=machine.trace t) (pr y h)
    obtain ⟨j,e,_⟩ := machine.table.exact_arrival t i
    refine ⟨j,?_⟩
    change decode (raw t j)=some y
    rw [decode,raw,machine.exact,e]
    exact read

theorem computes {g : Guest n} {q : Fin n} {x : Stacks} {t : Config}
    (f : Represents g q x t) :
    Computes machine.table.slots (machine.table.seed t) (answer g q x) :=
  from_table (fun _ h => produce ((mem_answer ..).mp h) f)
    (fun _ s => reflects f s)

theorem ordered (t : Config) (j : Nat) : Address.First 162 0
    (run 162 0 j (machine.table.seed t)) (run 162 0 (j+1) (machine.table.seed t)) := by
  rw [← dimensions.2.2]
  exact SerialIO.first_at (innermost (machine.table.all_steps t j).1)

def seed (g : Guest n) (xs : Bits) := machine.table.seed (initial g xs)

variable (g : Guest (n+1)) (xs : Bits)

theorem serial : Computes 162 (seed g xs) (answer g 0 (load xs)) := by
  rw [← dimensions.2.2]
  exact computes (initial_ok g xs)

theorem first (j : Nat) : Address.First 162 0
    (run 162 0 j (seed g xs)) (run 162 0 (j+1) (seed g xs)) := by
  exact ordered _ _

theorem halts : (∃ j, beacon <:+: bits 162 (seed g xs) j) ↔
    ∃ y, Result g 0 (load xs) y := (serial g xs).domain

theorem returns (y : Bits) :
    (∃ j, ∀ k ≥ j, decode (bits 162 (seed g xs) k)=some y) ↔
      Result g 0 (load xs) y :=
  ((serial g xs).permanent y).trans (mem_answer ..)

end DepthS.Interpreter
