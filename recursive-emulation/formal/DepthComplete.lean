import DepthRE
import Mathlib.Computability.Halting

/-! A single ten-bit substring in the prefix notation of a pure S term
has a computably enumerable complete eventual-occurrence problem. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Automata
open Live.Stream (Token)
open Shield.Universal (code code_prefix)

open Shield.Universal (code_inj)

def Hit (N : Nat) (w : Word) : Prop :=
  ∃ t, code t=w ∧ ∃ j, beacon <:+: bits N t j

theorem hit_code (N : Nat) (t : Term) :
    Hit N (code t) ↔ ∃ j, beacon <:+: bits N t j := by
  constructor
  · rintro ⟨v,h,r⟩
    cases code_inj h
    exact r
  · exact fun h => ⟨t,rfl,h⟩

theorem hit_re (N : Nat) : REPred (Hit N) := by
  refine (regular_re N regular_alarm).of_eq fun w => ?_
  simp only [problem,Hit,bits,literal]

def Hard (N : Nat) (d : Dictionary) :=
  ∀ R : Word → Prop, REPred R → ∃ p, ∀ x, R x ↔ Hit N (d.write p x)

theorem one_dictionary : ∃ N d, Hard N d := by
  obtain ⟨N,E,d,write,_,all⟩ := universality
  refine ⟨N,d,fun R hr => ?_⟩
  let f : Word →. Word := fun x => Part.assert (R x) fun _ => Part.some []
  have hf : Partrec f := by
    unfold REPred at hr
    apply (hr.map (Computable.const ([]:Word)).to₂).of_eq
    intro x
    exact Part.ext (by intro y; simp [f,Part.mem_map_iff,Part.mem_assert_iff])
  obtain ⟨p,hp⟩ := all f hf
  refine ⟨p,fun x => ?_⟩
  rw [←write,hit_code,(hp x).domain]
  exact ⟨fun h => ⟨h,trivial⟩,fun h => h.choose⟩

theorem Hard.lift {N d} (h : Hard N d) {α : Type} [Primcodable α] [Inhabited α]
    {R : α → Prop} (hr : REPred R) :
    ∃ g : α → Word, Primrec g ∧ ∀ x, R x ↔ Hit N (g x) := by
  let encode (x : α) := (List.range (Encodable.encode x)).map fun _ => false
  let read (l : Word) := (Encodable.decode (α := α) l.length).getD default
  have wr : Primrec encode := Primrec.list_map (Primrec.list_range.comp Primrec.encode)
    (Primrec.const false).to₂
  have pr : Primrec read := Primrec.option_getD.comp (Primrec.decode.comp Primrec.list_length)
    (Primrec.const default)
  have he (x : α) : read (encode x) = x := by simp [read,encode]
  obtain ⟨p,red⟩ := h (fun l => R (read l)) (Partrec.comp hr pr.to_comp)
  refine ⟨_,(d.primitive p).comp wr,fun x => ?_⟩
  simpa only [he] using red (encode x)

theorem Hard.undecidable {N d} (h : Hard N d) : ¬ ComputablePred (Hit N) := by
  intro c
  obtain ⟨g,k,r⟩ := h.lift (ComputablePred.halting_problem_re 0)
  exact ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible ⟨g,k.to_comp,r⟩ c)

theorem re_complete :
    ∃ N d, REPred (Hit N) ∧ Hard N d ∧
      (∀ R : Nat → Prop, REPred R → ∃ g : Nat → Word, Primrec g ∧ ∀ x, R x ↔ Hit N (g x)) ∧
      ¬ComputablePred (Hit N) := by
  obtain ⟨N,d,h⟩ := one_dictionary
  exact ⟨N,d,hit_re N,h,fun _ hr => h.lift hr,h.undecidable⟩

end DepthS
