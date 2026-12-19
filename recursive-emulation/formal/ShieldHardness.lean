import ShieldDictionary
import ShieldRegular
import ShieldRE
import Mathlib.Computability.Halting

/-! A single regular language L suffices. For each c.e. binary language the
reduction uses only a reverse scan and constant word substitution. -/
namespace Shield.Universal
open TwoScans TwoScans.Term TwoScans.Automata Turing
open DirectMemory DirectTerminal DirectPost DirectOutput MultiwayFork
open MultiwayObstruction (Reach)
open MultiwayProduct (History)
open DirectCertified (symbols)

variable {P : Type} [FinStates P] [DecidableEq P] [Inhabited P]

def signal {Q : Type} : Phase Q → Bool
  | .signal => true
  | _ => false

def target (P : Type) [FinStates P] [DecidableEq P] :=
  accepts (symbols P) signal

theorem seeded_test {M : TM P} {p x : List Bool} {t : Term}
    (rt : Reach (seed M p x) t) : target P t ↔ ∃ y, returned P t y := by
  unfold seed at rt
  unfold target
  rw [accepts_iff signal rt]
  have ok (q : Phase (Control P)) : signal q = true ↔ q = .signal := by
    cases q <;> simp [signal]
  constructor
  · rintro ⟨w,c,h,hc⟩
    exact ⟨_,w,c,h,(ok _).mp hc,rfl⟩
  · rintro ⟨y,w,c,h,hc,_⟩
    exact ⟨w,c,h,(ok _).mpr hc⟩

def SimpleHard (L : Term → Prop) : Prop :=
  ∀ R : List Bool → Prop, REPred R →
    ∃ (g : List Bool → List Bool), Primrec g ∧
      (∃ (a b : List Bool) (d : Bool → List Bool), ∀ x : List Bool,
        g x = a ++ x.reverse.flatMap d ++ b) ∧
      ∀ x, R x ↔ problem L (g x)

set_option linter.style.haveILetI false in
theorem one_fixed_target : ∃ L, Regular L ∧ SimpleHard L := by
  obtain ⟨P,fp,dp,st,M,univ⟩ := all_functions
  letI := fp
  letI := dp
  letI := st
  refine ⟨target P, accepts_regular _ _, ?_⟩
  intro R hr
  let f : List Bool →. List Bool := fun x => Part.assert (R x) fun _ => Part.some []
  have hf : Partrec f := by
    unfold REPred at hr
    apply (hr.map (Computable.const ([]:List Bool)).to₂).of_eq
    intro x
    exact Part.ext (by intro y; simp [f,Part.mem_map_iff,Part.mem_assert_iff])
  obtain ⟨p,hp⟩ := univ f hf
  refine ⟨_,primitive M p,dictionary M p,?_⟩
  intro x
  rw [problem_code]
  constructor
  · intro hx
    obtain ⟨t,rt,ht⟩ := (hp x []).mpr (by simp [f,Part.mem_assert_iff,hx])
    exact ⟨t,rt,(seeded_test rt).mpr ⟨_,ht⟩⟩
  · rintro ⟨t,rt,ht⟩
    obtain ⟨y,hy⟩ := (seeded_test rt).mp ht
    exact ((Part.mem_assert_iff).mp ((hp x y).mp ⟨t,rt,hy⟩)).choose

theorem lift_reduction {L} (h : SimpleHard L) {α : Type} [Primcodable α] [Inhabited α]
    {R : α → Prop} (hr : REPred R) :
    ∃ g : α → List Bool, Primrec g ∧ ∀ x, R x ↔ problem L (g x) := by
  let write (x : α) := (List.range (Encodable.encode x)).map fun _ => false
  let parse (l : List Bool) := (Encodable.decode (α := α) l.length).getD default
  have wr : Primrec write := Primrec.list_map (Primrec.list_range.comp Primrec.encode)
    (Primrec.const false).to₂
  have pr : Primrec parse := Primrec.option_getD.comp (Primrec.decode.comp Primrec.list_length)
    (Primrec.const default)
  have he (x : α) : parse (write x) = x := by simp [parse,write]
  obtain ⟨g,hg,_,hg'⟩ := h (fun l => R (parse l)) (Partrec.comp hr pr.to_comp)
  refine ⟨_,hg.comp wr,fun x => ?_⟩
  simpa only [he] using hg' (write x)

theorem undecidable {L} (h : SimpleHard L) : ¬ ComputablePred (problem L) := by
  intro c
  obtain ⟨g,k,r⟩ := lift_reduction h (ComputablePred.halting_problem_re 0)
  exact ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible ⟨g,k.to_comp,r⟩ c)


theorem re_complete :
    ∃ L : Term → Prop, Regular L ∧ REPred (problem L) ∧ SimpleHard L ∧
       (∀ R : ℕ → Prop, REPred R → ∃ g : ℕ → List Bool,
          Primrec g ∧ ∀ x, R x ↔ problem L (g x)) ∧ ¬ComputablePred (problem L) := by
  obtain ⟨L,h,k⟩ := one_fixed_target
  exact ⟨L,h,regular_re h,k,fun _ hr => lift_reduction k hr,undecidable k⟩

end Shield.Universal
