import InterpFixed

/-! Every computably enumerable set can be read with one fixed order
and one fixed block per data bit. Even repetition of a single block
suffices for natural number inputs. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)
open TwoScans TwoScans.Automata TwoScans.UniversalPost
open DirectPost (Control instruction view eval_tape)
open DirectOutput (SourceTape)
open DirectTerminal (signalTape)
open Live.Stream (Matches frame source observed)
open Shield.Universal (TM)
open Turing.PartrecToTM2 (K')
open Macro
namespace Post
variable {P : Type} [Inhabited P]

open Shield.Universal (code)
open TwoScans (Term)

theorem recognizer {R : Bits → Prop} (hr : REPred R) :
    ∃ f : Bits →. Bits, Partrec f ∧ ∀ x, (f x).Dom ↔ R x := by
  let f : Bits →. Bits := fun x => Part.assert (R x) fun _ => Part.some []
  refine ⟨f,?_,fun _ => ⟨fun h => h.choose,fun h => ⟨h,trivial⟩⟩⟩
  unfold REPred at hr
  apply (hr.map (Computable.const ([]:Bits)).to₂).of_eq
  intro x
  exact Part.ext (by intro y; simp [f,Part.mem_map_iff,Part.mem_assert_iff])

theorem hardness :
    ∃ h, ∀ R : Bits → Prop, REPred R → ∃ p, ∀ x, R x ↔ Hit 162 (spelled h p x) := by
  obtain ⟨h,E,w,_,univ⟩ := universal
  refine ⟨h,fun R hr => ?_⟩
  obtain ⟨f,hf,dom⟩ := recognizer hr
  obtain ⟨p,hp⟩ := univ f hf
  refine ⟨p,fun x => ?_⟩
  have eq := w p x
  rw [substitution] at eq
  rw [Option.some.inj eq,hit_code,(hp x).domain,dom]

def repeated (a : Bits) (n : Nat) :=
  a ++ (List.replicate n (bitCode false)).flatten ++ back

theorem repeated_eq (h p : Bits) (n : Nat) :
    spelled h p (List.replicate n false) =
    repeated (h ++ p.flatMap bitCode ++ sepCode) n := by
  unfold spelled repeated
  have eq : (List.replicate n false).flatMap bitCode =
      (List.replicate n (bitCode false)).flatten := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,ih]
  rw [eq]

theorem unary {R : Nat → Prop} (hr : REPred R) :
    ∃ a : Bits, ∀ n : Nat, R n ↔ Hit 162 (repeated a n) := by
  obtain ⟨h,univ⟩ := hardness
  obtain ⟨p,hp⟩ := univ (fun w => R w.length) (Partrec.comp hr Primrec.list_length.to_comp)
  refine ⟨h ++ p.flatMap bitCode ++ sepCode,fun n => ?_⟩
  simpa only [List.length_replicate,repeated_eq] using hp (List.replicate n false)

theorem lift {α : Type} [Primcodable α] [Inhabited α]
    {R : α → Prop} (hr : REPred R) :
    ∃ g : α → Bits, Primrec g ∧ ∀ x, R x ↔ Hit 162 (g x) := by
  let encode (x : α) := (List.range (Encodable.encode x)).map fun _ => false
  let read (l : Bits) := (Encodable.decode (α := α) l.length).getD default
  have wr : Primrec encode := Primrec.list_map (Primrec.list_range.comp Primrec.encode)
    (Primrec.const false).to₂
  have pr : Primrec read := Primrec.option_getD.comp (Primrec.decode.comp Primrec.list_length)
    (Primrec.const default)
  have he (x : α) : read (encode x) = x := by simp [read,encode]
  obtain ⟨h,univ⟩ := hardness
  obtain ⟨p,red⟩ := univ (fun l => R (read l)) (Partrec.comp hr pr.to_comp)
  refine ⟨_,(primitive h p).comp wr,fun x => ?_⟩
  simpa only [he] using red (encode x)

theorem complete :
    REPred (Hit 162) ∧
    (∀ R : Nat → Prop, REPred R → ∃ g : Nat → Bits, Primrec g ∧ ∀ x, R x ↔ Hit 162 (g x)) ∧
    ¬ComputablePred (Hit 162) := by
  refine ⟨hit_re _,fun _ hr => lift hr,fun h => ?_⟩
  obtain ⟨g,k,r⟩ := lift (ComputablePred.halting_problem_re 0)
  exact ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible ⟨g,k.to_comp,r⟩ h)

end Post
end DepthS.Interpreter
