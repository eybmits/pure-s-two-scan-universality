import PaperTheorem
import ShieldCopier

/-!
Regular-target reachability for the Live construction in Paper.main.
The input blocks and the prefix are shared across all semidecidable
languages. Only the suffix varies. No output decoder occurs in the statement.

The prefix-code lemmas adapt ShieldDictionary to Live.Store. The separation
theorems reuse the general results from ShieldHardness and ShieldCopier.
-/

namespace LiveRegularTarget
open Shield (cellG)
open Shield.Universal (TM code frame codeApp cf code_cell problem problem_code
  SimpleHard regular_re undecidable)
open Live.Universal (seed test)
abbrev Word := List Bool
open TwoScans TwoScans.Term TwoScans.Automata Turing
open DirectMemory DirectTerminal DirectPost DirectOutput MultiwayFork
open MultiwayObstruction (Reach)
open DirectCertified (symbols)

open DirectS (pair)
open BinaryInput (col digit)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

def encoded (e : Live.Store Q Γ) (m : Mark Q) (xs : List Γ) :=
  code (e.enc (Desc.initial m xs))

def front (e : Live.Store Q Γ) (m : Mark Q) (c : Γ) :=
  frame (s.app (Live.head e.tags ⟨.base,some m,some c,false⟩ false)) ++
  frame (s.app e.lib) ++ cf

theorem encoded_cons (e : Live.Store Q Γ) (m : Mark Q) (c : Γ) (xs : List Γ) (ne : xs ≠ []) :
    encoded e m (c::xs) = front e m c ++ encoded e m xs := by
  cases xs with
  | nil => contradiction
  | cons z zs =>
    change code (pair (Live.head e.tags ⟨.base,some m,some c,false⟩ false)
       (pair e.lib (cellG (e.enc (Desc.initial m (z::zs)))))) = _
    simp only [front,pair,codeApp,code_cell,encoded,List.append_assoc]

theorem encoded_prefix (e : Live.Store Q Γ) (m : Mark Q) (xs tail : List Γ) (ne : tail ≠ []) :
    encoded e m (xs ++ tail) = xs.flatMap (front e m) ++ encoded e m tail := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.cons_append, encoded_cons _ _ _ _ (by simp [ne]),ih,List.flatMap_cons,List.append_assoc]

variable {P : Type} [FinStates P] [DecidableEq P] [Inhabited P]

omit [FinStates P] in
theorem store_layout (e : Live.Store (Physical P) UniversalPost.Cell) :
    ∃ (a : Word) (d : Bool → Word), ∀ p : Word, ∃ b : Word, ∀ x : Word,
      code (e.call (Heap.initial (liftTape (start (P:=P) (BinaryInput.tape p x))))) = a ++ x.reverse.flatMap d ++ b := by
  let m := (liftTape (start (P:=P) ([] : List UniversalPost.Cell))).control
  let hdr := [col true .cons,col false .bit1]
  let d := fun b => front e m (col false (digit b))
  refine ⟨true :: (cf ++ hdr.flatMap (front e m)), d, ?_⟩
  intro p
  let suffix := col false .cons :: p.reverse.map (fun b => col false (digit b))
  refine ⟨encoded e m suffix ++ code (cellG (e.enc (.baseEmpty m))), ?_⟩
  intro x
  let mid := x.reverse.map (fun b => col false (digit b))
  change true :: (code (cellG (e.enc (Desc.initial m (hdr ++ (mid ++ suffix))))) ++
      code (cellG (e.enc (.baseEmpty m)))) = _
  rw [code_cell, ← List.append_assoc hdr mid suffix]
  change true :: (cf ++ encoded e m ((hdr ++ mid) ++ suffix) ++ _) = _
  rw [encoded_prefix _ _ _ _ (by simp [suffix]),List.flatMap_append]
  simp only [mid,List.flatMap_map,List.cons_append,List.append_assoc]
  rfl

theorem layout (M : TM P) :
    ∃ (a : Word) (d : Bool → Word), ∀ p : Word, ∃ b : Word, ∀ x : Word,
      code (seed M p x) = a ++ x.reverse.flatMap d ++ b := by
  exact store_layout (Live.store (symbols P) (extend (instruction M)) default)

/-- The same two input blocks and fixed prefix work for every semidecidable
language. Finite reachability agrees with eventual permanent detection on
every admissible sweep and on every development-fair path. -/
def Uniform (E : Word → Word → Term) (A : Term → Prop) : Prop :=
  ∃ (a : Word) (d : Bool → Word), ∀ R : Word → Prop, REPred R →
    ∃ p b : Word, ∀ x : Word,
      code (E p x) = a ++ x.reverse.flatMap d ++ b ∧
      (R x ↔ ∃ t, Reach (E p x) t ∧ A t) ∧
      (∀ s : Shield.Sweep, R x ↔ ∃ n, ∀ k, A (s.atTime (n+k) (E p x))) ∧
      (∀ g : Nat → Term, g 0 = E p x → (∀ i, Reach (g i) (g (i+1))) →
        Shield.DevelopmentFair g → (R x ↔ ∃ n, ∀ j ≥ n, A (g j)))

theorem Uniform.hard {E : Word → Word → Term} {A : Term → Prop}
    (h : Uniform E A) : SimpleHard A := by
  obtain ⟨a,d,h⟩ := h
  intro R hr
  obtain ⟨p,b,hpb⟩ := h R hr
  have fd : Primrec d :=
    (Primrec.cond Primrec.id (Primrec.const (d true)) (Primrec.const (d false))).of_eq
      fun t => by cases t <;> rfl
  have md : Primrec (fun x : Word => x.reverse.flatMap d) :=
    Primrec.list_flatMap Primrec.list_reverse (fd.comp Primrec.snd).to₂
  refine ⟨fun x => a ++ x.reverse.flatMap d ++ b,
    Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const a) md)
      (Primrec.const b), ⟨a,b,d,fun _ => rfl⟩, ?_⟩
  intro x
  change R x ↔ problem A (a ++ x.reverse.flatMap d ++ b)
  rw [← (hpb x).1,problem_code]
  exact (hpb x).2.1

open Shield.Universal.Copier (Context coded orbit splitTarget no_wrapper no_splitting)
set_option linter.style.haveILetI false in
theorem main :
    ∃ (P : Type) (fp : FinStates P) (dp : DecidableEq P)
      (st : Inhabited P) (M : @TM0.Machine UniversalPost.Cell P st),
      letI := fp; letI := dp; letI := st
      let A := test P
      Regular A ∧ (∀ t u, Live.prune t = Live.prune u → (A t ↔ A u)) ∧
      Uniform (seed M) A ∧ REPred (problem A) ∧ ¬ ComputablePred (problem A) ∧
      (∀ (C : Context) (D : Term → Prop), Regular D → ¬ (problem A ≤₀ coded (orbit C D))) ∧
      (∀ D : Term → Prop, Regular D → ¬ (problem A ≤₀ coded (splitTarget D))) := by
  obtain ⟨P,fp,dp,st,M,ok⟩ := Paper.main
  letI := fp
  letI := dp
  letI := st
  obtain ⟨reg,prune,_,sim⟩ := ok
  have unif : Uniform (seed M) (test P) := by
    obtain ⟨a,d,lay⟩ := layout M
    refine ⟨a,d,?_⟩
    intro R hr
    let f : Word →. Word := fun x => Part.assert (R x) fun _ => Part.some []
    have hf : Partrec f := by
      unfold REPred at hr
      apply (hr.map (Computable.const ([]:List Bool)).to₂).of_eq
      intro x
      exact Part.ext (by intro y; simp [f,Part.mem_map_iff,Part.mem_assert_iff])
    obtain ⟨p,hp⟩ := sim f hf
    obtain ⟨b,hb⟩ := lay p
    refine ⟨p,b,?_⟩
    intro x
    have dom : R x ↔ ∃ t, Reach (seed M p x) t ∧ test P t := by
      rw [(hp x).1]
      simp [f,Part.mem_assert_iff]
    refine ⟨hb x,dom,fun s => dom.trans (Live.Universal.test_sweep M p x s),?_⟩
    intro g z advance fair
    refine ⟨fun r => Live.Universal.test_fair M p x g z advance fair (dom.mp r),?_⟩
    rintro ⟨n,k⟩
    have reach : Reach (seed M p x) (g n) := by
      rw [← z]
      clear k
      induction n with
      | zero => exact .refl
      | succ i ih => exact ih.trans (advance i)
    exact dom.mpr ⟨_,reach,k n le_rfl⟩
  exact ⟨P,fp,dp,st,M,reg,prune,unif,regular_re reg,undecidable unif.hard,
    fun C _ h => no_wrapper unif.hard C h,fun _ h => no_splitting unif.hard h⟩

end LiveRegularTarget
