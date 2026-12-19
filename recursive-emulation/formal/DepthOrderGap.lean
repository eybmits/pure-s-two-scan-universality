import DepthHeadRegular
import DepthComplete
import ShieldCopier

/-! A change of order on the very same inputs, with no change of rewrite rule.
On the serial order one fixed ten-bit factor is undecidable. On the usual
leftmost-outermost order every fixed regular test is primitive recursive. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
open TwoScans.Automata
namespace Head
open Live.HeadOrder (run)
local notation "lo" => Live.HeadOrder.contract

open Shield.Universal (code code_inj)
open Shield.Universal.Copier (coded coded_pr)
open Live.Stream (origin)

def Compiled (t : Term) : Prop := ∃ (α β : Type) (_ : DecidableEq α) (_ : DecidableEq β)
    (d : Device α β) (x : Tape α β), d.seed x=t

def test (P : Term → Prop) (t : Term) := ∃ i, P (Live.HeadOrder.run t i)

theorem primitive {I : Type} [Primcodable I] (E : I → Term)
    (dom : ∀ i, Compiled (E i)) (w : Primrec (fun i => code (E i)))
    {P : Term → Prop} (hp : Regular P) : PrimrecPred (fun i => test P (E i)) := by
  obtain ⟨L,hL,r⟩ := eventual_regular hp
  refine ((coded_pr hL).comp w).of_eq fun i => ?_
  obtain ⟨α,β,a,b,d,x,e⟩ := dom i
  let _ := a
  let _ := b
  rw [←e]
  change coded L (code (d.seed x)) ↔ _
  rw [test,← r d x]
  constructor
  · rintro ⟨t,h,g⟩
    exact code_inj h ▸ g
  · exact fun g => ⟨_,rfl,g⟩

abbrev Program := Nat.Partrec.Code

def data (c : Program) := (List.range (Encodable.encode c)).map fun _ => false
def read (w : Word) := (Encodable.decode (α:=Program) w.length).getD default

theorem data_pr : Primrec data :=
  Primrec.list_map (Primrec.list_range.comp Primrec.encode) (Primrec.const false).to₂
theorem read_pr : Primrec read :=
  Primrec.option_getD.comp (Primrec.decode.comp Primrec.list_length) (Primrec.const default)
theorem cancel (c : Program) : read (data c) = c := by simp [data,read]

set_option linter.style.haveILetI false in
/-- The order-independent syntax of the initial terms is primitive recursive
in the index. The negative result allows the regular detector to change. -/
theorem separation :
    ∃ (N : Nat) (E : Program → Term),
      Primrec (fun c => code (E c)) ∧ (∀ c, Compiled (E c)) ∧
      (∀ c, (∃ i, beacon <:+: bits N (E c) i) ↔ (c.eval 0).Dom) ∧
      (∀ c i, slide (code (Live.HeadOrder.run (E c) i)) = []) ∧
      ∀ P, Regular P → PrimrecPred (fun c => test P (E c)) ∧
        ¬ (∀ c, test P (E c) ↔ (c.eval 0).Dom) := by
  obtain ⟨A,fa,da,q,M,dom,out⟩ := FiniteUniversalPost.finite_universal
  letI := fa
  letI := da
  letI : Inhabited A := ⟨q⟩
  let R (w : Word) := ((read w).eval 0).Dom
  have hr : REPred R := Partrec.comp (ComputablePred.halting_problem_re 0) read_pr.to_comp
  let F : Word →. Word := fun x => Part.assert (R x) fun _ => Part.some []
  have hf : Partrec F := by
    unfold REPred at hr
    apply (hr.map (Computable.const ([]:Word)).to₂).of_eq
    intro x
    exact Part.ext (by intro y; simp [F,Part.mem_map_iff,Part.mem_assert_iff])
  obtain ⟨p,hp⟩ := universal_for M dom out F hf
  let E (c : Program) := input M p (data c)
  obtain ⟨d,h⟩ := fixed_layout M
  have write : Primrec (fun c => code (E c)) :=
    ((d.primitive p).comp data_pr).of_eq fun c => (h p _).symm
  have ok (c) : Compiled (E c) :=
    ⟨_,_,_,_,(book M).device,origin A p (data c),rfl⟩
  refine ⟨(book M).slots,E,write,ok,fun c => ?_,fun c i => ?_,fun P reg => ?_⟩
  · rw [show E c = input M p (data c) from rfl,(hp (data c)).domain]
    have aux : (F (data c)).Dom ↔ R (data c) :=
      ⟨fun h => h.choose,fun r => ⟨r,trivial⟩⟩
    simpa [R,cancel] using aux
  · exact (silent (book M).device (origin A p (data c)) i).2.1
  · have a := primitive E ok write reg
    exact ⟨a,fun e => ComputablePred.halting_problem 0 (a.of_eq e).computablePred⟩

end Head
end DepthS
