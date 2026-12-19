import InterpPost

/-! Composition with the finite universal source, including the
output convention, nontermination and the numerical order parameter. -/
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

open Turing
open Nat.Partrec (Code)
variable [FinStates P] [DecidableEq P]
variable (M : TM P)

def initial (p x : Bits) := (compile M).init (BinaryInput.tape p x)
def seed (p x : Bits) := machine.table.seed (initial M p x)

variable (dom : ∀ (c : Code) (n : Nat), (TM0.eval M (tapeInput c n)).Dom ↔ (c.eval n).Dom)
variable (output : ∀ (c : Code) (n m : Nat) t,
    m ∈ c.eval n → t ∈ TM0.eval M (tapeInput c n) → Outputs t m)

include dom output in
theorem simulate {f : Bits →. Bits} (c : Code)
    (pg : ∀ w, c.eval (StringCoding.pack w)=(f w).map StringCoding.pack)
    (x : Bits) : Computes 162 (seed M (BinaryInput.program c) x) (f x) := by
  rw [← dimensions.2.2]
  unfold seed initial
  rw [BinaryInput.source_tape]
  have at0 := (compile M).loaded (tapeInput c (StringCoding.pack x))
  apply from_table
  · intro y h
    have src : StringCoding.pack y ∈ c.eval (StringCoding.pack x) := by
      rw [pg]
      exact Part.mem_map _ h
    obtain ⟨r,hr⟩ := Part.dom_iff_mem.mp ((dom c _).mpr src.1)
    obtain ⟨v,hv,eq⟩ := (eval_tape M _ _).mp hr
    subst r
    obtain ⟨z,a,b⟩ := (compile M).atEnd (w:=v) at0 hv
    exact a.gives (report M (v:=v) b (output c _ _ _ src hr))
  · intro i e
    obtain ⟨v,hv⟩ := (compile M).reflect (i:=i) at0 e
    have h := (eval_tape M (tapeInput c (StringCoding.pack x)) (view v).right₀).mpr ⟨v,hv,rfl⟩
    have k := (dom c _).mp h.1
    rw [pg] at k
    exact k

include dom output in
theorem all (f : Bits →. Bits) (hf : Partrec f) :
    ∃ p, ∀ x, Computes 162 (seed M p x) (f x) := by
  obtain ⟨c,pg⟩ := StringCoding.program hf
  exact ⟨BinaryInput.program c,simulate M dom output c pg⟩

include dom output in
theorem oneWay (f : Bits →. Bits) (hf : Partrec f) :
    ∃ p, ∀ x, SerialIO.Realizes 162 (seed M p x) (f x) := by
  have hg : Partrec (fun x => (f x).map List.reverse) :=
    hf.map (Primrec.list_reverse.to_comp.comp Computable.snd).to₂
  obtain ⟨p,hp⟩ := all M dom output _ hg
  exact ⟨p,fun x => SerialIO.realizes (hp x)⟩

end Post
end DepthS.Interpreter
