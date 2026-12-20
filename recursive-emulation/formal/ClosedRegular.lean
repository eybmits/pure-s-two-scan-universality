import ClosedUniversal

/-! Regularity of eventual detection for the explicit 21-state loader. -/
namespace DepthS.Interpreter.ClosedLO
open TwoScans TwoScans.Automata
open SpineRegular (Recognizable)
open SpineOrbit (Reader)
open SpineUniversal (reader)

def send (a : Sym) : Bits := (Macro.letter source.alpha (some a)).reverse
def prefixBits (p : Bits) := (Sym.dot :: Explicit.unpack 0 p).flatMap send
def digit (b : Bool) := (Post.data b).flatMap send
def ending := Post.endWord.flatMap send

theorem form (p x : Bits) :
    bits p x = prefixBits p ++ (x.flatMap digit ++ ending) := by
  rw [bits,tape,Macro.store,List.reverse_flatMap,List.map_reverse,List.reverse_reverse,
    List.flatMap_map]
  simp only [prefixBits,ending,List.flatMap_cons,List.flatMap_append,List.flatMap_assoc,
    List.append_assoc]
  rfl

def event (P : Term → Prop) (p x : Bits) :=
  ∃ i, P (Live.HeadOrder.run (seed p x) i)

variable {Q : Type} [Fintype Q] [DecidableEq Q] (A : Reader Q)
open SpineRegular (empty acceptAt)

theorem fold (x : Bits) (a : SpineOrbit.State Q) :
    (x.flatMap digit).foldr (SpineRegular.prepend A) a =
    x.foldr (fun b t => (digit b).foldr (SpineRegular.prepend A) t) a := by
  induction x with
  | nil => rfl
  | cons b x ih => rw [List.flatMap_cons,List.foldr_append,ih]; rfl

theorem regular {P : Term → Prop} (hp : Regular P) (p : Bits) :
    Recognizable (event P p) := by
  classical
  obtain ⟨R,states,B,g,h⟩ := hp
  let : Fintype R := Fintype.ofList states.enum states.covers
  let D : Reader R := ⟨B.leaf,B.fork⟩
  have eq (t) : D.read t = B.run t := by
    induction t with
    | s => rfl
    | app a b ha hb => rw [Reader.read,ha,hb]; rfl
  refine ⟨SpineOrbit.State R,inferInstance,fun b t => (digit b).foldr (SpineRegular.prepend D) t,
    ending.foldr (SpineRegular.prepend D) (empty D),
    fun t => acceptAt D g true ((prefixBits p).foldr (SpineRegular.prepend D) t),?_⟩
  intro x
  have e := SpineRegular.detects D g true (bits p x)
  rw [form,List.foldr_append,List.foldr_append,fold] at e
  simp only [eq,h] at e
  rw [event,seed,form]
  exact e

theorem separation :
    ∃ p : Bits,
      (∀ c : SpineRegular.Program,
        (∃ i, (reader program (Live.HeadOrder.run (seed p (SpineRegular.data c)) i)).isSome=true)
          ↔ (c.eval 0).Dom) ∧
      (∀ P : Term → Prop, Regular P → ¬ (∀ c : SpineRegular.Program,
        event P p (SpineRegular.data c) ↔ (c.eval 0).Dom)) := by
  obtain ⟨p,h⟩ := functions _ SpineRegular.challenge_pr
  refine ⟨p,fun c => (SpineUniversal.domain program (h _)).trans (SpineRegular.challenge_dom c),
    fun P reg bad => ?_⟩
  have k := (SpineRegular.primitive (regular reg p)).comp SpineRegular.data_pr
  exact ComputablePred.halting_problem 0 (k.of_eq bad).computablePred

end DepthS.Interpreter.ClosedLO
