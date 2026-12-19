import InterpHaltPost
import InterpIndex

/-! The halt-only reduction has a constant suffix and a literal block
for each input bit. All programs use the same period and detector. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)
namespace Decision

open Macro TwoScans TwoScans.Automata TwoScans.UniversalPost
open Shield.Universal (TM code)
open Post (finite cells data gapWord endWord physical physical_tape)

def symbol := block small.table ⟨cut .fetch,true⟩
def digit (b : Bool) := (data b).flatMap symbol
def suffix := encoded small.table ⟨cut .fetch,true⟩ endWord ++
  code (DirectS.cell (small.table.enc (Desc.initial ⟨cut .fetch,true⟩ [.dot,.dollar])))

variable {P : Type} [Inhabited P] [DecidableEq P] [FinStates P]
variable (M : TM P)

def device := fromPost (finite P) cells M
def tape (p x : Bits) := (device M).init (BinaryInput.tape p x)
def pre (p : Bits) :=
  (script (device M).net.code).tail ++ [Sym.fence] ++ p.flatMap data ++ gapWord
def startCode (p : Bits) := true :: (delays 25 ++ cellPrefix ++ (pre M p).flatMap symbol)

theorem dataEq (p x : Bits) : tape M p x =
    rt .fetch [.dollar,.dot] (pre M p ++ x.flatMap data ++ endWord) := by
  change rt _ _ ((script (device M).net.code).tail ++
    (.fence :: (physical (BinaryInput.tape p x) ++ gap 0))) = _
  rw [physical_tape]
  simp [pre,gap,List.append_assoc]

def spell (a x : Bits) := a ++ x.flatMap digit ++ suffix

theorem layout (p x : Bits) : code (seed (tape M p x))=spell (startCode M p) x := by
  let m := Mark.mk (cut .fetch) true
  let u := pre M p ++ x.flatMap data
  let extra := code (DirectS.cell (small.table.enc (Desc.initial m [.dot,.dollar])))
  rw [dataEq]
  change true :: (code (pad 25 (DirectS.cell
    (small.table.enc (Desc.initial m (u ++ endWord))))) ++ extra) = _
  rw [code_pad,code_cell]
  change true :: ((delays 25 ++ (cellPrefix ++ encoded small.table m (u ++ endWord))) ++ extra) = _
  rw [encoded_prefix _ _ _ _ (by simp [endWord])]
  simp only [u,spell,startCode,suffix,extra,symbol,List.flatMap_append,List.flatMap_assoc,
    List.cons_append,List.append_assoc]
  rfl

theorem specialize (c : Nat.Partrec.Code) (x : Bits) :
    Hit 154 (spell (startCode M (BinaryInput.program c)) x) ↔
      (Turing.TM0.eval M (tapeInput c (StringCoding.pack x))).Dom := by
  rw [← layout,hit_code,tape,BinaryInput.source_tape]
  exact post (finite P) cells M _

set_option linter.style.haveILetI false in
theorem hard (R : Bits → Prop) (hr : REPred R) :
    ∃ a : Bits, ∀ x, R x ↔ Hit 154 (spell a x) := by
  obtain ⟨A,fa,da,q,m,dom,_⟩ := FiniteUniversalPost.finite_universal
  letI := fa
  letI := da
  letI : Inhabited A := ⟨q⟩
  obtain ⟨f,hf,h⟩ := Post.recognizer hr
  obtain ⟨c,pg⟩ := StringCoding.program hf
  refine ⟨startCode m (BinaryInput.program c),fun x => ?_⟩
  rw [specialize,dom,pg,← h]
  rfl

theorem pr (a : Bits) : Primrec (spell a) := by
  have b : Primrec digit :=
    (Primrec.cond Primrec.id (Primrec.const (digit true)) (Primrec.const (digit false))).of_eq
      fun t => by cases t <;> rfl
  have mid : Primrec (fun x : Bits => x.flatMap digit) :=
    Primrec.list_flatMap Primrec.id (b.comp Primrec.snd).to₂
  exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const _) mid) (Primrec.const _)

theorem lift {α : Type} [Primcodable α] [Inhabited α]
    {R : α → Prop} (hr : REPred R) :
    ∃ g : α → Bits, Primrec g ∧ ∀ x, R x ↔ Hit 154 (g x) := by
  let encode (x : α) := (List.range (Encodable.encode x)).map fun _ => false
  let read (l : Bits) := (Encodable.decode (α := α) l.length).getD default
  have wr : Primrec encode := Primrec.list_map (Primrec.list_range.comp Primrec.encode)
    (Primrec.const false).to₂
  have k : Primrec read := Primrec.option_getD.comp (Primrec.decode.comp Primrec.list_length)
    (Primrec.const default)
  have he (x : α) : read (encode x) = x := by simp [read,encode]
  obtain ⟨p,red⟩ := hard (fun l => R (read l)) (Partrec.comp hr k.to_comp)
  refine ⟨_,(pr p).comp wr,fun x => ?_⟩
  simpa only [he] using red (encode x)

theorem complete :
    REPred (Hit 154) ∧
    (∀ R : Nat → Prop, REPred R → ∃ g : Nat → Bits, Primrec g ∧ ∀ x, R x ↔ Hit 154 (g x)) ∧
    ¬ComputablePred (Hit 154) := by
  refine ⟨hit_re _,fun _ hr => lift hr,fun h => ?_⟩
  obtain ⟨g,k,r⟩ := lift (ComputablePred.halting_problem_re 0)
  exact ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible ⟨g,k.to_comp,r⟩ h)

end Decision
end DepthS.Interpreter
