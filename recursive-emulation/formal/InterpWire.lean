import InterpFull

/-! The fixed input alphabet. When laid out left to right on the physical
tape, the reversed unary blocks restore the order of both external words. -/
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

open BinaryInput (col digit)
open Shield.Universal (code)

def mark0 : Mark State := ⟨.fetch,true⟩
def data (b : Bool) : W := if b then [.bit false,.bit true,.bit true] else [.bit false,.bit true]
def gapWord : W := [.bit false,.bit true,.bit true,.bit true]
def endWord : W := [.bit false,.bit true,.bit true] ++
    [.bit false,.bit true,.bit true,.bit true,.bit true]

def physical (w : List Cell) : W := (store cells w).reverse.map Sym.bit

theorem physical_append (x y : List Cell) : physical (x++y) = physical y ++ physical x := by
  simp [physical,store]

theorem physical_bits (w : Bits) :
    physical (w.reverse.map (fun b => col false (digit b)))=w.flatMap data := by
  induction w with
  | nil => rfl
  | cons b w h =>
    rw [List.reverse_cons,List.map_append,physical_append,h,List.flatMap_cons]
    cases b <;> rfl

theorem physical_tape (p x : Bits) :
    physical (BinaryInput.tape p x) =
    p.flatMap data ++ gapWord ++ x.flatMap data ++ endWord := by
  let digits (w : Bits) := w.reverse.map fun b => col false (digit b)
  change physical ([col true .cons,col false .bit1] ++
    (digits x ++ ([col false .cons] ++ digits p))) = _
  unfold digits
  rw [physical_append,physical_append,physical_append,physical_bits,physical_bits]
  simp only [List.append_assoc]
  rfl

variable [FinStates P] [DecidableEq P]
variable (M : TM P)

def header := (script (compile M).net.code).tail ++ [Sym.fence]

theorem physical_init (p x : Bits) : initial M p x =
    rt .fetch [.dollar,.dot]
      (header M ++ p.flatMap data ++ gapWord ++ x.flatMap data ++ endWord) := by
  change rt _ _ ((script (compile M).net.code).tail ++
    (.fence :: (physical (BinaryInput.tape p x) ++ gap 0))) = _
  rw [physical_tape]
  simp [header,gap,List.append_assoc]

def letterCode := block machine.table mark0
def front := true :: (delays 25 ++ cellPrefix ++ (header M).flatMap letterCode)
def bitCode (b : Bool) := (data b).flatMap letterCode
def sepCode := gapWord.flatMap letterCode
def back := encoded machine.table mark0 endWord ++
  code (DirectS.cell (machine.table.enc (Desc.initial mark0 [.dot,.dollar])))

theorem layout (p x : Bits) :
    code (seed M p x) = front M ++ p.flatMap bitCode ++ sepCode ++ x.flatMap bitCode ++ back := by
  let u := header M ++ p.flatMap data ++ gapWord ++ x.flatMap data
  let extra := code (DirectS.cell (machine.table.enc (Desc.initial mark0 [.dot,.dollar])))
  unfold seed
  rw [physical_init]
  change true :: (code (pad 25 (DirectS.cell
    (machine.table.enc (Desc.initial mark0 (u ++ endWord))))) ++ extra) = _
  rw [code_pad,code_cell]
  change true :: ((delays 25 ++ (cellPrefix ++ encoded machine.table mark0 (u ++ endWord))) ++ extra) = _
  rw [encoded_prefix _ _ _ _ (by simp [endWord])]
  simp only [u,front,sepCode,back,extra,letterCode,List.flatMap_append,List.flatMap_assoc,
    List.cons_append,List.append_assoc]
  rfl

end Post
end DepthS.Interpreter
