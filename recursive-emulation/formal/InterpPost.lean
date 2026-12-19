import InterpErase

/-! The source Post machine. At its halt the first main-track cell
is a separator. The remaining track is a one, the reversed output and a
blank. The terminal program copies those digits without a clock. -/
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

def finite (α : Type) [FinStates α] : Alphabet α := ⟨FinStates.enum,FinStates.covers⟩

def cells : Alphabet Cell :=
  ⟨[BinaryInput.col false .bit0,BinaryInput.col false .bit1,
    BinaryInput.col false .cons,BinaryInput.col true .cons] ++ FinStates.enum,
    fun x => List.mem_append_right _ (FinStates.covers x)⟩

def render (c : Cell) := Live.Stream.glyph (c.2 K'.main)

variable (M : TM P)

def next := DirectTerminal.step (instruction M)

theorem tail {v : SourceTape P} {b : Token} {bs : List Token}
    (h : Matches (source M v) (b::bs)) : Matches (source M (next M v)) bs :=
  fun i a e => h (i+1) a e

theorem previous {v : SourceTape P} {b : Token} {bs : List Token}
    (s : v.control.state=.spent) (r : v.control.rightward=true)
    (h : Matches (source M (next M v)) (b::bs)) :
    render (v.focus.head?.getD default)=b := by
  have e : observed (next M v)=b := Option.some.inj (h 0 b rfl)
  rcases v with ⟨⟨q,d⟩,f,o⟩
  change q = _ at s
  change d = _ at r
  subst q d
  exact e

theorem spent {v : SourceTape P} (s : v.control.state=.spent)
    (r : v.control.rightward=true) :
    (next M v).control.state=.spent ∧ (next M v).control.rightward=true ∧
    (next M v).focus=v.focus.tail := by
  rcases v with ⟨⟨q,d⟩,f,o⟩
  change q = _ at s
  change d = _ at r
  subst q d
  exact ⟨rfl,rfl,rfl⟩

variable [FinStates P] [DecidableEq P]

def compile : Source (Control P) Cell :=
  ⟨(default,false),finite _,cells,instruction M,render⟩

theorem copy (bs xs : Bits) {v : SourceTape P} {t : Config} (s : v.control.state=.spent)
    (r : v.control.rightward=true)
    (recMatch : Matches (source M (next M v)) (bs.map Token.bit ++ [.stop]))
    (f : (compile M).net.At .copy ⟨xs,store cells v.focus⟩ t) :
    Gives t (bs.reverse++xs) := by
  induction bs generalizing xs v t with
  | nil => exact (compile M).copyEnd (r:=v.focus) f (previous M s r recMatch)
  | cons b bs ih =>
    obtain ⟨z,a,g⟩ := (compile M).copyBit (r:=v.focus) f b (previous M s r recMatch)
    obtain ⟨s',r',e⟩ := spent M s r
    rw [← e] at g
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact a.gives (ih (b::xs) s' r' (tail M recMatch) g)

theorem report {v : Tape (Control P) Cell} {t : Config} {y : Bits}
    (f : (compile M).net.At .erase ((compile M).trimmed v) t)
    (h : Outputs (view v).right₀ (StringCoding.pack y)) : Gives t y := by
  obtain ⟨z,a,b⟩ := (compile M).clearBefore f
  have w := Live.Stream.signal_matches M v y h
  have bits := tail M (tail M w)
  have last := copy M y.reverse [] (v:=next M (signalTape v)) rfl rfl bits b
  rw [List.reverse_reverse,List.append_nil] at last
  exact a.gives last

end Post
end DepthS.Interpreter
