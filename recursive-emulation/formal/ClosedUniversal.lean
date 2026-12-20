import ClosedCopy
import ClosedWriter
import ClosedOutput
import InterpExplicit

/-! A fully specified observer for ordinary leftmost-outermost reduction.
The guest compiler here is fixed and its only varying argument is the
binary program loaded with the data. -/
namespace DepthS.Interpreter.ClosedLO
open DirectMemory
open DirectTerminal (clock clock_succ)
open TwoScans TwoScans.Automata TwoScans.UniversalPost
open Macro
open Live.HeadOrder (run contract)
open SpineUniversal (Realizes reader)
open Shield.Universal (code TM)

def program : List Ins := source.net.code

theorem transfer {w : W} {y : Bits} (g : Gives (rt .fetch [.dollar,.dot] w) y) :
    Gives (source.init (tape w)) y := by
  obtain ⟨t,a,b,d⟩ := splitPrint g
  have terminal : mirror t ∈ StateTransition.eval source.δ (source.begin (tape w)) :=
    StateTransition.mem_eval.mpr ⟨(loaded w).trans (simulate a),mirror_halt t b⟩
  obtain ⟨v,j,k⟩ := source.atEnd (source.loaded _) terminal
  exact j.gives (copy k d b (orient a (by intro h; contradiction) b))

theorem back {w : W} {y : Bits} (g : Gives (source.init (tape w)) y) :
    ∃ k, out (clock step k (rt .fetch [.dollar,.dot] w))=.stop := by
  obtain ⟨i,h⟩ := SpineGuest.stop g
  obtain ⟨z,e⟩ := source.reflect (source.loaded _) h
  obtain ⟨n,d⟩ := (loaded_iff w).mp e.1
  exact stops d

theorem transport {Q : Type} [DecidableEq Q] (m : Net Q) (w : Bits)
    {r : W} (e : rt .fetch [.dollar,.dot] r=m.init w) (y : Bits) :
    Gives (source.init (tape r)) y ↔ OpResult m.code 0 (load w) y := by
  rw [SpineGuest.netIff,← e]
  refine ⟨fun g => ?_,transfer⟩
  obtain ⟨k,h⟩ := back g
  rw [e] at h
  obtain ⟨z,hz⟩ := SpineGuest.reflect m (m.loaded w) h
  rw [m.atStart] at hz
  have b := (SpineGuest.netIff m w).mp hz
  rw [← e] at b
  exact SpineGuest.unique (transfer b) g ▸ b

theorem output (p x y : Bits) :
    (∃ i, reader program (Live.HeadOrder.run (seed p x) i)=some y) ↔
      Gives (source.init (tape (Explicit.unpack 0 p ++ x.flatMap Post.data ++ Post.endWord))) y.reverse := by
  rw [seed,SpineUniversal.simulation,bits,List.reverse_reverse]
  exact SpineGuest.netIff source.net _

variable {P : Type} [Inhabited P] [FinStates P] [DecidableEq P]
variable (M : TM P)

theorem compile (p x y : Bits) :
    (∃ i, reader program (Live.HeadOrder.run (seed (Explicit.program M p) x) i)=some y) ↔
      OpResult (Post.compile M).net.code 0
        (load (SpineGuest.encode p x).reverse) y.reverse := by
  rw [output,SpineGuest.encoded,Explicit.program,Explicit.unpack_pack]
  apply transport
  change _ = Post.initial M p x
  rw [Post.physical_init]

set_option linter.style.haveILetI false in
theorem functions (f : Bits →. Bits) (hf : Partrec f) :
    ∃ p, ∀ x, Realizes program (seed p x) (f x) := by
  have hg : Partrec (fun x => (f x).map List.reverse) :=
    hf.map (Primrec.list_reverse.to_comp.comp Computable.snd).to₂
  obtain ⟨A,fa,da,q,m,dom0,out0⟩ := FiniteUniversalPost.finite_universal
  letI := fa
  letI := da
  letI : Inhabited A := ⟨q⟩
  obtain ⟨c,pg⟩ := StringCoding.program hg
  refine ⟨Explicit.program m (BinaryInput.program c),fun x => ?_⟩
  have eq (y : Bits) :
      (∃ i, reader program (Live.HeadOrder.run
        (seed (Explicit.program m (BinaryInput.program c)) x) i)=some y) ↔ y ∈ f x := by
    rw [compile, SpineGuest.compileCorrect m dom0 out0 (f:=fun a => (f a).map List.reverse) c pg,
      Part.mem_map_iff]
    exact ⟨fun ⟨u,h,k⟩ => List.reverse_injective k ▸ h,fun h => ⟨y,h,rfl⟩⟩
  exact ⟨fun i y a => ⟨(eq y).mp ⟨i,a⟩,fun _ l => SpineUniversal.persistent program _ l a⟩,
    fun y => (eq y).mpr⟩

/-- The order, the writer and the observing machine are closed definitions.
All dependence on the partial computable function is in p. -/
theorem universal :
    (∀ p x, writer.run (Post.input p x)=some (code (seed p x))) ∧
    (∀ p x i, Live.HeadOrder.contract (Live.HeadOrder.run (seed p x) i)=
      some (Live.HeadOrder.run (seed p x) (i+1))) ∧
    (∀ q e v, (SpineUniversal.table program q e v).2.length ≤ 4) ∧
    (∀ p x i, reader program (Live.HeadOrder.run (seed p x) i)=
      SpineUniversal.online program (SpineSignals.events (seed p x) i)) ∧
    (∀ f : Bits →. Bits, Partrec f → ∃ p, ∀ x, Realizes program (seed p x) (f x)) :=
  ⟨writes,fun p x => SpineUniversal.live (bits p x),SpineUniversal.width program,
    fun p x => SpineUniversal.read_online program (bits p x),functions⟩

end DepthS.Interpreter.ClosedLO
