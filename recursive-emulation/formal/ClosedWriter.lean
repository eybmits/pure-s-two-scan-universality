import ClosedTape
import InterpLoader

/-! A 21-state writer for the fixed leftmost-outermost construction.
Reversing the stored tape restores the input order, so the writer need
only reverse each individual letter code before expanding its bits. -/
namespace DepthS.Interpreter.ClosedLO
open DirectMemory
open SerialIO (Transducer)
open Shield.Universal (code)
open SpineUniversal (chunk)
open Explicit (Phase unpack atSym next)

def bits (p x : Bits) :=
  (Macro.store source.alpha (tape (unpack 0 p ++ x.flatMap Post.data ++ Post.endWord))).reverse

def seed (p x : Bits) := SpineUniversal.seedOf (bits p x)

private def letterCode (a : Sym) :=
  (Macro.letter source.alpha (some a)).reverse.flatMap chunk

private theorem layout (w : W) :
    (Macro.store source.alpha (tape w)).reverse.flatMap chunk =
      letterCode .dot ++ w.flatMap letterCode := by
  rw [tape,Macro.store,List.reverse_flatMap,List.map_reverse,List.reverse_reverse,
    List.flatMap_map,List.flatMap_assoc,List.flatMap_cons]
  rfl

private def front := true :: (code SpineSignals.seed.y ++ letterCode .dot)
private def back := Post.endWord.flatMap letterCode ++ code SpineSignals.seed.x
private def bitCode (b : Bool) := (Post.data b).flatMap letterCode

def writer : Transducer (Option Bool) Phase where
  start := front
  init := some 0
  step
    | some i,some true => (some (next i),[])
    | some i,some false => (some 0,letterCode (atSym i))
    | _,none => (none,[])
    | none,some b => (none,bitCode b)
  finish _ := some back

theorem writer_states : Fintype.card Phase = 21 := by
  change Fintype.card (Option (Fin 20)) = 21
  rw [Fintype.card_option,Fintype.card_fin]

private theorem dataSteps (x : Bits) :
    writer.fromState none (x.map some) = some (x.flatMap bitCode ++ back) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.map_cons,Transducer.fromState]
    change (writer.fromState none (x.map some)).map (bitCode b ++ ·) = _
    rw [ih,Option.map_some,List.flatMap_cons,List.append_assoc]

private theorem loadSteps (i : Fin 20) (p x : Bits) :
    writer.fromState (some i) (Post.input p x) =
      some ((unpack i p).flatMap letterCode ++ x.flatMap bitCode ++ back) := by
  induction p generalizing i with
  | nil =>
    change (writer.fromState none (x.map some)).map ([] ++ ·) = _
    rw [dataSteps]
    rfl
  | cons b p ih =>
    change writer.fromState (some i) (some b :: Post.input p x) = _
    rw [Transducer.fromState]
    cases b
    · change (writer.fromState (some 0) (Post.input p x)).map (letterCode (atSym i) ++ ·) = _
      rw [ih]
      simp [unpack]
    · change (writer.fromState (some (next i)) (Post.input p x)).map ([] ++ ·) = _
      rw [ih]
      rfl

theorem writes (p x : Bits) : writer.run (Post.input p x) = some (code (seed p x)) := by
  change (writer.fromState (some 0) (Post.input p x)).map (front ++ ·) = _
  rw [loadSteps,Option.map_some,seed,SpineUniversal.seedOf,code,SpineUniversal.code_chain,
    bits,layout]
  simp only [front,back,List.flatMap_append,List.flatMap_assoc,List.cons_append,
    List.append_assoc]
  rfl

end DepthS.Interpreter.ClosedLO
