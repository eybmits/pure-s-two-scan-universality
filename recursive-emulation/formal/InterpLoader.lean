import InterpFixed

/-! An entirely specified binary interface with no existential preamble.
A program writes physical symbols using a cyclic counter of size twenty.
After the separator the data bits expand into the same blocks as before. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)
open Post (input data gapWord endWord bitCode letterCode mark0 back)
open Shield.Universal (code)
open SerialIO (Transducer Realizes)
namespace Explicit

abbrev Phase := Option (Fin 20)

def next (j : Fin 20) : Fin 20 := ⟨(j.val+1)%20,Nat.mod_lt _ (by decide)⟩
def atSym (i : Fin 20) := symbols.items[i.val]?.getD .blank

def unpack : Fin 20 → Bits → W
  | _,[] => []
  | i,false::w => atSym i :: unpack 0 w
  | i,true::w => unpack (next i) w

def pack (w : W) : Bits :=
  w.flatMap (fun a => List.replicate (symbols.items.idxOf a) true ++ [false])

theorem readCount (i : Fin 20) (n : Nat) (w : Bits) (h : i.val+n<20) :
    unpack i (List.replicate n true ++ (false::w)) =
    atSym ⟨i.val+n,h⟩ :: unpack 0 w := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,unpack]
    have nval : (next i).val=i.val+1 := Nat.mod_eq_of_lt (by omega)
    rw [ih (next i) (by omega)]
    congr 2
    exact Fin.ext (by change (next i).val+n=i.val+(n+1); omega)

theorem unpack_pack (w : W) : unpack 0 (pack w)=w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have e : (0 : Fin 20).val + symbols.items.idxOf a < 20 := by
      simpa only [Fin.val_zero,Nat.zero_add,dimensions.2.1] using
        List.idxOf_lt_length_of_mem (symbols.cover a)
    unfold pack
    rw [List.flatMap_cons,List.append_assoc,List.singleton_append,readCount _ _ _ e]
    unfold pack at ih
    simp [atSym, List.getElem?_idxOf (symbols.cover a),ih]

def headWord := true :: (delays 25 ++ cellPrefix)

def writer : Transducer (Option Bool) Phase where
  start := headWord
  init := some 0
  step
    | some i,some true => (some (next i),[])
    | some i,some false => (some 0,letterCode (atSym i))
    | _,none => (none,[])
    | none,some b => (none,bitCode b)
  finish _ := some Post.back

theorem dataSteps (x : Bits) :
    writer.fromState none (x.map some) = some (x.flatMap bitCode ++ Post.back) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.map_cons,Transducer.fromState]
    change (writer.fromState none (x.map some)).map (bitCode b ++ ·) = _
    rw [ih]
    simp

theorem loadSteps (i : Fin 20) (p x : Bits) :
    writer.fromState (some i) (Post.input p x) =
      some ((unpack i p).flatMap letterCode ++ x.flatMap bitCode ++ Post.back) := by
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

def initial (p x : Bits) : Config :=
  rt .fetch [.dollar,.dot] (unpack 0 p ++ x.flatMap data ++ endWord)

def seed (p x : Bits) := machine.table.seed (initial p x)

theorem writes (p x : Bits) : writer.run (Post.input p x) = some (code (seed p x)) := by
  change (writer.fromState (some 0) (Post.input p x)).map (headWord ++ ·) = _
  rw [loadSteps,Option.map_some]
  let u := unpack 0 p ++ x.flatMap data
  let extra := code (DirectS.cell (machine.table.enc (Desc.initial mark0 [.dot,.dollar])))
  congr 1
  change _ = true :: (code (pad 25 (DirectS.cell
    (machine.table.enc (Desc.initial mark0 (u ++ endWord))))) ++ extra)
  rw [code_pad,code_cell]
  change _ = true :: ((delays 25 ++ (cellPrefix ++ encoded machine.table mark0 (u ++ endWord))) ++ extra)
  rw [encoded_prefix _ _ _ _ (by simp [endWord])]
  simp only [u,headWord,Post.back,extra,letterCode,List.flatMap_append,List.flatMap_assoc,
    List.cons_append,List.append_assoc]
  rfl

end Explicit
end DepthS.Interpreter
