import FlexibleTrace
import InterpExplicit

/-! A closed deterministic interpreter with two copies of each command at
dispatch. The same 21-state encoder and output machine work for all
policies. Only the encoder's constant blocks change from the one-arm seed. -/
namespace DepthS.Flexible
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory Branch
open Shield.Universal (code frame codeApp)
open SerialIO (Transducer Realizes)
open Interpreter (Bits machine State Sym W)
open Interpreter.Post (input data mark0 endWord)
open Interpreter.Explicit (Phase headWord next atSym unpack)

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

def block (e : Device Q Γ) (m : Mark Q) (c : Γ) :=
  frame (s.app (e.front ⟨.base,some m,some c,false⟩)) ++
  frame (s.app (library e.outer)) ++ delays 7 ++ cellPrefix

def encoded (e : Device Q Γ) (m : Mark Q) (xs : List Γ) :=
  code (e.enc (Desc.initial m xs))

theorem encoded_cons (e : Device Q Γ) (m : Mark Q) (c : Γ) (xs : List Γ) (ne : xs ≠ []) :
    encoded e m (c::xs) = block e m c ++ encoded e m xs := by
  cases xs with
  | nil => contradiction
  | cons z zs =>
    change code (e.base ⟨.base,some m,some c,false⟩ (e.enc (Desc.initial m (z::zs)))) = _
    simp only [Device.base,block,pair,codeApp,code_pad,code_cell,encoded,List.append_assoc]

theorem encoded_prefix (e : Device Q Γ) (m : Mark Q) (xs tail : List Γ) (ne : tail ≠ []) :
    encoded e m (xs ++ tail) = xs.flatMap (block e m) ++ encoded e m tail := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.cons_append,encoded_cons _ _ _ _ (by simp [ne]),ih,List.flatMap_cons,List.append_assoc]

abbrev board := (twin machine).compiler.board
def letterCode := block board mark0
def bitCode (b : Bool) := (data b).flatMap letterCode
def back := encoded board mark0 endWord ++
  code (DirectS.cell (board.enc (Desc.initial mark0 [.dot,.dollar])))

def writer : Transducer (Option Bool) Phase where
  start := headWord
  init := some 0
  step
    | some i,some true => (some (next i),[])
    | some i,some false => (some 0,letterCode (atSym i))
    | _,none => (none,[])
    | none,some b => (none,bitCode b)
  finish _ := some back

theorem dataSteps (x : Bits) :
    writer.fromState none (x.map some) = some (x.flatMap bitCode ++ back) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.map_cons,Transducer.fromState]
    change (writer.fromState none (x.map some)).map (bitCode b ++ ·) = _
    rw [ih]
    simp

theorem loadSteps (i : Fin 20) (p x : Bits) :
    writer.fromState (some i) (Interpreter.Post.input p x) =
      some ((unpack i p).flatMap letterCode ++ x.flatMap bitCode ++ back) := by
  induction p generalizing i with
  | nil =>
    change (writer.fromState none (x.map some)).map ([] ++ ·) = _
    rw [dataSteps]
    rfl
  | cons b p ih =>
    change writer.fromState (some i) (some b :: Interpreter.Post.input p x) = _
    rw [Transducer.fromState]
    cases b
    · change (writer.fromState (some 0) (Interpreter.Post.input p x)).map (letterCode (atSym i) ++ ·) = _
      rw [ih]
      simp [unpack]
    · change (writer.fromState (some (next i)) (Interpreter.Post.input p x)).map ([] ++ ·) = _
      rw [ih]
      rfl

def seed (p x : Bits) := (twin machine).seed (Interpreter.Explicit.initial p x)

theorem writes (p x : Bits) : writer.run (Interpreter.Post.input p x) = some (code (seed p x)) := by
  change (writer.fromState (some 0) (Interpreter.Post.input p x)).map (headWord ++ ·) = _
  rw [loadSteps,Option.map_some]
  let u := unpack 0 p ++ x.flatMap data
  let extra := code (DirectS.cell (board.enc (Desc.initial mark0 [.dot,.dollar])))
  congr 1
  change _ = true :: (code (pad 25 (DirectS.cell
    (board.enc (Desc.initial mark0 (u ++ endWord))))) ++ extra)
  rw [code_pad,code_cell]
  change _ = true :: ((delays 25 ++ (cellPrefix ++ encoded board mark0 (u ++ endWord))) ++ extra)
  rw [encoded_prefix _ _ _ _ (by simp [endWord])]
  simp only [u,headWord,back,extra,letterCode,List.flatMap_append,List.flatMap_assoc,
    List.cons_append,List.append_assoc]
  rfl

theorem slots : (twin machine).slots=162 := Interpreter.dimensions.2.2

theorem first (p x : Bits) (ρ : Policy) (i : Nat) :
    let r := orbit 162 0 ρ (seed p x)
    First 162 0 ρ (r i) (r (i+1)) := by
  rw [←slots]
  exact (orbit_step (twin machine).compiler.simulates
    (launch (twin machine) (Interpreter.Explicit.initial p x) ρ) i).2.1

theorem functions (f : Bits →. Bits) (hf : Partrec f) :
    ∃ p, ∀ x r, LineRun 162 (seed p x) r → Returns r (f x) := by
  obtain ⟨p,h⟩ := Interpreter.Explicit.universal.2.2 f hf
  refine ⟨p,fun x _ a => ?_⟩
  have b := h x
  rw [←slots] at a
  rw [←Interpreter.dimensions.2.2] at b
  exact transfer machine (x:=Interpreter.Explicit.initial p x) a b

/-- One binary program suffices simultaneously for every address policy.
The choice of policy is quantified after both the program and the input. -/
theorem universal :
    (∀ p x, writer.run (Interpreter.Post.input p x)=some (code (seed p x))) ∧
    (∀ p x ρ i, let r := orbit 162 0 ρ (seed p x)
      First 162 0 ρ (r i) (r (i+1))) ∧
    (∀ f : Bits →. Bits, Partrec f → ∃ p, ∀ x ρ,
      Returns (orbit 162 0 ρ (seed p x)) (f x)) := by
  refine ⟨writes,first,fun f hf => ?_⟩
  obtain ⟨p,h⟩ := functions f hf
  refine ⟨p,fun x ρ => h x _ ?_⟩
  rw [←slots]
  exact run_line (twin machine) (Interpreter.Explicit.initial p x) ρ

end DepthS.Flexible
