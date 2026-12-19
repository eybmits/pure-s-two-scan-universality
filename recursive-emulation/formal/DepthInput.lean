import DepthOutput
import ShieldDictionary

/-! Literal dictionary encoding on both independent bit strings. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Automata
open Live.Stream (Token)
open Shield.Universal (code code_prefix)

open TwoScans.Frames
open DirectMemory DirectTerminal DirectPost DirectOutput
open Shield.Universal (TM frame codeApp)
open DirectS (cell pair)
open BinaryInput (col digit)

def cellPrefix := frame B ++ frame s

theorem code_cell (x) : code (cell x) = cellPrefix ++ code x := by
  simp only [cell,codeApp,cellPrefix,List.append_assoc]

def delays : Nat → Word
  | 0 => []
  | n+1 => frame A ++ delays n

theorem code_pad (n : Nat) (x : Term) : code (pad n x) = delays n ++ code x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pad,pair,codeApp,ih,delays,List.append_assoc,A]

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

def block (e : Codebook Q Γ) (m : Mark Q) (c : Γ) :=
  frame (s.app (e.front ⟨.base,some m,some c,false⟩)) ++
  frame (s.app (library e.outer)) ++ delays 7 ++ cellPrefix

def encoded (e : Codebook Q Γ) (m : Mark Q) (xs : List Γ) :=
  code (e.enc (Desc.initial m xs))

theorem encoded_cons (e : Codebook Q Γ) (m : Mark Q) (c : Γ) (xs : List Γ) (ne : xs ≠ []) :
    encoded e m (c::xs) = block e m c ++ encoded e m xs := by
  cases xs with
  | nil => contradiction
  | cons z zs =>
    change code (e.base ⟨.base,some m,some c,false⟩ (e.enc (Desc.initial m (z::zs)))) = _
    simp only [Codebook.base,Device.base,block,pair,codeApp,code_pad,code_cell,encoded,List.append_assoc]
    rfl

theorem encoded_prefix (e : Codebook Q Γ) (m : Mark Q) (xs tail : List Γ) (ne : tail ≠ []) :
    encoded e m (xs ++ tail) = xs.flatMap (block e m) ++ encoded e m tail := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.cons_append,encoded_cons _ _ _ _ (by simp [ne]),ih,List.flatMap_cons,List.append_assoc]

/-- The final symbol is distinguished because a tape cell knows when its
tail is empty. The same two data blocks serve input and program. -/
structure Dictionary where
  start : Word
  data : Bool → Word
  sep : Word
  last : Option Bool → Word

namespace Dictionary

def close (d : Dictionary) : Word → Word
  | [] => d.last none
  | b :: p => d.sep ++ p.reverse.flatMap d.data ++ d.last (some b)

def write (d : Dictionary) (p x : Word) := d.start ++ x.reverse.flatMap d.data ++ d.close p

theorem primitive (d : Dictionary) (p : Word) : Primrec (d.write p) := by
  have fd : Primrec d.data :=
    (Primrec.cond Primrec.id (Primrec.const (d.data true)) (Primrec.const (d.data false))).of_eq
      fun t => by cases t <;> rfl
  have md : Primrec (fun x : Word => x.reverse.flatMap d.data) :=
    Primrec.list_flatMap Primrec.list_reverse (fd.comp Primrec.snd).to₂
  exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const d.start) md)
    (Primrec.const (d.close p))

def fixed (d : Dictionary) := d.start.length + d.sep.length + (d.last none).length +
  (d.last (some false)).length + (d.last (some true)).length

def width (d : Dictionary) := max (d.data false).length (d.data true).length

theorem flat_bound (d : Dictionary) (l : Word) :
    (l.flatMap d.data).length ≤ d.width * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h : (d.data a).length ≤ d.width := by cases a <;> simp [width]
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    omega

theorem linear (d : Dictionary) (p x : Word) :
    (d.write p x).length ≤ d.fixed + d.width * (p.length+x.length) := by
  have h := d.flat_bound x.reverse
  rw [List.length_reverse] at h
  simp only [write,fixed,List.length_append,Nat.mul_add]
  cases p with
  | nil => simp only [close,List.length_nil,Nat.mul_zero]; omega
  | cons b p =>
    have j := d.flat_bound p.reverse
    rw [List.length_reverse] at j
    cases b <;> simp only [close,List.length_append,List.length_cons,Nat.mul_succ] <;> omega
end Dictionary

variable {P : Type} [Inhabited P] [DecidableEq P]

theorem layout (e : Codebook (Physical P) UniversalPost.Cell) :
    ∃ d : Dictionary, ∀ p x, code (e.seed (Live.Stream.origin P p x)) = d.write p x := by
  let m := (liftTape (start (P:=P) ([] : List UniversalPost.Cell))).control
  let hdr := [col true .cons,col false .bit1]
  let bit := fun b => col false (digit b)
  let d := fun b => block e m (bit b)
  let extra := code (cell (e.enc (.baseEmpty m)))
  let finish := fun o : Option Bool => encoded e m [o.elim (col false .cons) bit] ++ extra
  let a := true :: (delays 25 ++ cellPrefix ++ hdr.flatMap (block e m))
  let tab : Dictionary := ⟨a,d,block e m (col false .cons),finish⟩
  refine ⟨tab,fun p x => ?_⟩
  let mid := x.reverse.map bit
  let suffix := col false .cons :: p.reverse.map bit
  have tail_eq : encoded e m suffix ++ extra = tab.close p := by
    cases p with
    | nil => rfl
    | cons b p =>
      simp only [suffix,List.reverse_cons,List.map_append,List.map_singleton]
      rw [encoded_cons _ _ _ _ (by simp),encoded_prefix _ _ _ _ (by simp)]
      simp only [List.flatMap_map,Dictionary.close,tab,d,finish,List.append_assoc]
      rfl
  change true :: (code (pad 25 (cell (e.enc (Desc.initial m (hdr ++ (mid ++ suffix)))))) ++ extra) = _
  rw [code_pad,code_cell,←List.append_assoc hdr mid suffix]
  change true :: ((delays 25 ++ (cellPrefix ++ encoded e m ((hdr ++ mid) ++ suffix))) ++ extra) = _
  rw [encoded_prefix _ _ _ _ (by simp [suffix]),List.flatMap_append]
  simp only [Dictionary.write,mid,List.flatMap_map,List.append_assoc,tail_eq]
  rfl

theorem code_size (t : Term) : (code t).length + 1 = 2 * size t := by
  induction t with
  | s => rfl
  | app l r ih jh =>
    simp only [code,size,List.length_cons,List.length_append]
    omega

variable [FinStates P]

theorem fixed_layout (M : TM P) :
    ∃ d : Dictionary, ∀ p x, code (input M p x) = d.write p x := layout (book M)

theorem linear (M : TM P) :
    ∃ a b, ∀ p x, size (input M p x) ≤ a + b * (p.length+x.length) := by
  obtain ⟨d,h⟩ := fixed_layout M
  refine ⟨d.fixed,d.width,fun p x => ?_⟩
  have k := code_size (input M p x)
  rw [h] at k
  have := d.linear p x
  omega

end DepthS
