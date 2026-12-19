import ShieldEncoding

/-! The compiler at a fixed program is a reverse scan with a two-word
dictionary and two constant boundary words, even at the level of raw S syntax. -/
namespace Shield.Universal
open TwoScans TwoScans.Term TwoScans.Automata Turing
open DirectMemory DirectTerminal DirectPost DirectOutput MultiwayFork
open MultiwayObstruction (Reach)
open MultiwayProduct (History)
open DirectCertified (symbols)

open DirectS (pair)
open BinaryInput (col digit)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

def frame (l : Term) := true :: code l
theorem codeApp (l r : Term) : code (l.app r) = frame l ++ code r := rfl
def cf := frame (s.app (s.app cap)) ++ frame s
theorem code_cell (x : Term) : code (cellG x) = cf ++ code x := by
  simp only [cellG,pair,codeApp,cf,List.append_assoc]

def encoded (e : Book Q Γ) (m : Mark Q) (xs : List Γ) :=
  code (e.enc (Desc.initial m xs))

def front (e : Book Q Γ) (m : Mark Q) (c : Γ) :=
  frame (s.app (label (Compiled.marker e.tags ⟨.base,some m,some c,false⟩))) ++
  frame (s.app e.lib) ++ cf

theorem encoded_cons (e : Book Q Γ) (m : Mark Q) (c : Γ) (xs : List Γ) (ne : xs ≠ []) :
    encoded e m (c::xs) = front e m c ++ encoded e m xs := by
  cases xs with
  | nil => contradiction
  | cons z zs =>
    change code (descG (Compiled.marker e.tags ⟨.base,some m,some c,false⟩)
       (pair e.lib (cellG (e.enc (Desc.initial m (z::zs)))))) = _
    simp only [front,descG,pair,codeApp,code_cell,encoded,List.append_assoc]

theorem encoded_prefix (e : Book Q Γ) (m : Mark Q) (xs tail : List Γ) (ne : tail ≠ []) :
    encoded e m (xs ++ tail) = xs.flatMap (front e m) ++ encoded e m tail := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.cons_append, encoded_cons _ _ _ _ (by simp [ne]),ih,List.flatMap_cons,List.append_assoc]

variable {P : Type} [FinStates P] [DecidableEq P] [Inhabited P]

theorem dictionary (M : TM P) (p : List Bool) :
    ∃ a b : List Bool, ∃ d : Bool → List Bool, ∀ x : List Bool,
      code (seed M p x) = a ++ x.reverse.flatMap d ++ b := by
  let e := book (symbols P) (choices (instruction M)) default
  let m := (liftTape (start (P:=P) ([] : List UniversalPost.Cell))).control
  let suffix := col false .cons :: p.reverse.map (fun b => col false (digit b))
  let hdr := [col true .cons,col false .bit1]
  let d := fun b => front e m (col false (digit b))
  refine ⟨true :: (cf ++ hdr.flatMap (front e m)),
    encoded e m suffix ++ code (cellG (e.enc (.baseEmpty m))), d, ?_⟩
  intro x
  let mid := x.reverse.map (fun b => col false (digit b))
  change true :: (code (cellG (e.enc (Desc.initial m (hdr ++ (mid ++ suffix))))) ++
      code (cellG (e.enc (.baseEmpty m)))) = _
  rw [code_cell, ← List.append_assoc hdr mid suffix]
  change true :: (cf ++ encoded e m ((hdr ++ mid) ++ suffix) ++ _) = _
  rw [encoded_prefix _ _ _ _ (by simp [suffix]),List.flatMap_append]
  simp only [mid,List.flatMap_map,List.cons_append,List.append_assoc]
  rfl

theorem primitive (M : TM P) (p : List Bool) : Primrec (fun x => code (seed M p x)) := by
  obtain ⟨a,b,d,h⟩ := dictionary M p
  have fd : Primrec d :=
    (Primrec.cond Primrec.id (Primrec.const (d true)) (Primrec.const (d false))).of_eq
      fun t => by cases t <;> rfl
  have md : Primrec (fun x : List Bool => x.reverse.flatMap d) :=
    Primrec.list_flatMap Primrec.list_reverse (fd.comp Primrec.snd).to₂
  exact (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const a) md)
    (Primrec.const b)).of_eq fun x => (h x).symm

end Shield.Universal
