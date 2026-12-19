import ShieldPath

namespace Shield
open TwoScans TwoScans.Term TwoScans.Frames DirectS
open MultiwayObstruction (Reach)
open DirectMemory MultiwayFork
local infixl:70 " ⋄ " => Term.app
open MultiwayProduct (SetOfWords History)
open DirectMemory.Compiled (Key marker resultTag directory address)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

instance (t : Term) : Decidable (Dark t) := inferInstanceAs (Decidable (color t = 34))

inductive Op (Q Γ : Type)
  | check
  | lib (target : Option (Key Q Γ))
  | pop
  | built (empty : Bool)
  | fork (key : Key Q Γ)
  | stop
abbrev Mode (Q Γ : Type) := List Bool × Op Q Γ
abbrev cp : Mode Q Γ := ([],.check)
def goKey (a : Key Q Γ) : Mode Q Γ := ([true,true,true,false],.lib (some a))
def branch (tags : Tags Q Γ) (a : Key Q Γ) : Mode Q Γ :=
  (address a (tags.prod tags).items ++ [false,false,true,false],.built a.1.endAfter)

def afterTag (op : Op Q Γ) (k : Desc.Tag Q Γ) : Mode Q Γ :=
  match op with
  | .lib target =>
    match k.k with
    | .base | .baseEmpty =>
      match target with
      | none => ([false,true],.check)
      | some a => ([false,false],.fork a)
    | _ => ([false],.lib target)
  | .pop =>
    match k.k with
    | .base => ([true],.check)
    | .straight => ([true,true,true],.check)
    | _ => ([true,true,false],.pop)
  | .built empty =>
    match k.k with
    | .zero => ([],.stop)
    | .turn => ([true,true,true],.check)
    | _ => if empty then ([false],.lib none) else ([true,true,false],.pop)
  | _ => ([],.stop)

def left : Term → Term | .app l _ => l | _ => s
def right : Term → Term | .app _ r => r | _ => s
def old (t : Term) := if Dark (left t) then right (right t) else right t
def tagOf (tags : Tags Q Γ) (t : Term) :=
  let arm := if Dark (left t) then left (right t) else right (left t)
  Decode.lookup tags (right arm)
def peek (tags : Tags Q Γ) (t : Term) := Decode.lookup tags (right (right (right (left t))))
def keyOf (tags : Tags Q Γ) (t : Term) : Option (Key Q Γ) := do
  let e := old t
  return (← peek tags (right (left e)),← peek tags (right (right (right e))))

def joinSet (l r : SetOfWords) : SetOfWords :=
  l.image (false :: ·) ∪ r.image (true :: ·)

def combine (a b : List Bool → Option Term) : List Bool → Option Term
  | [] => none
  | false::w => a w
  | true::w => b w

def merge (l r : Snapshot) : Snapshot :=
  ⟨joinSet l.words r.words,combine l.record r.record⟩
def recordAt (ctx : Term) (r : List Bool → Option Term) : List Bool → Option Term
  | [] => some ctx
  | b::w => r (b::w)
def stamp (ctx : Term) (r : Snapshot) : Snapshot :=
  ⟨insert [] r.words,recordAt ctx r.record⟩

theorem merge_empty : merge ∅ ∅ = ∅ := by
  have eq : combine (fun _ => none) (fun _ => none) = fun _ => none := by
    funext w
    cases w with | nil => rfl | cons b w => cases b <;> rfl
  change Snapshot.mk (joinSet ∅ ∅) (combine (fun _ => none) (fun _ => none)) = Snapshot.mk ∅ (fun _ => none)
  rw [eq]; simp [joinSet]

def scan (tags : Tags Q Γ) : Term → Mode Q Γ → Snapshot
  | .s, _ => ∅
  | .app l r, mode =>
    if Dark l then
      match mode with
      | (false :: p,op) => scan tags l (p,op)
      | (true :: p,op) => scan tags r (p,op)
      | ([],.check) => stamp (old l) (((keyOf tags l).map fun k => scan tags r (goKey k)).getD ∅)
      | ([],.fork a) => merge (scan tags l (branch tags a)) (scan tags r (branch tags a))
      | ([],.stop) => ∅
      | ([],op) => ((tagOf tags l).map fun k => scan tags r (afterTag op k)).getD ∅
    else ∅

def read (tags : Tags Q Γ) (q : Mode Q Γ) : Read := fun t => scan tags t q

theorem quiet (tags : Tags Q Γ) (q : Mode Q Γ) : Quiet (read tags q) := by
  intro t h
  cases t with
  | s => rfl
  | app a b => unfold read; rw [scan.eq_def]; simp only [h a b rfl, ↓reduceIte]

@[simp] theorem stop (tags : Tags Q Γ) (t : Term) : read tags ([],.stop) t = ∅ := by
  cases t with
  | s => rfl
  | app a b => unfold read; rw [scan]; split <;> rfl

theorem guide (tags : Tags Q Γ) (b : Bool) (p : List Bool) (op : Op Q Γ)
    {l r : Term} (d : Dark l) :
    read tags (b::p,op) (l ⋄ r) = read tags (p,op) (pick b l r) := by
  unfold read; rw [scan.eq_def]; cases b <;> simp only [d, ↓reduceIte] <;> rfl

theorem seeKey (tags : Tags Q Γ) {l r} (d : Dark l) {k} (key : keyOf tags l = some k) :
    read tags cp (l ⋄ r) = stamp (old l) (read tags (goKey k) r) := by
  unfold read; rw [scan.eq_def]; simp [key,d]

theorem seeFork (tags : Tags Q Γ) (k : Key Q Γ) {l r} (d : Dark l) :
    read tags ([],.fork k) (l ⋄ r) =
      merge (read tags (branch tags k) l) (read tags (branch tags k) r) := by
  unfold read; rw [scan.eq_def]; simp only [d, ↓reduceIte]

def Uses : Op Q Γ → Prop
  | .lib _ | .pop | .built _ => True
  | _ => False

theorem seeTag (tags : Tags Q Γ) (op : Op Q Γ) (ok : Uses op)
    {l r} (d : Dark l) {k} (key : tagOf tags l = some k) :
    read tags ([],op) (l ⋄ r) = read tags (afterTag op k) r := by
  unfold read; rw [scan.eq_def]; cases op <;> simp_all [Uses]

theorem normal_future {t u} (n : nf t=true) (h : Reach t u) : u=t := by
  induction h with
  | refl => rfl
  | tail _ st ih => subst_vars; exact (fixed_step n st).elim

theorem old_stable {x t} (n : nf x=true) (r : Reach (cap ⋄ x) t) : old t = x := by
  rcases (unique_root nf_lock nf_s n).cases' r with rfl | later
  · simp [old,left,right,pair_cold]
  · obtain ⟨l,y,rfl,hl,hy⟩ := (hot_lock x).cone later
    rw [normal_future (by simp [n]) hy]
    simp [old,left,right,(hot_lock x).future hl]

theorem tag_stable (tags : Tags Q Γ) (k : Desc.Tag Q Γ) {x t}
    (n : nf x=true) (r : Reach (label (marker tags k) ⋄ x) t) :
    tagOf tags t = some k := by
  have nm : nf (s ⋄ marker tags k)=true := by simp [Compiled.marker]
  rcases (unique_root nf_lock nm n).cases' r with rfl | later
  · simp [tagOf,left,right,pair_cold]; exact Decode.lookup_marker tags k
  · obtain ⟨l,y,rfl,hl,hy⟩ := (hot_lock x).cone later
    rw [normal_future (by simp [n,Compiled.marker]) hy]
    simp [tagOf,left,right,(hot_lock x).future hl]

end Shield
