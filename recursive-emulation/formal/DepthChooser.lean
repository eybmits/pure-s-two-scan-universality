import DepthSplit

/-! A common scheduler with the *same* redex predicate, normality tests,
fallback and priorities. The only parameter is the edit applied at the
selected site. The passive edit replaces a redex by two copies of itself. -/
namespace DepthS.Control
open TwoScans TwoScans.Term TwoScans.Frames TwoScans.Automata
open DirectReader (normalFold normalFold_run)
open Generation (Phase pos prio next_pos)
local infixl:70 " ⋄ " => Term.app

variable {N d : Nat} {t u l r : Term}

def choose (b : Bool) (l r : Bool) := l || (!r && b)

def engine (edit : Term → Term) (N d : Nat) : Term → Term
  | s => s
  | app a b =>
    if nf a && nf b then
      if nf (a ⋄ b) then a ⋄ b else edit (a ⋄ b)
    else if choose (priority N d) (nf a) (nf b)
      then a ⋄ engine edit N (d+1) b
      else engine edit N (d+1) a ⋄ b

def native : Term → Term
  | app l r => (root l r).getD (l ⋄ r)
  | s => s

def copy (a : Term) := a ⋄ a

theorem same_scheduler (N d : Nat) (t : Term) :
    engine native N d t = (contract N d t).getD t := by
  induction t generalizing d with
  | s => rfl
  | app l r ih jh =>
    rw [engine,contract,choose]
    split
    · rename_i h
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
      cases z : root l r <;> simp [native,nf,z,hl,hr]
    · split
      · rw [jh]; cases contract N (d+1) r <;> rfl
      · rw [ih]; cases contract N (d+1) l <;> rfl

theorem same_run (N : Nat) (t : Term) (j : Nat) :
    (engine native N 0)^[j] t = run N 0 j t := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply,ih,same_scheduler,run]

theorem normal_unchanged {edit} (h : nf t=true) (N d) : engine edit N d t=t := by
  cases t with
  | s => rfl
  | app l r =>
    have ok := h
    simp only [nf,Bool.and_eq_true] at ok
    rw [engine,h,ok.1.2,ok.2]; rfl

theorem copy_normal (N d : Nat) (t : Term) : nf (engine copy N d t) = nf t := by
  induction t generalizing d with
  | s => rfl
  | app l r ih jh =>
    rw [engine]
    split
    · split
      · rfl
      · next h =>
          have off := Bool.eq_false_iff.mpr h
          rw [copy,nf,off]; simp
    · rename_i h
      split <;> cases a : nf l <;> cases b : nf r <;>
        simp [nf,ih,jh,a,b] at h ⊢

theorem pick_right {p l r : Bool} (one : (l && r) ≠ true) (side : choose p l r = true) :
    r=false := by
  cases l <;> cases r <;> simp [choose] at *

theorem pick_left {p l r : Bool} (one : (l && r) ≠ true) (side : choose p l r ≠ true) :
    l=false := by
  cases l <;> cases r <;> simp [choose] at *

variable {Q : Type}
abbrev View (N : Nat) (Q : Type) := Phase N × Q × (Q → Q)

def surround (f : Q → Q) (p : View N Q) : View N Q :=
  (p.1,p.2.1,f ∘ p.2.2)

def next (A : Fold Q) (p : View N Q) : View N Q :=
  let q := p.2.1
  let f := p.2.2
  (pos N (p.1.val+1),q,if priority N p.1 then f ∘ A.fork q else f ∘ (fun x => A.fork x q))

theorem through (A : Fold Q) (f : Q → Q) (p : View N Q) :
    next A (surround f p) = surround f (next A p) := by
  unfold next surround
  dsimp only
  cases priority N p.1 <;> rfl

abbrev Data (N : Nat) (Q : Type) := (Q × (Fin 4 × Bool)) × (Phase N → View N Q)

def merge (N : Nat) (A : Fold Q) (a b : Data N Q) : Data N Q :=
   ((A.fork a.1.1 b.1.1,normalFold.fork a.1.2 b.1.2),fun d =>
     if a.1.2.2 && b.1.2.2 then (d,A.fork a.1.1 b.1.1,id)
     else if choose (priority N d) a.1.2.2 b.1.2.2
       then surround (A.fork a.1.1) (b.2 (pos N (d.val+1)))
       else surround (fun x => A.fork x b.1.1) (a.2 (pos N (d.val+1))))

def machine (N : Nat) (A : Fold Q) : Fold (Data N Q) :=
  ⟨((A.leaf,normalFold.leaf),fun d => (d,A.leaf,id)),merge N A⟩

variable (A : Fold Q)
theorem info (N : Nat) (t : Term) :
    ((machine N A).run t).1 = (A.run t,normalFold.run t) := by
  induction t with
  | s => rfl
  | app l r ih jh =>
    rw [Fold.run]
    change (A.fork _ _,normalFold.fork _ _) = _
    rw [ih,jh]; rfl

def view (N d : Nat) (t : Term) := ((machine N A).run t).2 (pos N d)

theorem at_node (N d : Nat) (l r : Term) :
    view A N d (l ⋄ r) =
      if nf l && nf r then (pos N d,A.run (l ⋄ r),id)
      else if choose (priority N d) (nf l) (nf r)
        then surround (A.fork (A.run l)) (view A N (d+1) r)
        else surround (fun x => A.fork x (A.run r)) (view A N (d+1) l) := by
  unfold view
  rw [Fold.run]
  rw [show (machine N A).fork = merge N A from rfl,merge]
  simp only [info,normalFold_run,prio,next_pos,Fold.run]

end DepthS.Control
