import DirectS
import DirectMemory

/-! A depth-first innermost order. The priority word is periodic and never
consults a program, guard or data field. Every step contracts just one redex.
The definitions of the scanner play no role in choosing that redex. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app

def period (N : Nat) := N + 128

def rightFirst (d : Nat) : Bool :=
  d == 0 || d == 2 || d == 6 || d == 8 || d == 10 ||
  (12 ≤ d && d ≤ 14) || d == 16 || d == 17 || d == 19 ||
  (21 ≤ d && d ≤ 24) || (26 ≤ d && d ≤ 28) || d == 30 ||
  (32 ≤ d && d ≤ 50) || d == 53 || d == 62 || d == 63

def priority (N d : Nat) := rightFirst (d % period N)

def contract (N : Nat) (d : Nat) : Term → Option Term
  | s => none
  | app l r =>
    if nf l && nf r then root l r
    else if nf l || (!nf r && priority N d) then
      (contract N (d+1) r).map (app l)
    else (contract N (d+1) l).map (fun v => v ⋄ r)

def run (N d : Nat) : Nat → Term → Term
  | 0,t => t
  | n+1,t => run N d n ((contract N d t).getD t)

variable {a b c d N k : Nat} {t u v l r x y z f g : Term}

theorem stopping (N d : Nat) (t : Term) :
    (contract N d t).isNone = nf t := by
  induction t generalizing d with
  | s => rfl
  | app l r ih jh =>
    simp only [contract,nf]
    cases hl : nf l <;> cases hr : nf r <;> cases p : priority N d <;>
      simp [ih,jh,hl,hr]

inductive Inner : Term → Term → Prop
  | root {a b x : Term} : nf (pair a b) = true → nf x = true →
      Inner (pair a b ⋄ x) ((a ⋄ x) ⋄ (b ⋄ x))
  | left {a b : Term} (r : Term) : Inner a b → Inner (a ⋄ r) (b ⋄ r)
  | right {a b : Term} (l : Term) : Inner a b → Inner (l ⋄ a) (l ⋄ b)

theorem Inner.step (h : Inner t u) : Step t u := by
  induction h with
  | root => exact .root ..
  | left r _ ih => exact .left r ih
  | right l _ ih => exact .right l ih

theorem innermost (h : contract N d t = some u) : Inner t u := by
  induction t generalizing d u with
  | s => contradiction
  | app l r ih jh =>
    rw [contract] at h
    split at h
    · rename_i nn
      unfold root at h
      split at h
      · cases h
        exact .root (Bool.and_eq_true_iff.mp nn).1 (Bool.and_eq_true_iff.mp nn).2
      · contradiction
    · split at h
      · obtain ⟨_,e,rfl⟩ := Option.map_eq_some_iff.mp h
        exact .right _ (jh e)
      · obtain ⟨_,e,rfl⟩ := Option.map_eq_some_iff.mp h
        exact .left _ (ih e)

theorem active (h : contract N d t = some u) : nf t = false := by
  rw [← stopping N d t,h]; rfl

theorem rootStep (N d : Nat) (hf : nf (pair f g) = true) (hx : nf x = true) :
    contract N d (pair f g ⋄ x) = some ((f ⋄ x) ⋄ (g ⋄ x)) := by
  rw [contract,hf,hx]; rfl

theorem leftStep (p : priority N d = false ∨ nf r = true)
    (h : contract N (d+1) l = some u) :
    contract N d (l ⋄ r) = some (u ⋄ r) := by
  rw [contract,active h]
  rcases p with p|p <;> simp [p,h]

theorem rightStep (p : priority N d = true ∨ nf l = true)
    (h : contract N (d+1) r = some u) :
    contract N d (l ⋄ r) = some (l ⋄ u) := by
  rw [contract,active h]
  rcases p with p|p <;> simp [p,h]

theorem run_add (N d i j : Nat) (t : Term) :
    run N d (i+j) t = run N d j (run N d i t) := by
  induction i generalizing t with
  | zero => simp [run]
  | succ i ih => rw [Nat.succ_add,run,ih]; rfl

theorem run_succ (N d i : Nat) (t : Term) :
    run N d (i+1) t = (contract N d (run N d i t)).getD (run N d i t) := by
  rw [run_add,run,run]

theorem period_step (h : a % period N = b % period N) (t : Term) :
    contract N a t = contract N b t := by
  induction t generalizing a b with
  | s => rfl
  | app l r ih jh =>
    have eq : (a+1) % period N = (b+1) % period N := by
      rw [Nat.add_mod a, Nat.add_mod b, h]
    rw [contract,contract,priority,priority,h,ih eq,jh eq]

theorem pref_small (N : Nat) {d : Nat} (h : d < 128) :
    priority N d = rightFirst d := by
  unfold priority
  have sm : d < period N := by unfold period; omega
  rw [Nat.mod_eq_of_lt sm]

theorem pref_big {N d : Nat} (h : 64 ≤ d) (lt : d < period N) :
    priority N d = false := by
  unfold priority rightFirst
  rw [Nat.mod_eq_of_lt lt]
  simp
  omega

end DepthS
