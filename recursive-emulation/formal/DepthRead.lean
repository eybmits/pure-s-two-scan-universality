import DepthLift

/-! A whole-tree reader. Every applied badge has an address. Record
one bit exactly at those forks where both children are non-normal
and the order permits both. No other branch decisions are recorded. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
variable {X : Type} {N p q n : Nat} {t u v l r a b : Term}
variable {h : X} {d : Bool} {C D : Cut} {s₀ : Sector X} {M : Protocol N X}
open Sector Cut

def junction (N p : Nat) (l r : Term) : Bool :=
  (p % period N == 1) && !(nf l) && !(nf r)

def entryAt (l r : Term) : List Event := if (badgeOf l).isSome then event l r else []

def takeHere (w : List Bool) (x : List Event) := if w.isEmpty then x else []

def collect (N : Nat) (p : Nat) (t : Term) (w : List Bool) : List Event :=
  match t with
  | .s => []
  | .app l r =>
    if junction N p l r then
      match w with
      | [] => []
      | false::v => collect N (p+1) l v
      | true::v => collect N (p+1) r v
    else
      collect N (p+1) l w ++ takeHere w (entryAt l r) ++ collect N (p+1) r w
termination_by t

variable {w : List Bool}

theorem collect_empty (g : receipts t=[]) (N p w) : collect N p t w=[] := by
  induction t generalizing p w with
  | s => rw [collect]
  | app l r ih jh =>
    change receipts l ++ entryAt l r ++ receipts r = [] at g
    simp only [List.append_eq_nil_iff] at g
    rw [collect.eq_def]
    dsimp only
    split
    · cases w with
      | nil => rfl
      | cons d w => cases d; exact ih g.1.1 _ _; exact jh g.2 _ _
    · simp [ih g.1.1,jh g.2,g.1.2,takeHere]

theorem collect_phase (j : p % period N=q % period N) (t w) :
    collect N p t w = collect N q t w := by
  induction t generalizing p q w with
  | s => rw [collect,collect]
  | app l r ih jh =>
    have plus : (p+1) % period N=(q+1) % period N := by
      rw [Nat.add_mod p,Nat.add_mod q,j]
    rw [collect.eq_def,collect.eq_def N q]
    dsimp only
    unfold junction
    rw [j]
    split
    · cases w with
      | nil => rfl
      | cons d w => cases d; exact ih plus _; exact jh plus _
    · rw [ih plus,jh plus]

theorem no_junctionL (j : strictL N p ∨ nf r=true) :
    junction N p l r=false := by
  unfold junction
  rcases j with h|h
  · have ne := h.2
    unfold tie at ne
    simp [ne]
  · simp [h]

theorem no_junctionR (j : priority N p=true ∨ nf l=true) :
    junction N p l r=false := by
  unfold junction
  rcases j with h|h
  · have ne : p % period N ≠ 1 := fun k => by have := tie_pref (N:=N) (p:=p) k; rw [this] at h; contradiction
    simp [ne]
  · simp [h]

theorem read_left (j : strictL N p ∨ nf r=true) (g : scan r=[]) (h : nf l=false) :
    collect N p (l ⋄ r) w = collect N (p+1) l w := by
  rw [collect.eq_def]
  dsimp only
  rw [no_junctionL j]
  simp [collect_empty (clean g).1,entryAt,event,eye_off h,takeHere]

theorem read_right (j : priority N p=true ∨ nf l=true) (g : scan l=[]) (e : eye l=none) :
    collect N p (l ⋄ r) w = collect N (p+1) r w := by
  rw [collect.eq_def]
  dsimp only
  rw [no_junctionR j]
  simp [collect_empty (clean g).1,entryAt,event,e,takeHere]

theorem read_badge (na : nf a=true) (nb : nf b=true) :
    collect N p (badge a ⋄ b) w = takeHere w [(a,b)] := by
  have n : nf (badge a)=true := by simp [na]
  have y : badgeOf (badge a)=some a := rfl
  rw [collect.eq_def]
  dsimp only
  rw [no_junctionR (.inr n)]
  simp [collect_empty (clean (scan_nf n)).1,collect_empty (clean (scan_nf nb)).1,
    entryAt,y,event,eye,n]

theorem read_done (M : Protocol N X) (h d t w) :
    collect N 2 (M.stamp h d ⋄ t) w =
      takeHere w [M.item h d] ++ collect N 3 t w := by
  have off : nf (M.stamp h d)=false := nf_redex ..
  rw [collect.eq_def]
  dsimp only
  rw [no_junctionR (.inl (at_two _))]
  have e : entryAt (M.stamp h d) t=[] := by simp [entryAt,event,eye_off off]
  simp only [e,show takeHere w []=[] by simp [takeHere],List.append_nil]
  rw [Protocol.stamp,read_badge (M.labNF h d) (M.argNF h)]
  rfl

theorem read_fork (nl : nf l=false) (nr : nf r=false) (N w) :
    collect N 1 (l ⋄ r) w =
      match w with
      | [] => []
      | false::v => collect N 2 l v
      | true::v => collect N 2 r v := by
  have j : junction N 1 l r=true := by
    simp [junction,show 1 % period N=1 from tie_one N,nl,nr]
  rw [collect.eq_def]
  dsimp only
  rw [j]; rfl

end Branch
end DepthS
