import DepthScan

/-! Distinguish the one pending application, if any, from its permanent
receipts. All three traversals visit the whole syntax tree. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app

def pending : Term → List Term
  | s => []
  | app l r => pending l ++ (if (badgeOf l).isSome then [] else
      (event l r).map (fun _ => l ⋄ r)) ++ pending r

def receipts : Term → List Event
  | s => []
  | app l r => receipts l ++ (if (badgeOf l).isSome then event l r else []) ++ receipts r

variable {l r x y z k t u v a b : Term} {N p q : Nat}

theorem clean (h : scan t=[]) : receipts t=[] ∧ pending t=[] := by
  induction t with
  | s => exact ⟨rfl,rfl⟩
  | app l r ih jh =>
    simp only [scan,List.append_eq_nil_iff] at h
    obtain ⟨a,b⟩ := ih h.1.1
    obtain ⟨c,d⟩ := jh h.2
    simp [receipts,pending,a,b,c,d,h.1.2]

theorem pending_member (nz : nf z=true) (nk : nf k=true) (occ : Occ (entry z k ⋄ x) t) :
    entry z k ⋄ x ∈ pending t := by
  induction occ with
  | here =>
    have off : badgeOf (entry z k) = none := by cases k <;> rfl
    simp [pending,off,eye,event,nz,nk]
  | left _ ih => simp [pending,ih]
  | right _ ih => simp [pending,ih]

theorem entry_views (nz : nf z=true) (nk : nf k=true) (nx : nf x=true) :
    receipts (entry z k ⋄ x) = [] ∧ pending (entry z k ⋄ x) = [entry z k ⋄ x] ∧
    scan (entry z k ⋄ x) = [(z,x)] := by
  have ne : nf (entry z k)=true := by simp [nz,nk]
  have off : badgeOf (entry z k) = none := by cases k <;> rfl
  obtain ⟨a,b⟩ := clean (scan_nf ne)
  obtain ⟨c,d⟩ := clean (scan_nf nx)
  exact ⟨by simp [receipts,a,c,off],by simp [pending,b,d,off,eye,event,nz,nk],
    scan_apply ne nx (raw_entry z k)⟩

theorem badge_views (nz : nf z=true) (nx : nf x=true) :
    receipts (badge z ⋄ x) = [(z,x)] ∧ pending (badge z ⋄ x) = [] ∧
    scan (badge z ⋄ x) = [(z,x)] := by
  have ne : nf (badge z)=true := by simp [nz]
  have on_ : badgeOf (badge z) = some z := rfl
  obtain ⟨a,b⟩ := clean (scan_nf ne)
  obtain ⟨c,d⟩ := clean (scan_nf nx)
  exact ⟨by simp [receipts,a,c,on_,event,eye,nz],by simp [pending,b,d,on_],
    scan_apply ne nx (raw_badge z)⟩

theorem split_views (off : eye l = none) (r) :
    scan (l ⋄ r) = scan l ++ scan r ∧ receipts (l ⋄ r) = receipts l ++ receipts r ∧
    pending (l ⋄ r) = pending l ++ pending r := by
  simp [scan,receipts,pending,event,off]

/-- The selected redex is the given literal subtree. -/
inductive Strikes (N : Nat) : Nat → Term → Term → Term → Prop
  | root {d : Nat} {f g x : Term} : nf (pair f g)=true → nf x=true →
      Strikes N d (pair f g ⋄ x) (pair f g ⋄ x) ((f ⋄ x) ⋄ (g ⋄ x))
  | left {d : Nat} {x l l' r : Term} :
      (priority N d=false ∨ nf r=true) → Strikes N (d+1) x l l' →
      Strikes N d x (l ⋄ r) (l' ⋄ r)
  | right {d : Nat} {x l r r' : Term} :
      (priority N d=true ∨ nf l=true) → Strikes N (d+1) x r r' →
      Strikes N d x (l ⋄ r) (l ⋄ r')

theorem Strikes.sound (h : Strikes N p x t u) : Occ x t ∧ contract N p t=some u := by
  induction h with
  | root a b => exact ⟨.here,rootStep _ _ a b⟩
  | left j _ ih => exact ⟨.left ih.1,leftStep j ih.2⟩
  | right j _ ih => exact ⟨.right ih.1,rightStep j ih.2⟩

theorem Strikes.phase (h : Strikes N p x t u) (j : q % period N = p % period N) :
    Strikes N q x t u := by
  induction h generalizing q with
  | root a b => exact .root a b
  | @left d _ _ _ _ a _ ih =>
    refine .left (by unfold priority at *; rwa [j]) (ih ?_)
    rw [Nat.add_mod q,Nat.add_mod d,j]
  | @right d _ _ _ _ a _ ih =>
    refine .right (by unfold priority at *; rwa [j]) (ih ?_)
    rw [Nat.add_mod q,Nat.add_mod d,j]

/-- The next receipts are exactly the present scan. Every pending
application is unique, last in that scan and actually contracted. -/
def Honest (N p : Nat) (t u : Term) :=
  receipts u = scan t ∧ scan t <+: scan u ∧
  ((pending t=[] ∧ receipts t=scan t) ∨ ∃ z k x, pending t=[entry z k ⋄ x] ∧
    Strikes N p (entry z k ⋄ x) t u ∧ scan t=receipts t ++ [(z,x)])

theorem Honest.phase (h : Honest N p t u) (j : q % period N = p % period N) :
    Honest N q t u := by
  refine ⟨h.1,h.2.1,?_⟩
  rcases h.2.2 with l|⟨z,k,x,a,b,c⟩
  · exact .inl l
  exact .inr ⟨z,k,x,a,b.phase j,c⟩

theorem Honest.idle (g : scan t=[]) (c : receipts u=[]) : Honest N p t u := by
  obtain ⟨a,b⟩ := clean g
  exact ⟨c.trans g.symm,by rw [g]; exact List.nil_prefix,.inl ⟨b,a.trans g.symm⟩⟩

theorem Honest.left (h : Honest N (p+1) t u) (j : priority N p=false ∨ nf r=true)
    (nt : nf t=false) (nu : nf u=false) (g : scan r=[]) : Honest N p (t ⋄ r) (u ⋄ r) := by
  obtain ⟨a,b⟩ := clean g
  obtain ⟨i,k,m⟩ := split_views (eye_off nt) r
  obtain ⟨i',k',_⟩ := split_views (eye_off nu) r
  simp only [Honest,i,k,m,i',k',a,b,g,List.append_nil]
  refine ⟨h.1,h.2.1,?_⟩
  rcases h.2.2 with left|⟨z,c,x,e,f,v⟩
  · exact .inl left
  exact .inr ⟨z,c,x,e,.left j f,v⟩

theorem Honest.right (h : Honest N (p+1) t u) (j : priority N p=true ∨ nf l=true)
    (g : eye l=none) (a : receipts l=scan l) (b : pending l=[]) :
    Honest N p (l ⋄ t) (l ⋄ u) := by
  obtain ⟨i,k,m⟩ := split_views g t
  obtain ⟨i',k',_⟩ := split_views g u
  simp only [Honest,i,k,m,i',k',a,b,List.nil_append]
  refine ⟨by rw [h.1],(List.prefix_append_right_inj _).mpr h.2.1,?_⟩
  rcases h.2.2 with ⟨s0,t0⟩|⟨z,c,x,e,f,v⟩
  · exact .inl ⟨s0,by rw [t0]⟩
  exact .inr ⟨z,c,x,e,.right j f,by rw [v,List.append_assoc]⟩

theorem Honest.commit (nz : nf z=true) (nk : nf k=true) (nx : nf x=true)
    (g : receipts (k ⋄ x)=[]) :
    Honest N p (entry z k ⋄ x) ((badge z ⋄ x) ⋄ (k ⋄ x)) := by
  have off : nf (badge z ⋄ x) = false := by simp [badge,pair]
  obtain ⟨a,b,c⟩ := entry_views nz nk nx
  obtain ⟨i,j,m⟩ := badge_views nz nx
  have v := split_views (eye_off off) (k ⋄ x)
  exact ⟨by rw [v.2.1,g,i,c,List.append_nil], by rw [v.1,c,m]; exact List.prefix_append _ _,
    .inr ⟨z,k,x,b,.root (by simp [nz,nk]) nx,by rw [c,a]; rfl⟩⟩

end DepthS
