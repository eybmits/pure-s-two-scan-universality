import FlexibleOrder

/-! A fixed choice at each address is enough to preserve a single line of
descent. After the first contraction at a fork the other arm is still a
single redex. The postorder always returns to the selected arm. -/
namespace DepthS.Flexible
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory Branch
local infixl:70 " ⋄ " => Term.app

variable {N p q n : Nat} {ρ : Policy} {X : Type} {M : Protocol N X}
  {t u v l r : Term} {h : X}

inductive Focus (M : Protocol N X) : Nat → Policy → Term → Prop
  | fork (h : X) (ρ : Policy) : Focus M 1 ρ (M.fork h)
  | hop {p : Nat} {ρ : Policy} {t u : Term} : Forced N p t u → Focus M p ρ u → Focus M p ρ t
  | left {p : Nat} {ρ : Policy} {l r : Term} : (strictL N p ∨ nf r=true) →
      Focus M (p+1) (below ρ false) l → Focus M p ρ (l ⋄ r)
  | right {p : Nat} {ρ : Policy} {l r : Term} : (priority N p=true ∨ nf l=true) →
      Focus M (p+1) (below ρ true) r → Focus M p ρ (l ⋄ r)
  | choseL {ρ : Policy} {l r : Term} : ρ []=false → deep r=false →
      Focus M 2 (below ρ false) l → Focus M 1 ρ (l ⋄ r)
  | choseR {ρ : Policy} {l r : Term} : ρ []=true → deep l=false →
      Focus M 2 (below ρ true) r → Focus M 1 ρ (l ⋄ r)
  | shift {p q : Nat} {ρ : Policy} {t : Term} : p % period N=q % period N →
      Focus M q ρ t → Focus M p ρ t

theorem extend (path : Via N p t q u n) (fin : ∀ σ, Focus M q σ u) (ρ : Policy) : Focus M p ρ t := by
  unfold Via at path
  generalize hw : ([] : List Event) = w at path
  induction path generalizing ρ with
  | done => exact fin _
  | hop f _ _ ih => exact .hop f (ih fin _ hw)
  | left j _ _ ih => exact .left j (ih fin _ hw)
  | right j _ _ _ ih => exact .right j (ih fin _ hw)
  | commit => contradiction
  | reset eq _ ih => exact .shift eq (ih fin _ hw)

theorem enter (path : Via N p t 1 (M.fork h) n) (ρ : Policy) : Focus M p ρ t :=
  extend path (fun _ => .fork h _) _

theorem left_pick (j : side N p ρ=false ∨ nf r=true)
    (a : pick N (p+1) (below ρ false) l=some u) :
    pick N p ρ (l ⋄ r)=some (u ⋄ r) := by
  obtain ⟨_,m,_⟩ := picked a
  rw [pick,m.busy]
  rcases j with e|e <;> simp [e,a]

theorem right_pick (j : side N p ρ=true ∨ nf l=true)
    (a : pick N (p+1) (below ρ true) r=some u) :
    pick N p ρ (l ⋄ r)=some (l ⋄ u) := by
  obtain ⟨_,m,_⟩ := picked a
  rw [pick,m.busy]
  rcases j with e|e <;> simp [e,a]

theorem sideL (ρ : Policy) (j : strictL N p ∨ nf r=true) :
    side N p ρ=false ∨ nf r=true := by
  rcases j with ⟨a,b⟩|e
  · unfold tie at b; exact .inl (by simp [side,a,b])
  · exact .inr e

theorem sideR (ρ : Policy) (j : priority N p=true ∨ nf l=true) :
    side N p ρ=true ∨ nf l=true := by
  rcases j with a|e
  · have b : ¬tie N p := fun h => by rw [tie_pref h] at a; contradiction
    unfold tie at b; exact .inl (by simp [side,a,b])
  · exact .inr e

theorem at_one (N : Nat) (ρ : Policy) : side N 1 ρ=ρ [] :=
  ite_eq_left (tie_one _)

theorem commit (ok : M.Simulates) (ρ : Policy) (h : X) (b : Bool) :
    ∃ u, pick N 2 ρ (M.fresh h b)=some u ∧ Line N 2 (M.fresh h b) u ∧ Focus M 2 ρ u := by
  obtain ⟨_,path⟩ := ok h b
  have move := commitMove M h b
  exact ⟨_,fixed move _,forced_line move,.right (.inl (at_two _)) (enter path _)⟩

theorem arm (M : Protocol N X) (h : X) (b : Bool) : deep (M.fresh h b)=false := by
  simp [Protocol.fresh,Protocol.cmd,deep,M.labNF,M.argNF,M.bodyNF]

theorem Focus.step (ok : M.Simulates) (a : Focus M p ρ t) :
    ∃ u, pick N p ρ t=some u ∧ Line N p t u ∧ Focus M p ρ u := by
  induction a with
  | fork h ρ =>
    unfold Protocol.fork
    cases j : ρ [] with
    | false =>
      obtain ⟨u,a,b,c⟩ := commit ok (Flexible.below ρ false) h false
      have g := arm M h true
      exact ⟨_,left_pick (.inl ((at_one _ _).trans j)) a,
        .left (.inl (tie_pref (tie_one _))) (.inr (.inr g)) b,.choseL j g c⟩
    | true =>
      obtain ⟨u,a,b,c⟩ := commit ok (Flexible.below ρ true) h true
      have g := arm M h false
      exact ⟨_,right_pick (.inl ((at_one _ _).trans j)) a,
        .right (.inr (.inl (tie_one _))) (.inr (.inr g)) b,.choseR j g c⟩
  | hop f b _ => exact ⟨_,fixed f _,forced_line f,b⟩
  | left j _ ih =>
    obtain ⟨_,a,b,c⟩ := ih
    exact ⟨_,left_pick (sideL _ j) a,.left (relax j) (eligL j) b,.left j c⟩
  | right j _ ih =>
    obtain ⟨_,a,b,c⟩ := ih
    exact ⟨_,right_pick (sideR _ j) a,.right (allowR j) (eligR j) b,.right j c⟩
  | choseL j g _ ih =>
    obtain ⟨_,a,b,c⟩ := ih
    exact ⟨_,left_pick (.inl ((at_one _ _).trans j)) a,
      .left (.inl (tie_pref (tie_one _))) (.inr (.inr g)) b,.choseL j g c⟩
  | choseR j g _ ih =>
    obtain ⟨_,a,b,c⟩ := ih
    exact ⟨_,right_pick (.inl ((at_one _ _).trans j)) a,
      .right (.inr (.inl (tie_one _))) (.inr (.inr g)) b,.choseR j g c⟩
  | shift eq _ ih =>
    obtain ⟨_,a,b,c⟩ := ih
    exact ⟨_,(phase eq _ _).trans a,b.phase eq,.shift eq c⟩

def orbit (N p : Nat) (ρ : Policy) (t : Term) (i : Nat) :=
  (fun t => (pick N p ρ t).getD t)^[i] t

theorem orbit_step (ok : M.Simulates) (a : Focus M p ρ t) (i : Nat) :
    let r := orbit N p ρ t
    Focus M p ρ (r i) ∧ First N p ρ (r i) (r (i+1)) ∧ Line N p (r i) (r (i+1)) := by
  have g : Focus M p ρ (orbit N p ρ t i) := by
    induction i with
    | zero => exact a
    | succ i ih =>
      obtain ⟨_,e,_,m⟩ := ih.step ok
      unfold orbit at *
      rw [Function.iterate_succ_apply',e]
      exact m
  obtain ⟨_,e,j,_⟩ := g.step ok
  refine ⟨g,?_⟩
  unfold orbit at *
  rw [Function.iterate_succ_apply',e]
  exact ⟨picked e,j⟩

theorem launch {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (m : Machine₂ Q Γ)
    (x : Tape Q Γ) (ρ : Policy) : Focus m.compiler.protocol 0 ρ (m.seed x) := by
  obtain ⟨_,e⟩ := m.compiler.fork_call (Branch.initial x)
  exact enter ((m.compiler.board.start x).comp e) _

theorem run_line {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (m : Machine₂ Q Γ)
    (x : Tape Q Γ) (ρ : Policy) :
    LineRun m.slots (m.seed x) (orbit m.slots 0 ρ (m.seed x)) :=
  ⟨rfl,fun i => (orbit_step m.compiler.simulates (launch m x ρ) i).2.2⟩

end DepthS.Flexible
