import DepthRawAtomic
import DepthStream

/-! Invisible divergence uses the existing protected left branch.
No extra term and no identity edges are inserted. -/
namespace Live.Branch.Raw
open TwoScans TwoScans.Term
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
open DepthS.Branch (Machine₂)
open DepthS.Branch.Machine₂ (point)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable {s₀ t u v : Term} {w : History} {d : Bool}
local infixl:70 " ⋄ " => Term.app

def Path (s₀ : Term) (g : Nat → Term) := g 0=s₀ ∧ ∀ i, Step (g i) (g (i+1))

variable {g : Nat → Term} {a : Tags Q Γ}

theorem Path.segment (h : Path s₀ g) {i j : Nat} (le : i≤j) : Reach (g i) (g j) := by
  induction le with
  | refl => exact .refl
  | step _ ih => exact ih.tail (h.2 _)

theorem Path.reached (h : Path s₀ g) (i : Nat) : Reach s₀ (g i) :=
  h.1 ▸ h.segment (Nat.zero_le i)

theorem dark_moves (h : Dark t) : ∃ v, Step t v := by
  cases t with
  | s => contradiction
  | app a b =>
    cases a with
    | s => exact (StarlingAlgebra.one_short _ h).elim
    | app c d =>
      cases c with
      | s => exact (pair_cold _ _ h).elim
      | app e f =>
        cases e with
        | s => exact ⟨_,.root ..⟩
        | app l r =>
          have next : ∀ a b c d : Term, ∃ z, Step (a ⋄ b ⋄ c ⋄ d) z := by
            intro a
            induction a with
            | s => exact fun b c d => ⟨_,.root ..⟩
            | app l r ih _ =>
              intro b c d
              obtain ⟨z,k⟩ := ih r b c
              exact ⟨_,.left _ k⟩
          exact next _ _ _ _

theorem changed (h : Step t u) : t≠u := by
  induction h with
  | root l r x =>
    intro he
    have e := (Term.app.inj (Term.app.inj he).1).1
    have f := congrArg size e
    simp [size] at f
  | left _ _ ih => exact fun e => ih (Term.app.inj e).1
  | right _ _ ih => exact fun e => ih (Term.app.inj e).2

theorem same_right {n m : Nat} (e : prepare n m t=prepare n m u) :
    visible n m t=visible n m u := by
  funext w
  cases w with
  | nil => rfl
  | cons b w => simp only [visible,walk,choose,seqS,e]

theorem silent_move (e : Store Q Γ) (h : Heap Q Γ)
    (r : Reach (e.call h) t) (n m : Nat) :
    ∃ u, Step t u ∧ visible n m t=visible n m u := by
  have ha : TwoScans.Frames.nf (s ⋄ cap)=true := by simp
  have hb : TwoScans.Frames.nf (s ⋄ e.enc h.focus)=true := by simp
  have hc : TwoScans.Frames.nf (cellG (e.enc h.opposite))=true := by simp
  have off (a b c) : R (pair a b ⋄ c)=none := by
    simp [R,step,pair_cold]
  rcases (unique_root ha hb hc).cases' r with rfl|s₁
  · refine ⟨_,(unique_root ha hb hc).1,same_right ?_⟩
    change prepare n m (pair _ _ ⋄ _) = prepare n m (pair _ _ ⋄ _)
    simp only [prepare,seqS,off,Option.bind_none]
  rcases (unique_root nf_cap hc (e.nc h)).cases' s₁ with rfl|s₂
  · refine ⟨_,(unique_root nf_cap hc (e.nc h)).1,same_right ?_⟩
    have hit : R (cap ⋄ e.ctx h ⋄ e.next h) = some (e.next h) := by
      rw [R,step,ite_eq_left (hot_cap _)]
      rfl
    have cold : R (e.next h) = none := off ..
    change prepare n m (pair _ _ ⋄ _) = prepare n m (cap ⋄ e.ctx h ⋄ e.next h)
    simp [prepare,seqS,off,hit,seek,cold]
  obtain ⟨l,r₀,rfl,ll,_⟩ := (hot_cap (e.ctx h)).cone s₂
  have a := (hot_cap _).future ll
  obtain ⟨d,k⟩ := dark_moves a
  refine ⟨_,.left _ k,same_right ?_⟩
  have i : R (l ⋄ r₀)=R (d ⋄ r₀) := by
    simp [R,step,a,a.after k,Shield.pick]
  simp only [prepare,seqS,i]

variable (a : Tags Q Γ) (δ : Rules Q Γ) (blank : Γ) (x : Tape Q Γ)

theorem wait_at (r : Reach (seed a δ blank x) t) :
    ∃ g, Path t g ∧ (∀ i, view a (g i)=view a t) ∧ ∀ i, atomic a (g i) (g (i+1)) := by
  let P (u : Term) := Reach (seed a δ blank x) u ∧ view a u=view a t
  have one (u) (h : P u) : ∃ v, Step u v ∧ P v := by
    obtain ⟨v,e,k⟩ := silent_move (memory a δ blank) (Heap.initial x) h.1 a.items.length (width a)
    exact ⟨v,e,h.1.tail e,k.symm.trans h.2⟩
  obtain ⟨g,f,s,k⟩ := DepthS.Branch.path_of_serial (x:=t) Step P ⟨r,rfl⟩ one
  refine ⟨g,⟨f,s⟩,fun i => (k i).2,fun i => ⟨s i,fun w _ h _ => ?_⟩⟩
  exact (h.1 ((congrFun ((k (i+1)).2.trans (k i).2.symm) w).mp h.2)).elim

end Live.Branch.Raw
