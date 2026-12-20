import DepthRawSpectrum

/-!
Three independent S terms under two inert pairing nodes. Each contraction
acts on exactly one component. A fixed one-state, one-symbol input supplies
an inexhaustible component whose size can exceed any prescribed threshold.
-/
namespace Live.Branch.Raw.Uniform.Clocks
open TwoScans TwoScans.Term DirectMemory Shield
open MultiwayObstruction (Reach)
open DepthS.Branch (Machine₂)
variable {t u a b t' a' b' : Term} {q k : Nat}

def frame (t a b : Term) := DirectS.pair (DirectS.pair t a) b

theorem frame_inj : frame t a b=frame t' a' b' ↔ t=t' ∧ a=a' ∧ b=b' := by
  simp [frame,DirectS.pair,and_assoc]

theorem step_ne (e : Step t u) : t≠u := Raw.changed e

theorem step₁ (e : Step t t') : Step (frame t a b) (frame t' a b) :=
  .left _ (.right _ (.left _ (.right _ e)))

theorem step₂ (e : Step a a') : Step (frame t a b) (frame t a' b) :=
  .left _ (.right _ (.right _ e))

theorem step₃ (e : Step b b') : Step (frame t a b) (frame t a b') :=
  .right _ e

theorem step_split (e : Step (frame t a b) u) :
    (∃ z, u=frame z a b ∧ Step t z) ∨ (∃ z, u=frame t z b ∧ Step a z) ∨
    ∃ z, u=frame t a z ∧ Step b z := by
  rcases pair_move e with ⟨i,rfl,h⟩|⟨j,rfl,h⟩
  · rcases pair_move h with ⟨z,rfl,p⟩|⟨z,rfl,p⟩
    · exact .inl ⟨z,rfl,p⟩
    · exact .inr (.inl ⟨z,rfl,p⟩)
  · exact .inr (.inr ⟨j,rfl,h⟩)

theorem step_iff : Step (frame t a b) (frame t' a' b') ↔
    (Step t t' ∧ a=a' ∧ b=b') ∨ (t=t' ∧ Step a a' ∧ b=b') ∨ (t=t' ∧ a=a' ∧ Step b b') := by
  constructor
  · intro h
    rcases step_split h with ⟨z,e,p⟩|⟨z,e,p⟩|⟨z,e,p⟩
    all_goals obtain ⟨rfl,rfl,rfl⟩ := frame_inj.mp e
    · exact .inl ⟨p,rfl,rfl⟩
    · exact .inr (.inl ⟨rfl,p,rfl⟩)
    · exact .inr (.inr ⟨rfl,rfl,p⟩)
  · rintro (⟨e,rfl,rfl⟩|⟨rfl,e,rfl⟩|⟨rfl,rfl,e⟩)
    · exact step₁ e
    · exact step₂ e
    · exact step₃ e

theorem reach_split (r : Reach (frame t a b) u) :
    ∃ t' a' b', u=frame t' a' b' ∧ Reach t t' ∧ Reach a a' ∧ Reach b b' := by
  induction r with
  | refl => exact ⟨_,_,_,rfl,.refl,.refl,.refl⟩
  | tail _ e ih =>
    obtain ⟨i,j,k,rfl,x,y,z⟩ := ih
    rcases step_split e with ⟨_,rfl,h⟩|⟨_,rfl,h⟩|⟨_,rfl,h⟩
    · exact ⟨_,_,_,rfl,x.tail h,y,z⟩
    · exact ⟨_,_,_,rfl,x,y.tail h,z⟩
    · exact ⟨_,_,_,rfl,x,y,z.tail h⟩

theorem reach₁ (r : Reach t t') : Reach (frame t a b) (frame t' a b) :=
  r.lift (fun y => frame y a b) (fun _ _ h => step₁ h)
theorem reach₂ (r : Reach a a') : Reach (frame t a b) (frame t a' b) :=
  r.lift (fun y => frame t y b) (fun _ _ h => step₂ h)
theorem reach₃ (r : Reach b b') : Reach (frame t a b) (frame t a b') :=
  r.lift (fun y => frame t a y) (fun _ _ h => step₃ h)

theorem reach_iff : Reach (frame t a b) (frame t' a' b') ↔
    Reach t t' ∧ Reach a a' ∧ Reach b b' := by
  constructor
  · intro r
    obtain ⟨i,j,k,e,h⟩ := reach_split r
    obtain ⟨rfl,rfl,rfl⟩ := frame_inj.mp e
    exact h
  · rintro ⟨l,r,h⟩
    exact (reach₁ l).trans ((reach₂ r).trans (reach₃ h))

theorem size_step (e : Step t u) : size t ≤ size u := by
  induction e with
  | root l r x => have := sizePos x; simp only [size]; omega
  | left _ _ ih | right _ _ ih => simp only [size]; omega

theorem size_reach (r : Reach t u) : size t ≤ size u := by
  induction r with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (size_step e)

variable (m : Machine₂ (Letters q) (Letters k)) (x : Tape (Letters q) (Letters k))

theorem depth (r : Reach (input m x) t) {w : History} (e : present t w) : w.length < size t := by
  obtain ⟨z,rfl,_⟩ := unwrap_reach r
  have h := finite_depth _ _ _ _ e
  simp only [wrap,DirectS.pair,size]
  omega

theorem grow (r : Reach (input m x) t) (N : Nat) :
    ∃ u, Reach t u ∧ N < size u := by
  let w := List.replicate N false
  by_cases h : present t w
  · exact ⟨t,.refl,by simpa [w] using depth m x r h⟩
  obtain ⟨i,j,p,e,_,k⟩ := downstream m x r h
  exact ⟨j,p.tail e,by simpa [w] using depth m x (r.trans (p.tail e)) k⟩

def singleton : Machine₂ (Letters 0) (Letters 0) where
  states := alphabet 0
  symbols := alphabet 0
  delta := fun _ q s => ⟨q,s,true⟩
  blank := default
  label := fun d _ _ => .bit d

def emptyTape : Tape (Letters 0) (Letters 0) := ⟨⟨default,true⟩,[],[]⟩
def clock := input singleton emptyTape

theorem clock_fair : ∃ g, Path clock g ∧ DevelopmentFair g :=
  fair_exists singleton emptyTape .refl

theorem clock_step (r : Reach clock t) : ∃ u, Step t u := by
  obtain ⟨g,p,_⟩ := fair_exists singleton emptyTape r
  exact ⟨g 1,by simpa only [p.1] using p.2 0⟩

theorem clock_grow (r : Reach clock t) (N : Nat) : ∃ u, Reach t u ∧ N < size u :=
  grow singleton emptyTape r N

theorem clock_fair_grow {g : Nat → Term} (p : Path clock g) (f : DevelopmentFair g) (N : Nat) :
    ∃ n, ∀ j≥n, N < size (g j) := by
  obtain ⟨u,h,s⟩ := clock_grow .refl N
  obtain ⟨n,k⟩ := (fair_iff p).mp f u h
  exact ⟨n,fun _ l => s.trans_le (size_reach (k.trans (p.segment l)))⟩

end Live.Branch.Raw.Uniform.Clocks
