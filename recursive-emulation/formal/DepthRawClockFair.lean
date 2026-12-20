import DepthRawClocks

/-! Fairness of arbitrary interleavings. A component projection may
stutter while another component contracts. Cofinality applies directly
to the projections, without making such stutters into S edges. -/
namespace Live.Branch.Raw.Uniform.Clocks
open TwoScans TwoScans.Term Shield
open MultiwayObstruction (Reach)
open MultiwayChain (full full_cofinal develops)
variable {t a b s₀ : Term} {g h : Nat → Term}

def slot₁ : Term → Term
  | app (app s (app (app s t) _)) _ => t
  | _ => s
def slot₂ : Term → Term
  | app (app s (app (app s _) a)) _ => a
  | _ => s
def slot₃ : Term → Term
  | app _ b => b
  | _ => s

@[simp] theorem slot₁_frame (t a b) : slot₁ (frame t a b)=t := rfl
@[simp] theorem slot₂_frame (t a b) : slot₂ (frame t a b)=a := rfl
@[simp] theorem slot₃_frame (t a b) : slot₃ (frame t a b)=b := rfl

theorem reassemble (p : Path (frame t a b) g) (i : Nat) :
    g i=frame (slot₁ (g i)) (slot₂ (g i)) (slot₃ (g i)) := by
  obtain ⟨_,_,_,e,_⟩ := reach_split (p.reached i)
  rw [e]; rfl

theorem component_segment (p : Path (frame t a b) g) {i j : Nat} (e : i≤j) :
    Reach (slot₁ (g i)) (slot₁ (g j)) ∧ Reach (slot₂ (g i)) (slot₂ (g j)) ∧
    Reach (slot₃ (g i)) (slot₃ (g j)) := by
  have k := p.segment e
  rw [reassemble p i,reassemble p j] at k
  exact reach_iff.mp k

def CofinalIn (s₀ : Term) (h : Nat → Term) :=
  ∀ u, Reach s₀ u → ∃ j, Reach u (h j)

/-- Development fairness is exactly the componentwise cofinality of
three stuttering projections. There is no prescribed interleaving. -/
theorem fair_components (p : Path (frame t a b) g) :
    DevelopmentFair g ↔ CofinalIn t (slot₁ ∘ g) ∧ CofinalIn a (slot₂ ∘ g) ∧
      CofinalIn b (slot₃ ∘ g) := by
  rw [fair_iff p]
  constructor
  · intro h
    refine ⟨fun u r => ?_,fun u r => ?_,fun u r => ?_⟩
    · obtain ⟨j,l⟩ := h _ (reach₁ r)
      rw [reassemble p j] at l
      exact ⟨j,(reach_iff.mp l).1⟩
    · obtain ⟨j,l⟩ := h _ (reach₂ r)
      rw [reassemble p j] at l
      exact ⟨j,(reach_iff.mp l).2.1⟩
    · obtain ⟨j,l⟩ := h _ (reach₃ r)
      rw [reassemble p j] at l
      exact ⟨j,(reach_iff.mp l).2.2⟩
  · rintro ⟨f₁,f₂,f₃⟩ u r
    obtain ⟨t',a',b',rfl,x,y,z⟩ := reach_split r
    obtain ⟨i,l⟩ := f₁ _ x
    obtain ⟨j,m⟩ := f₂ _ y
    obtain ⟨k,n⟩ := f₃ _ z
    let d := max (max i j) k
    refine ⟨d,?_⟩
    rw [reassemble p d,reach_iff]
    exact ⟨l.trans (component_segment p (show i≤d by unfold d; omega)).1,
      m.trans (component_segment p (show j≤d by unfold d; omega)).2.1,
      n.trans (component_segment p (show k≤d by unfold d; omega)).2.2⟩

/-- It suffices to catch up with complete developments in the first
two slots and a fair single-step path in the third. The checkpoints
need neither an upper delay bound nor a fixed physical schedule. -/
theorem fair_checkpoints (p : Path (frame t a b) g) (q : Path b h) (f : DevelopmentFair h)
    (hits : ∀ i, ∃ n t' a', g n=frame t' a' (h i) ∧
      Reach (full t i) t' ∧ Reach (full a i) a') : DevelopmentFair g := by
  apply (fair_components p).mpr
  refine ⟨fun u r => ?_,fun u r => ?_,fun u r => ?_⟩
  · obtain ⟨i,e⟩ := full_cofinal r
    obtain ⟨n,t',a',eq,l,_⟩ := hits i
    exact ⟨n,by rw [Function.comp_apply,eq]; exact e.trans l⟩
  · obtain ⟨i,e⟩ := full_cofinal r
    obtain ⟨n,t',a',eq,_,l⟩ := hits i
    exact ⟨n,by rw [Function.comp_apply,eq]; exact e.trans l⟩
  · obtain ⟨i,e⟩ := (fair_iff q).mp f u r
    obtain ⟨n,t',a',eq,_⟩ := hits i
    exact ⟨n,by rw [Function.comp_apply,eq]; exact e⟩

def Unbounded (s₀ : Term) := ∀ N, ∃ u, Reach s₀ u ∧ N < size u

theorem clock_unbounded (r : Reach clock b) : Unbounded b := clock_grow r

theorem CofinalIn.large (f : CofinalIn s₀ h) (big : Unbounded s₀)
    (mono : ∀ ⦃i j⦄, i≤j → Reach (h i) (h j)) (N : Nat) :
    ∃ n, ∀ j≥n, N < size (h j) := by
  obtain ⟨u,r,k⟩ := big N
  obtain ⟨n,q⟩ := f u r
  exact ⟨n,fun _ e => k.trans_le (size_reach (q.trans (mono e)))⟩

theorem CofinalIn.changes (f : CofinalIn s₀ h) (big : Unbounded s₀)
    (mono : ∀ ⦃i j⦄, i≤j → Reach (h i) (h j)) (N : Nat) :
    ∃ n≥N, h n≠h (n+1) := by
  obtain ⟨n,bound⟩ := f.large big mono (size (h N))
  by_contra no
  have eq (j : Nat) (e : N ≤ j) : h j=h N := by
    induction e with
    | refl => rfl
    | @step i le ih =>
      have k : h i=h (i+1) := Classical.byContradiction fun ne => no ⟨i,le,ne⟩
      exact k.symm.trans ih
  have k := bound (max N n) (le_max_right _ _)
  rw [eq _ (le_max_left _ _)] at k
  exact Nat.lt_irrefl _ k

theorem first_moves (p : Path (frame t a b) g) (f : DevelopmentFair g)
    (big : Unbounded t) (N : Nat) :
    ∃ n≥N, ∃ t' a' b' u, g n=frame t' a' b' ∧ g (n+1)=frame u a' b' ∧ Step t' u := by
  obtain ⟨n,e,h⟩ := ((fair_components p).mp f).1.changes big
    (fun _ _ l => (component_segment p l).1) N
  obtain ⟨t',a',b',eq,_⟩ := reach_split (p.reached n)
  have st := p.2 n
  rw [eq] at st
  rcases step_split st with ⟨u,z,k⟩|⟨u,z,k⟩|⟨u,z,k⟩
  · exact ⟨n,e,_,_,_,_,eq,z,k⟩
  · simp [eq,z] at h
  · simp [eq,z] at h

theorem second_moves (p : Path (frame t a b) g) (f : DevelopmentFair g)
    (big : Unbounded a) (N : Nat) :
    ∃ n≥N, ∃ t' a' b' u, g n=frame t' a' b' ∧ g (n+1)=frame t' u b' ∧ Step a' u := by
  obtain ⟨n,e,h⟩ := ((fair_components p).mp f).2.1.changes big
    (fun _ _ l => (component_segment p l).2.1) N
  obtain ⟨t',a',b',eq,_⟩ := reach_split (p.reached n)
  have st := p.2 n
  rw [eq] at st
  rcases step_split st with ⟨u,z,k⟩|⟨u,z,k⟩|⟨u,z,k⟩
  · simp [eq,z] at h
  · exact ⟨n,e,_,_,_,_,eq,z,k⟩
  · simp [eq,z] at h

theorem third_moves (p : Path (frame t a b) g) (f : DevelopmentFair g)
    (big : Unbounded b) (N : Nat) :
    ∃ n≥N, ∃ t' a' b' u, g n=frame t' a' b' ∧ g (n+1)=frame t' a' u ∧ Step b' u := by
  obtain ⟨n,e,h⟩ := ((fair_components p).mp f).2.2.changes big
    (fun _ _ l => (component_segment p l).2.2) N
  obtain ⟨t',a',b',eq,_⟩ := reach_split (p.reached n)
  have st := p.2 n
  rw [eq] at st
  rcases step_split st with ⟨u,z,k⟩|⟨u,z,k⟩|⟨u,z,k⟩
  · simp [eq,z] at h
  · simp [eq,z] at h
  · exact ⟨n,e,_,_,_,_,eq,z,k⟩

end Live.Branch.Raw.Uniform.Clocks
