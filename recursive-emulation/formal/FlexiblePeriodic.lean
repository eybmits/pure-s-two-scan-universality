import FlexibleVariation

/-! Any finite set of pairwise distinct depth-driven trajectories can be
separated by purely periodic priority words with a common period. -/
namespace DepthS.Flexible
open TwoScans TwoScans.Term
variable {N p : Nat} {ρ σ : Policy}

def Agree (ρ σ : Policy) (n : Nat) := ∀ w, w.length < n → ρ w=σ w

theorem Agree.shorter {m n} (a : Agree ρ σ n) (le : m ≤ n) : Agree ρ σ m :=
  fun _ h => a _ (lt_of_lt_of_le h le)

theorem Agree.below {m n} (a : Agree ρ σ (n+1)) (b : Bool) (le : m ≤ n) :
    Agree (Flexible.below ρ b) (Flexible.below σ b) m := by
  intro w h
  exact a (b::w) (by simp; omega)

theorem finite_pick (N p : Nat) (t : Term) :
    ∃ n, ∀ ρ σ, Agree ρ σ n → pick N p ρ t=pick N p σ t := by
  induction t generalizing p with
  | s => exact ⟨0,fun _ _ _ => rfl⟩
  | app l r ih jh =>
    obtain ⟨m,a⟩ := ih (p+1)
    obtain ⟨n,b⟩ := jh (p+1)
    refine ⟨max m n+1,fun ρ σ e => ?_⟩
    rw [pick,pick,side,side,e [] (by simp),
        a _ _ (e.below false (le_max_left _ _)),b _ _ (e.below true (le_max_right _ _))]

theorem finite_orbit (N p : Nat) (t : Term) (ρ : Policy) (i : Nat) :
    ∃ n, ∀ σ, Agree ρ σ n → orbit N p ρ t i=orbit N p σ t i := by
  induction i with
  | zero => exact ⟨0,fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨m,a⟩ := ih
    obtain ⟨n,b⟩ := finite_pick N p (orbit N p ρ t i)
    refine ⟨max m n,fun σ e => ?_⟩
    unfold orbit at *
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
        ←a σ (e.shorter (le_max_left _ _)),b _ _ (e.shorter (le_max_right _ _))]

def cycle (d : Nat) (w : List Bool) : Policy :=
  fun a => w[a.length % d]?.getD false

theorem cycle_agrees {d n : Nat} (w : List Bool) (h : n ≤ d) :
    Agree (schedule w) (cycle d w) n := by
  intro a ha
  simp [schedule,cycle,Nat.mod_eq_of_lt (lt_of_lt_of_le ha h)]

/-- The combined priority depends only on the physical depth modulo
the stated period, with no transient and no dependence on path bits. -/
theorem periodic (N c : Nat) (w : List Bool) :
    ∀ a b : List Bool, a.length % (c * period N)=b.length % (c * period N) →
      side N a.length (fun v => cycle (c * period N) w (a++v)) =
      side N b.length (fun v => cycle (c * period N) w (b++v)) := by
  intro a b e
  have eq := congrArg (· % period N) e
  simp only [Nat.mod_mod_of_dvd _ (dvd_mul_left (period N) c)] at eq
  simp only [side,priority,cycle,List.append_nil,e,eq]

theorem preserve {I : Type} [Fintype I] (N : Nat) (t : Term)
    (f : I → List Bool)
    (h : Function.Injective (fun i => orbit N 0 (schedule (f i)) t)) :
    ∃ c : Nat, 0<c ∧ Function.Injective
      (fun i => orbit N 0 (cycle (c * period N) (f i)) t) := by
  classical
  have sep (ij : I × I) : ∃ n, ∀ d ≥ n,
      orbit N 0 (cycle d (f ij.1)) t=orbit N 0 (cycle d (f ij.2)) t → ij.1=ij.2 := by
    by_cases b : ij.1=ij.2
    · exact ⟨0,fun _ _ _ => b⟩
    have ne : orbit N 0 (schedule (f ij.1)) t≠orbit N 0 (schedule (f ij.2)) t :=
      fun g => b (h g)
    obtain ⟨j,diff⟩ := Function.ne_iff.mp ne
    obtain ⟨m,a⟩ := finite_orbit N 0 t (schedule (f ij.1)) j
    obtain ⟨n,v⟩ := finite_orbit N 0 t (schedule (f ij.2)) j
    refine ⟨max m n,fun d le eq => ?_⟩
    apply False.elim
    apply diff
    rw [a _ (cycle_agrees _ ((le_max_left _ _).trans le)),
        v _ (cycle_agrees _ ((le_max_right _ _).trans le)),eq]
  choose n a using sep
  let c := Finset.univ.sup n + 1
  refine ⟨c,Nat.succ_pos _,fun i j eq => a (i,j) (c * period N) ?_ eq⟩
  have b : n (i,j) ≤ Finset.univ.sup n := Finset.le_sup (f:=n) (Finset.mem_univ _)
  exact (b.trans (Nat.le_succ _)).trans (Nat.le_mul_of_pos_right _ (by unfold period; omega))

theorem periodic_variation (p x : Word) (k : Nat) :
    ∃ (c : Nat) (f : (Fin k → Bool) → List Bool), 0<c ∧ Function.Injective
      (fun i => orbit 162 0 (cycle (c * 290) (f i)) (seed p x)) := by
  obtain ⟨f,h⟩ := variation p x k
  obtain ⟨c,a,b⟩ := preserve _ _ f h
  exact ⟨c,f,a,b⟩

end DepthS.Flexible
