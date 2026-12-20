import DepthRawTrees

/-! Every prescribed infinite choice stream has a realization from the
original seed. Each logical edge occurs on a single physical contraction
of the very same path. There is no intervening change of representative. -/
namespace Live.Branch.Raw
open TwoScans TwoScans.Term
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
open DepthS.Branch (Machine₂)
open DepthS.Branch.Machine₂ (point)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable {s₀ t u v : Term} {w : History} {d : Bool}
open DepthS.Branch (stem chain chain_iff chain_le chain_edge)

def stepsOf (β : Nat → Bool) (n : Nat) := DepthS.Branch.chain (stem β n)
theorem increasing (β : Nat → Bool) : Schedule (stepsOf β) := by
  refine ⟨fun i => (chain_iff _ _).mpr List.nil_prefix,fun i => ?_⟩
  exact chain_le.mpr ⟨[β i],rfl⟩

def tip (a : Tags Q Γ) (t : Term) (w : History) := ∀ v, view a t v ↔ v <+: w

variable (a : Tags Q Γ) (δ : Rules Q Γ) (blank : Γ) (x : Tape Q Γ)
variable {g : Nat → Term} {f : Nat → Nat} {β : Nat → Bool}

theorem birth (p : Replay a (seed a δ blank x) g f (stepsOf β)) (n : Nat) :
    ∃ i, f n ≤ i ∧ i < f (n+1) ∧
      tip a (g i) (stem β n) ∧ tip a (g (i+1)) (stem β (n+1)) := by
  classical
  have monotone {i j} (e : i≤j) (v) : view a (g i) v → view a (g j) v :=
    visible_mono a δ blank x (p.path.reached i) (p.path.segment e) v
  have atCheckpoint (i) : tip a (g (f i)) (stem β i) :=
    fun w => (p.shows i w).trans (chain_iff _ _)
  let w := stem β (n+1)
  have old : ¬ view a (g (f n)) w := by
    intro h
    have := ((atCheckpoint n w).mp h).length_le
    simp [w] at this
  have new : view a (g (f (n+1))) w :=
    (atCheckpoint _ _).mpr (List.prefix_refl _)
  have open_ : ∃ j, view a (g j) w := ⟨_,new⟩
  have le : Nat.find open_ ≤ f (n+1) := Nat.find_min' open_ new
  have lt : f n < Nat.find open_ :=
    lt_of_not_ge (fun e => old (monotone e _ (Nat.find_spec open_)))
  obtain ⟨i,hi⟩ : ∃ i, Nat.find open_=i+1 := ⟨Nat.find open_-1,by omega⟩
  have yes : view a (g (i+1)) w := hi ▸ Nat.find_spec open_
  have no : ¬view a (g i) w := Nat.find_min open_ (by omega)
  have possible (v : History) : v <+: w ↔ v=w ∨ v <+: stem β n := by
    rw [← chain_iff,← chain_iff]
    change (DepthS.Branch.chain (stem β n ++ [β n])).contains v=true ↔ _
    rw [(chain_edge _ _).exact,Bool.or_eq_true,decide_eq_true_eq]
    exact or_congr eq_comm Iff.rfl
  refine ⟨i,by omega,by omega,fun v => ⟨fun b => ?_,fun b => ?_⟩,
    fun v => ⟨fun b => ?_,fun b => ?_⟩⟩
  · have c := (atCheckpoint (n+1) v).mp (monotone (by omega) v b)
    exact ((possible v).mp c).resolve_left (fun e => no (e ▸ b))
  · exact monotone (by omega) _ ((atCheckpoint n _).mpr b)
  · exact (atCheckpoint (n+1) v).mp (monotone (by omega) v b)
  · rcases (possible v).mp b with rfl|b
    · exact yes
    · exact monotone (by omega) _ ((atCheckpoint n _).mpr b)

theorem one_path (β : Nat → Bool) :
    ∃ (g : Nat → Term) (j : Nat → Nat), Path (seed a δ blank x) g ∧
      StrictMono j ∧ (∀ i, atomic a (g i) (g (i+1))) ∧
      ∀ n, tip a (g (j n)) (stem β n) ∧ tip a (g (j n+1)) (stem β (n+1)) := by
  obtain ⟨g,f,p⟩ := schedule a δ blank x (increasing β)
  choose j h using birth a δ blank x p
  refine ⟨g,j,p.path,strictMono_nat_of_lt_succ (fun i => ?_),p.one,fun i => (h i).2.2⟩
  exact lt_of_lt_of_le (h i).2.1 (h (i+1)).1

variable [Inhabited Γ] (m : Machine₂ Q Γ) (zero : m.blank=default)
include zero in
theorem config_paths (β : Nat → Bool) :
    ∃ (g : Nat → Term) (j : Nat → Nat), Path (seed a m.delta m.blank x) g ∧
      StrictMono j ∧ (∀ i, atomic a (g i) (g (i+1))) ∧
      ∀ n, tip a (g (j n)) (stem β n) ∧ tip a (g (j n+1)) (stem β (n+1)) ∧
        vertex a (g (j n)) (stem β n)=some (m.walk (point x) (stem β n)) ∧
        vertex a (g (j n+1)) (stem β (n+1))=some (m.walk (point x) (stem β (n+1))) := by
  obtain ⟨g,j,k,l,e,z⟩ := one_path a m.delta m.blank x β
  exact ⟨g,j,k,l,e,fun n => ⟨(z n).1,(z n).2,
    read a x m zero (k.reached _) (((z n).1 _).mpr (List.prefix_refl _)),
    read a x m zero (k.reached _) (((z n).2 _).mpr (List.prefix_refl _))⟩⟩

end Live.Branch.Raw
