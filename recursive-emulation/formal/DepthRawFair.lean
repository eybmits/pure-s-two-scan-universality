import DepthRawBudget

/-! No finite prefix decides whether the display will grow forever.
At every vertex there are both permanently silent continuations and
development-fair continuations. Every fair continuation exhausts the tree. -/
namespace Live.Branch.Raw.Uniform
open TwoScans TwoScans.Term
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
open DepthS.Branch (Machine₂)
open DepthS.Branch.Machine₂ (point)
variable {q k : Nat}
variable {s₀ t u v : Term} {w : History} {d : Bool}
open DirectMemory.Compiled (markerNat)
open TwoScans.Frames (nf)
open MultiwayChain (full full_cofinal develops develop_mono)
open MultiwayObstruction (develop Parallel parallel_steps)
variable {g : Nat → Term}

theorem fair_iff (p : Path t g) :
    DevelopmentFair g ↔ ∀ u, Reach t u → ∃ j, Reach u (g j) := by
  constructor
  · intro f u r
    obtain ⟨i,s⟩ := full_cofinal r
    obtain ⟨j,h⟩ := catch_up f i
    rw [p.1] at h
    exact ⟨j,s.trans h⟩
  · intro k i
    obtain ⟨j,s⟩ := k _ ((p.reached i).trans (parallel_steps (Parallel.same _).triangle))
    exact ⟨max i j,le_max_left _ _,s.trans (p.segment (le_max_right _ _))⟩

theorem finite_depth (q k : Nat) (t : Term) (w : History)
    (e : present (wrap q k t) w) : w.length<size t := by
  have g := (location ..).mp e
  obtain ⟨u,h⟩ := Option.isSome_iff_exists.mp g
  have z := walk_size _ _ w h
  have s := sizePos u
  omega

variable (m : Machine₂ (Letters q) (Letters k)) (zero : m.blank=default)
variable (x : Tape (Letters q) (Letters k))

theorem material (r : Reach (input m x) t) (v : present t w) :
    ∃ h u y, Occ u t ∧ Reach (call (keys q k) m.delta m.blank h) u ∧
      Heap.Represents h y ∧ readCall (keys q k) u=some y ∧
      readAt t w=some (Label.of q k (point y)) := by
  obtain ⟨b,rfl,c⟩ := unwrap_reach r
  have hit := (read_visible _ _ _ _ c w).mp ((location ..).mp v)
  obtain ⟨h,u,a,e,j,i,_⟩ := physical _ _ _ _ c hit
  exact ⟨h,u,_,.right e,j,a,i,by rw [reads,vertex,hit]; rfl⟩

theorem freeze (r : Reach (input m x) t) :
    ∃ g, Path t g ∧ ∀ i, decode (g i)=decode t := by
  obtain ⟨b,rfl,h⟩ := unwrap_reach r
  obtain ⟨g,p,e,_⟩ := wait_at _ _ _ _ h
  refine ⟨_,wrapped_path p,fun i => ?_⟩
  apply same
  · intro w
    rw [location,location,e]
  · intro w
    have eq := labels _ _ _ _ (h.trans (p.reached i)) h
      (fun z => by rw [e]) w
    rw [reads,reads,vertex,vertex,eq]

theorem fair_exists (r : Reach (input m x) t) : ∃ g, Path t g ∧ DevelopmentFair g := by
  have moving (i : Nat) : ∃ j ≥ i, full t j ≠ full t i := by
    have a : Reach t (full t i) := develops (t:=t) (Nat.zero_le i)
    let w := List.replicate (size (full t i)) false
    have no : ¬present (full t i) w := by
      intro h
      obtain ⟨u,h',_⟩ := unwrap_reach (r.trans a)
      rw [h'] at h
      have b := finite_depth _ _ _ _ h
      simp only [w,List.length_replicate,h',wrap,pair,size] at b
      omega
    obtain ⟨j,l,c,b,_,yes⟩ := downstream m x (r.trans a) no
    obtain ⟨n,k⟩ := full_cofinal (a.trans (c.tail b))
    refine ⟨max i n,le_max_left _ _,fun eq => ?_⟩
    have on_ := persistent m x (r.trans (a.trans (c.tail b)))
      (k.trans (develops (le_max_right i n))) w yes
    exact no (eq ▸ on_)
  obtain ⟨g,f,z,s,_,_,e⟩ := concatenate (R:=Step) (full t) (s:=t) .refl
    (fun i => develops (Nat.le_succ i)) moving
  refine ⟨g,⟨z,s⟩,(fair_iff ⟨z,s⟩).mpr (fun u c => ?_)⟩
  obtain ⟨n,h⟩ := full_cofinal c
  exact ⟨f n,by rwa [e]⟩

include zero in
theorem exhaustive (r : Reach (input m x) t) (p : Path t g) (f : DevelopmentFair g)
    (w : History) : ∃ n, ∀ j≥n, present (g j) w ∧ readAt (g j) w=some (state m x w) := by
  have ready : ∃ i, present (g i) w := by
    by_cases h : present t w
    · exact ⟨0,by rwa [p.1]⟩
    obtain ⟨i,j,a,b,_,yes⟩ := downstream m x r h
    obtain ⟨k,h⟩ := (fair_iff p).mp f j (a.tail b)
    exact ⟨k,persistent m x (r.trans (a.tail b)) h w yes⟩
  obtain ⟨n,h⟩ := ready
  refine ⟨n,fun j l => ?_⟩
  have a := persistent m x (r.trans (p.reached n)) (p.segment l) w h
  exact ⟨a,sound_all m zero x (r.trans (p.reached j)) a⟩

end Live.Branch.Raw.Uniform
