import BranchLive

/-! The two branch locators can be composed along any finite history.
The transition table occurs in the seed. Observation uses only the
alphabet interface and a requested word of action labels. -/
namespace Live.Branch
open TwoScans TwoScans.Term
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
open MultiwayChain (full_cofinal)

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

def follow (δ : Rules Q Γ) (blank : Γ) (x : Tape Q Γ) (w : List Bool) :=
  w.foldl (fun y a => tick (δ a) blank y) x

omit [DecidableEq Q] [DecidableEq Γ] in
theorem follow_snoc (δ : Rules Q Γ) (blank : Γ) (x : Tape Q Γ) (w : List Bool) (a : Bool) :
    follow δ blank x (w ++ [a]) = tick (δ a) blank (follow δ blank x w) := by
  simp [follow,List.foldl_append]

def inspect (tags : Tags Q Γ) (w : List Bool) (t : Term) :=
  (walk tags.items.length (width tags) w t).bind (readCall tags)

theorem inspect_bound (tags : Tags Q Γ) (w : List Bool) {t : Term} {y : Tape Q Γ}
    (hit : inspect tags w t = some y) : w.length < size t := by
  obtain ⟨u,i,_⟩ := Option.bind_eq_some_iff.mp hit
  have := walk_size _ _ w i
  have := sizePos u
  omega

variable (tags : Tags Q Γ) (δ : Rules Q Γ) (blank : Γ)
variable {h : Heap Q Γ} {z : Tape Q Γ}

omit [DecidableEq Q] [DecidableEq Γ] in
theorem advance (a : Bool) (rep : h.Represents z) :
    ∃ k, Heap.machineStep (delta (δ a)) blank h = some k ∧ k.Represents (tick (δ a) blank z) := by
  have p := Heap.machine_step_correct (delta (δ a)) blank rep
  change Heap.Related Heap.Represents (Heap.machineStep (delta (δ a)) blank h)
    (some (tick (δ a) blank z)) at p
  cases e : Heap.machineStep (delta (δ a)) blank h with
  | none => rw [e] at p; contradiction
  | some k => rw [e] at p; exact ⟨k,rfl,p⟩

theorem chain (rep : h.Represents z) (w : List Bool) :
    ∃ k, k.Represents (follow δ blank z w) ∧
      LateLink (call tags δ blank h) (walk tags.items.length (width tags) w)
        (call tags δ blank k) := by
  induction w generalizing h z with
  | nil => exact ⟨h,rep,(Link.id _).late⟩
  | cons a w ih =>
    obtain ⟨k,mv,rep'⟩ := advance δ blank a rep
    obtain ⟨j,rj,l⟩ := ih rep'
    exact ⟨j,rj,(one_step tags δ blank a rep.2.1 mv).comp l⟩

variable (x : Tape Q Γ)
def seed := call tags δ blank (Heap.initial x)

variable {t u : Term} {y : Tape Q Γ} {w : List Bool}

theorem physical (rt : Reach (seed tags δ blank x) t) (hit : inspect tags w t = some y) :
    ∃ k v, k.Represents y ∧ Occ v t ∧ Reach (call tags δ blank k) v ∧ readCall tags v = some y ∧
      y = follow δ blank x w := by
  obtain ⟨k,rk,l⟩ := chain tags δ blank (Heap.represents_initial x) w
  obtain ⟨v,hv,ans⟩ := Option.bind_eq_some_iff.mp hit
  have r := l.sound rt hv
  have e : y = follow δ blank x w :=
    Option.some.inj (ans.symm.trans (readCall_reach (memory tags δ blank) rk r))
  exact ⟨k,v,e.symm ▸ rk,Flow.Tracks.occ (walk_tracks _ _ w) hv,r,ans,e⟩

theorem sound (rt : Reach (seed tags δ blank x) t)
    (hit : inspect tags w t = some y) : y = follow δ blank x w := by
  obtain ⟨_,_,_,_,_,_,s⟩ := physical tags δ blank x rt hit
  exact s

theorem persist (rt : Reach (seed tags δ blank x) t) (r : Reach t u)
    (hit : inspect tags w t = some y) : inspect tags w u = some y := by
  obtain ⟨k,rk,l⟩ := chain tags δ blank (Heap.represents_initial x) w
  obtain ⟨v,hv,_⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨j,hj,_⟩ := l.stable rt r hv
  rw [sound tags δ blank x rt hit]
  exact Option.bind_eq_some_iff.mpr ⟨j,hj,readCall_reach (memory tags δ blank) rk
      (l.sound (rt.trans r) hj)⟩

theorem sweep (f : Sweep) (w : List Bool) :
    ∃ start, ∀ j ≥ start, inspect tags w (f.atTime j (seed tags δ blank x)) =
      some (follow δ blank x w) := by
  obtain ⟨k,rk,l⟩ := chain tags δ blank (Heap.represents_initial x) w
  obtain ⟨n,d,read⟩ := l.transfer f
  refine ⟨n,fun j le => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le le
  exact Option.bind_eq_some_iff.mpr ⟨_,read i,readCall_reach (memory tags δ blank) rk
    (f.later (d+i) (call tags δ blank k))⟩

theorem fair (g : Nat → Term) (start : g 0 = seed tags δ blank x)
    (step : ∀ i, Reach (g i) (g (i+1))) (fair : DevelopmentFair g) (w : List Bool) :
    ∃ n, ∀ j ≥ n, inspect tags w (g j) = some (follow δ blank x w) := by
  obtain ⟨d,k⟩ := sweep tags δ blank x inner w
  have r := inner.later d (seed tags δ blank x)
  obtain ⟨m,reach⟩ := full_cofinal (start.symm ▸ r : Reach (g 0)
     (inner.atTime d (seed tags δ blank x)))
  obtain ⟨n,catchup⟩ := catch_up fair m
  refine ⟨n,?_⟩
  intro j nj
  have rj : Reach (g n) (g j) := by
    induction nj with
    | refl => exact .refl
    | step _ ih => exact ih.trans (step _)
  exact persist tags δ blank x r ((reach.trans catchup).trans rj) (k d le_rfl)

theorem together (g : Nat → Term)
    (every : ∀ w, ∃ n, ∀ j ≥ n, inspect tags w (g j) = some (follow δ blank x w))
    (W : List (List Bool)) :
    ∃ n, ∀ j ≥ n, ∀ w ∈ W, inspect tags w (g j) = some (follow δ blank x w) := by
  induction W with
  | nil => exact ⟨0,fun _ _ _ a => by contradiction⟩
  | cons v W ih =>
    obtain ⟨n,j⟩ := every v
    obtain ⟨m,k⟩ := ih
    refine ⟨n+m,?_⟩
    intro l hl w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact j l (by omega)
    · exact k l (by omega) w hw

theorem fair_family (g : Nat → Term) (start : g 0 = seed tags δ blank x)
    (step : ∀ i, Reach (g i) (g (i+1))) (ok : DevelopmentFair g) (W : List (List Bool)) :
    ∃ n, ∀ j ≥ n, ∀ w ∈ W, inspect tags w (g j) = some (follow δ blank x w) :=
  together tags δ blank x g (fair tags δ blank x g start step ok) W

theorem sweep_family (f : Sweep) (W : List (List Bool)) :
    ∃ n, ∀ j ≥ n, ∀ w ∈ W, inspect tags w (f.atTime j (seed tags δ blank x)) =
      some (follow δ blank x w) :=
  together tags δ blank x _ (sweep tags δ blank x f) W

/-- After arbitrary reductions, including partially executed commands, every
finite collection of requested histories can still be read together. -/
theorem cofinal (rt : Reach (seed tags δ blank x) t) (W : List (List Bool)) :
    ∃ u, Reach t u ∧ ∀ w ∈ W, inspect tags w u = some (follow δ blank x w) := by
  obtain ⟨n,read⟩ := sweep_family tags δ blank x inner W
  have r := inner.later n (seed tags δ blank x)
  obtain ⟨u,tu,ru⟩ := MultiwayObstruction.confluent rt r
  exact ⟨u,tu,fun w m => persist tags δ blank x r ru (read n le_rfl w m)⟩

/-- Exact labelled continuation, also when the same tape has several histories.
There is no claim of exclusive exposure from an arbitrary reduct. -/
theorem edge (rt : Reach (seed tags δ blank x) t) (hit : inspect tags w t = some y)
    (a : Bool) (v : Tape Q Γ) :
    tick (δ a) blank y = v ↔
      ∃ u, Reach t u ∧ inspect tags w u = some y ∧ inspect tags (w ++ [a]) u = some v := by
  have eq := sound tags δ blank x rt hit
  constructor
  · rintro rfl
    obtain ⟨u,ru,read⟩ := cofinal tags δ blank x rt [w ++ [a]]
    exact ⟨u,ru,persist tags δ blank x rt ru hit,by rw [eq,← follow_snoc]; exact read _ (by simp)⟩
  · rintro ⟨u,ru,_,hv⟩
    rw [eq,← follow_snoc,← sound tags δ blank x (rt.trans ru) hv]

end Live.Branch
