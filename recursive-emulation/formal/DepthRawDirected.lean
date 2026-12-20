import DepthRawBoundary

/-!
Sharp criterion for a semantic, machine-dependent observation of current
configurations on the unrestricted S graph. Reachable configurations must
have pairwise common futures. Under this condition a *total* observation
exists and agrees with the exact path reader on every chain.

The sufficiency proof uses a selector for common source futures. This
criterion concerns existence of an observation function, without a
table-free or effectiveness requirement. The selector may report a
configuration outside the currently visible image on forked terms.
-/
namespace Live.Branch.Raw.Uniform.Directed
open TwoScans TwoScans.Term DirectMemory Shield Boundary
open MultiwayObstruction (Reach)
open DepthS.Branch (Machine₂ stem)
open DepthS.Branch.Machine₂ (point walk)
open DepthS.Branch.Cut (Includes contains)
variable {q k : Nat} {s₀ t u v : Term} {w z : History} {c d : Front}
variable (m : Machine₂ (Letters q) (Letters k)) (x : Tape (Letters q) (Letters k))

def source (w : History) := m.walk (point x) w
def Future (a b : Cfg q k) := ∃ l, m.walk a l=b

theorem self (a : Cfg q k) : Future m a a := ⟨[],rfl⟩

theorem trans {a b d : Cfg q k} (h : Future m a b) (l : Future m b d) : Future m a d := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := l
  exact ⟨i++j,concatenate_walk ..⟩

theorem append (h : w <+: z) : Future m (source m x w) (source m x z) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i,(concatenate_walk ..).symm⟩

def Joinable := ∀ w z, ∃ y, Future m (source m x w) y ∧ Future m (source m x z) y

def Admissible (s₀ : Term) (R : Term → Option (Cfg q k)) :=
  (∀ w, ∃ t, Reach s₀ t ∧ R t=some (source m x w)) ∧
  (∀ t, Reach s₀ t → ∃ u y, Reach t u ∧ R u=some y) ∧
  (∀ t u a b, Reach s₀ t → Reach t u → R t=some a → R u=some b → Future m a b)

theorem necessary {R : Term → Option (Cfg q k)}
    (h : Admissible m x s₀ R) : Joinable m x := by
  intro w z
  obtain ⟨l,a,f⟩ := h.1 w
  obtain ⟨r,b,g⟩ := h.1 z
  obtain ⟨i,j,k⟩ := MultiwayObstruction.confluent a b
  obtain ⟨u,y,p,e⟩ := h.2.1 i (a.trans j)
  exact ⟨y,h.2.2 _ _ _ _ a (j.trans p) f e,h.2.2 _ _ _ _ b (k.trans p) g e⟩

/-- At each finite depth the construction only requires a single common
upper bound of a finite family of source histories. -/
theorem finite_upper (h : Joinable m x) (l : List History) :
    ∃ z, ∀ w ∈ l, Future m (source m x w) (source m x z) := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons a l ih =>
    obtain ⟨b,e⟩ := ih
    obtain ⟨y,⟨u,rfl⟩,f⟩ := h a b
    refine ⟨a++u,fun w p => ?_⟩
    rw [source,source,concatenate_walk]
    rcases List.mem_cons.mp p with rfl|g
    · exact ⟨u,rfl⟩
    · exact trans m (e w g) f

def words : Nat → List History
  | 0 => [[]]
  | n+1 => [] :: ((words n).map (false :: ·) ++ (words n).map (true :: ·))

theorem words_cover {n : Nat} (a : w.length≤n) : w ∈ words n := by
  induction n generalizing w with
  | zero => have := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero a); simp [this,words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w =>
      have h := ih (w:=w) (Nat.le_of_succ_le_succ a)
      cases b <;> simp [words,h]

/-- The nth bound dominates all source histories through depth n, and
also the preceding bound. -/
noncomputable def bound (h : Joinable m x) : Nat → History
  | 0 => []
  | n+1 => Classical.choose (finite_upper m x h (bound h n :: words (n+1)))

theorem dominates (h : Joinable m x) {n : Nat} (e : w.length≤n) :
    Future m (source m x w) (source m x (bound m x h n)) := by
  cases n with
  | zero =>
    have eq := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero e)
    rw [eq,bound]
    exact self m _
  | succ n =>
    rw [bound]
    exact Classical.choose_spec (finite_upper m x h _) w (List.mem_cons_of_mem _ (words_cover e))

theorem bounds_mono (h : Joinable m x) {i j : Nat} (le : i≤j) :
    Future m (source m x (bound m x h i)) (source m x (bound m x h j)) := by
  induction le with
  | refl => exact self m _
  | @step n _ ih =>
    apply trans m ih
    conv_rhs => rw [bound]
    exact Classical.choose_spec (finite_upper m x h _) _ List.mem_cons_self

def radius : Front → Nat
  | .empty => 0
  | .node l r => max (radius l) (radius r) + 1

theorem length_le (e : c.contains w=true) : w.length≤radius c := by
  induction c generalizing w with
  | empty => simp [contains] at e
  | node l r il ir =>
    cases w with
    | nil => exact Nat.zero_le _
    | cons b w =>
      rw [List.length_cons,radius]
      cases b
      · exact Nat.succ_le_succ ((il (w:=w) e).trans (le_max_left ..))
      · exact Nat.succ_le_succ ((ir (w:=w) e).trans (le_max_right ..))

theorem radius_mono (h : Includes c d) : radius c ≤ radius d := by
  induction c generalizing d with
  | empty => exact Nat.zero_le _
  | node l r il ir =>
    cases d with
    | empty => have := h [] rfl; contradiction
    | node a b =>
      rw [radius,radius]
      exact Nat.succ_le_succ (max_le_max
        (il (d:=a) (fun w e => h (false::w) e)) (ir (d:=b) (fun w e => h (true::w) e)))

noncomputable def answer (h : Joinable m x) (I : Image (Option Label)) :=
  source m x ((longest (shape I)).getD (bound m x h (radius (shape I))))

theorem agrees (h : Joinable m x) (a : word t=some w) :
    answer m x h (decode t)=source m x w := by
  unfold word at a
  rw [answer,a]; rfl

theorem total_sound (h : Joinable m x) (r : Reach (input m x) t) (p : Reach t u) :
    Future m (answer m x h (decode t)) (answer m x h (decode u)) := by
  have le : radius (shape (decode t)) ≤ radius (shape (decode u)) :=
    radius_mono (fun w e => (shape_present ..).mpr
      (persistent m x r p _ ((shape_present ..).mp e)))
  cases a : word t with
  | none =>
    have b := absorbing m x r a _ p
    unfold word at a b
    rw [answer,answer,a,b]
    exact bounds_mono m x h le
  | some w =>
    rw [agrees m x h a]
    cases b : word u with
    | none =>
      unfold word at b
      rw [answer,b]
      exact dominates m x h ((length_le ((shape_present ..).mpr (seen a))).trans le)
    | some z =>
      rw [agrees m x h b]
      exact append m x (Boundary.sound m x r p a b)

theorem sufficient (h : Joinable m x) :
    Admissible m x (input m x) (fun t => some (answer m x h (decode t))) := by
  refine ⟨fun w => ?_,fun t _ => ⟨t,_,.refl,rfl⟩,?_⟩
  · exact ⟨_,rep_reach m x _,congrArg some (agrees m x h (rep_chain m x w))⟩
  · intro t u a b r p f g
    rw [← Option.some.inj f,← Option.some.inj g]
    exact total_sound m x h r p

/-- Necessity allows arbitrary seeds and partial readers. Sufficiency
already holds on the fixed compiled input with a total image reader. -/
theorem criterion :
    (∃ s₀ R, Admissible m x s₀ R) ↔ Joinable m x := by
  constructor
  · rintro ⟨_,_,a⟩; exact necessary m x a
  · intro h; exact ⟨_,_,sufficient m x h⟩

theorem exact_chains :
    (∃ R : Image (Option Label) → Cfg q k,
      Admissible m x (input m x) (fun t => some (R (decode t))) ∧
      ∀ t w, word t=some w → R (decode t)=source m x w) ↔ Joinable m x := by
  constructor
  · rintro ⟨_,a,_⟩; exact necessary m x a
  · intro h; exact ⟨_,sufficient m x h,fun _ _ => agrees m x h⟩

end Live.Branch.Raw.Uniform.Directed
