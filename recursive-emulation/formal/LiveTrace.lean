import LiveBase

/-! Composition and iteration of selectors. A local search may descend
only through strictly smaller terms. Iteration across configurations is
bounded separately by the requested number of transitions. -/
namespace Live
open TwoScans TwoScans.Term
open MultiwayObstruction (Reach)

variable {a b c t u : Term} {finish more sel : Sel}

/-- Stop at the first successful finish. An absent continuation, or one
that fails the size check, gives no answer. -/
def loop (finish more : Sel) (x : Term) : Option Term :=
  match finish x with
  | some y => some y
  | none =>
    match more x with
    | none => none
    | some y => if _h : size y < size x then loop finish more y else none
termination_by size x

theorem loop_stop (absent : more t = none) : loop finish more t = finish t := by
  rw [loop,absent]
  cases finish t <;> rfl

theorem loop_go (absent : finish t = none) (move : more t = some u) (shr : Shrink more) :
    loop finish more t = loop finish more u := by
  rw [loop,absent,move]
  exact dite_eq_left (shr move)

theorem loop_done (h : Link a finish b) (no : Block a more) : Link a (loop finish more) b := by
  constructor
  · intro t u rt hit
    rw [loop_stop (no rt)] at hit
    exact h.sound rt hit
  · intro f
    obtain ⟨n,k⟩ := h.transfer f
    exact ⟨n,fun i => (loop_stop (no (f.later _ _))).trans (k i)⟩

  · exact Stable.agree h.stable (fun rt => (loop_stop (no rt)).symm)

theorem loop_next (none : Block a finish) (h : Link a more b) (shr : Shrink more)
    (l : Link b (loop finish more) c) : Link a (loop finish more) c := by
  constructor
  · intro t u rt hit
    cases hm : more t with
    | none => rw [loop_stop hm,none rt] at hit; contradiction
    | some y =>
      rw [loop_go (none rt) hm shr] at hit
      exact l.sound (h.sound rt hm) hit
  · intro f
    obtain ⟨n,k⟩ := h.transfer f
    obtain ⟨m,j⟩ := l.transfer f
    refine ⟨n+m,fun i => ?_⟩
    rw [Nat.add_assoc]
    exact (loop_go (none (f.later _ _)) (k _) shr).trans (j i)
  · apply Stable.agree (Stable.seq h.stable l.stable h.sound)
    intro t rt
    cases hm : more t with
    | none => simp [seqS,hm,loop_stop hm,none rt]
    | some y => simp [seqS,hm,loop_go (none rt) hm shr]

/-- Repeating the same selector across a requested number of successive
configurations. No local size decrease is needed here. -/
def iter (sel : Sel) : Nat → Term → Option Term
  | 0, x => some x
  | n+1, x => (iter sel n x).bind sel

theorem iter_sound {configs : Nat → Term}
    (h : ∀ i, Link (configs i) sel (configs (i+1))) (n : Nat)
    (rt : Reach (configs 0) t) (hit : iter sel n t = some u) : Reach (configs n) u := by
  induction n generalizing u with
  | zero =>
    change some t = some u at hit
    cases hit
    exact rt
  | succ n ih =>
    rw [iter] at hit
    cases eq : iter sel n t with
    | none => rw [eq] at hit; contradiction
    | some x =>
      rw [eq] at hit
      exact (h n).sound (ih eq) hit

/-- A common sequence of time offsets for every finite read length. -/
theorem iter_trace {configs : Nat → Term}
    (h : ∀ i, Link (configs i) sel (configs (i+1))) (f : Shield.Sweep) :
    ∃ offset : Nat → Nat, offset 0 = 0 ∧ Monotone offset ∧
      ∀ n k, iter sel n (f.atTime (offset n + k) (configs 0)) =
        some (f.atTime k (configs n)) := by
  choose delay shift using fun i => (h i).transfer f
  let offset (n : Nat) : Nat := Nat.rec 0 (fun i s => s + delay i) n
  have step (i : Nat) : offset (i+1) = offset i + delay i := rfl
  refine ⟨offset,rfl,?_,?_⟩
  · intro i j le
    induction le with
    | refl => exact Nat.le_refl _
    | step _ ih => rw [step]; exact ih.trans (Nat.le_add_right _ _)
  · intro n
    induction n with
    | zero => intro k; simp [iter,offset]
    | succ n ih =>
      intro k
      rw [iter,step,Nat.add_assoc,ih]
      exact shift n k

theorem iter_link {configs : Nat → Term}
    (h : ∀ i, Link (configs i) sel (configs (i+1))) (n : Nat) :
    Link (configs 0) (iter sel n) (configs n) := by
  constructor
  · exact fun rt hit => iter_sound h n rt hit
  · intro f
    obtain ⟨offset,_,_,ok⟩ := iter_trace h f
    exact ⟨_,ok n⟩

  · induction n with
    | zero => exact (Link.id _).stable
    | succ i ih =>
      exact Stable.seq ih (h i).stable (fun r k => iter_sound h i r k)

/-- At every sufficiently late sweep the entire finite prefix can be
read from one tree, with the suffix evolution of each configuration. -/
theorem simultaneous {configs : Nat → Term}
    (h : ∀ i, Link (configs i) sel (configs (i+1))) (f : Shield.Sweep) (depth : Nat) :
    ∃ start, ∀ k n, n ≤ depth → ∃ j ≥ k,
      iter sel n (f.atTime (start + k) (configs 0)) = some (f.atTime j (configs n)) := by
  obtain ⟨offset,_,mono,ok⟩ := iter_trace h f
  refine ⟨offset depth,fun k n le => ?_⟩
  have bound := mono le
  refine ⟨offset depth + k - offset n,by omega,?_⟩
  simpa only [Nat.add_sub_of_le (bound.trans (Nat.le_add_right _ k))] using
    ok n (offset depth + k - offset n)

/-- An accepted local search returns a smaller subtree whenever its
finish operation does. The recursive guard protects even a malformed
continuation. -/
theorem loop_shrink (h : Shrink finish) (more : Sel) : Shrink (loop finish more) := by
  intro t u
  induction t using WellFounded.induction (measure size).wf with
  | h t ih =>
    intro ok
    rw [loop] at ok
    cases e : finish t with
    | some y =>
      rw [e] at ok
      cases ok
      exact h e
    | none =>
      rw [e] at ok
      cases m : more t with
      | none => rw [m] at ok; contradiction
      | some z =>
        rw [m] at ok
        by_cases lt : size z < size t
        · have next : loop finish more z = some u := by simpa only [lt,↓reduceDIte] using ok
          exact Nat.lt_trans (ih z lt next) lt
        · simp only [lt,↓reduceDIte] at ok
          contradiction

/-- A finite form for machines whose transition becomes undefined.
No link beyond the requested prefix is required. -/
theorem iter_prefix {configs : Nat → Term} {n : Nat}
    (h : ∀ i < n, Link (configs i) sel (configs (i+1))) :
    Link (configs 0) (iter sel n) (configs n) := by
  induction n with
  | zero => exact Link.id _
  | succ n ih =>
    exact (ih (fun i lt => h i (by omega))).comp (h n (Nat.lt_succ_self _))

theorem iter_size (shr : Shrink sel) {n : Nat} (ok : iter sel n t = some u) :
    size u + n ≤ size t := by
  induction n generalizing u with
  | zero => cases ok; exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨y,e,j⟩ := Option.bind_eq_some_iff.mp ok
    have := ih e
    have := shr j
    omega

/-- A sibling may need longer to expose its lamp than the payload takes
to open. The payload is then already some number of sweeps old. -/
structure LateLink (a : Term) (pick : Sel) (b : Term) : Prop where
  sound : ∀ {t u}, Reach a t → pick t = some u → Reach b u
  transfer : ∀ f : Shield.Sweep, ∃ n l : Nat, ∀ k,
    pick (f.atTime (n+k) a) = some (f.atTime (l+k) b)

  stable : Stable a pick

variable {p q : Sel}

theorem Link.late (h : Link a p b) : LateLink a p b := by
  refine ⟨h.sound,fun f => ?_,h.stable⟩
  obtain ⟨n,k⟩ := h.transfer f
  exact ⟨n,0,fun j => by simpa using k j⟩

namespace LateLink

theorem comp (h : LateLink a p b) (j : LateLink b q c) : LateLink a (p ⊙ₗ q) c := by
  constructor
  · intro t u rt ok
    obtain ⟨z,hz,k⟩ := Option.bind_eq_some_iff.mp ok
    exact j.sound (h.sound rt hz) k
  · intro f
    obtain ⟨i,s,hi⟩ := h.transfer f
    obtain ⟨n,l,hn⟩ := j.transfer f
    refine ⟨i+n,l+s,fun k => ?_⟩
    rw [Nat.add_assoc,seqS,hi,Option.bind_some,show s+(n+k)=n+(s+k) by omega,hn,Nat.add_assoc]

  · exact Stable.seq h.stable j.stable h.sound

theorem block (h : LateLink a p b) (j : Block b q) : Block a (p ⊙ₗ q) := by
  intro t rt
  unfold seqS
  cases e : p t with
  | none => rfl
  | some z => exact j (h.sound rt e)

theorem agree (h : LateLink a p b) (eq : ∀ {z}, Reach a z → p z = q z) : LateLink a q b := by
  constructor
  · intro t u rt ok
    exact h.sound rt ((eq rt).trans ok)
  · intro f
    obtain ⟨i,s,hi⟩ := h.transfer f
    exact ⟨i,s,fun k => (eq (f.later _ _)).symm.trans (hi k)⟩

  · exact Stable.agree h.stable eq

theorem loop_done (h : LateLink a finish b) (no : Block a more) :
    LateLink a (loop finish more) b :=
  h.agree (fun rt => (loop_stop (no rt)).symm)

theorem loop_next (none : Block a finish) (h : LateLink a more b) (shr : Shrink more)
    (l : LateLink b (loop finish more) c) : LateLink a (loop finish more) c := by
  apply (h.comp l).agree
  intro t rt
  cases hm : more t with
  | none => simp [seqS,hm,loop_stop hm,none rt]
  | some y => simp [seqS,hm,loop_go (none rt) hm shr]

theorem iter_prefix {configs : Nat → Term} {n : Nat}
    (h : ∀ i < n, LateLink (configs i) sel (configs (i+1))) :
    LateLink (configs 0) (iter sel n) (configs n) := by
  induction n with
  | zero => exact (Link.id _).late
  | succ n ih =>
    exact (ih (fun i lt => h i (by omega))).comp (h n (Nat.lt_succ_self _))

theorem iter_link {configs : Nat → Term}
    (h : ∀ i, LateLink (configs i) sel (configs (i+1))) (n : Nat) :
    LateLink (configs 0) (iter sel n) (configs n) :=
  iter_prefix (fun i _ => h i)

/-- The offset of a finite prefix is the sum of its local delays. The
corresponding ages of the returned subterms also add along the path. -/
theorem iter_trace {configs : Nat → Term}
    (h : ∀ i, LateLink (configs i) sel (configs (i+1))) (f : Shield.Sweep) :
    ∃ offset age : Nat → Nat, offset 0 = 0 ∧ age 0 = 0 ∧ Monotone offset ∧
      ∀ n k, iter sel n (f.atTime (offset n + k) (configs 0)) =
        some (f.atTime (age n + k) (configs n)) := by
  choose delay lead shift using fun i => (h i).transfer f
  let offset (n : Nat) : Nat := Nat.rec 0 (fun i s => s + delay i) n
  let age (n : Nat) : Nat := Nat.rec 0 (fun i s => lead i + s) n
  have step (i : Nat) : offset (i+1) = offset i + delay i := rfl
  have aged (i : Nat) : age (i+1) = lead i + age i := rfl
  refine ⟨offset,age,rfl,rfl,?_,?_⟩
  · intro i j le
    induction le with
    | refl => exact Nat.le_refl _
    | step _ ih => rw [step]; exact ih.trans (Nat.le_add_right _ _)
  · intro n
    induction n with
    | zero => intro k; rfl
    | succ n ih =>
      intro k
      rw [iter,step,Nat.add_assoc,ih,Option.bind_some,
        show age n+(delay n+k)=delay n+(age n+k) by omega,shift,aged,Nat.add_assoc]

theorem simultaneous {configs : Nat → Term}
    (h : ∀ i, LateLink (configs i) sel (configs (i+1))) (f : Shield.Sweep) (depth : Nat) :
    ∃ start, ∀ k n, n ≤ depth → ∃ j ≥ k,
      iter sel n (f.atTime (start + k) (configs 0)) = some (f.atTime j (configs n)) := by
  obtain ⟨offset,age,_,_,mono,ok⟩ := iter_trace h f
  refine ⟨offset depth,fun k n le => ?_⟩
  have bound := mono le
  refine ⟨age n + (offset depth + k - offset n),by omega,?_⟩
  simpa only [Nat.add_sub_of_le (bound.trans (Nat.le_add_right _ k))] using
    ok n (offset depth + k - offset n)

end LateLink
end Live

