import ShieldProgress
namespace Shield
open TwoScans TwoScans.Term TwoScans.Frames DirectS
open MultiwayObstruction (Reach)
open DirectMemory MultiwayFork
local infixl:70 " ⋄ " => Term.app
open MultiwayProduct (SetOfWords History)
open DirectMemory.Compiled (Key marker resultTag directory address)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
open MultiwayPermissions (rootAnd empty_node left_node right_node)
variable {tags : Tags Q Γ} {δ : Choices Q Γ} {blank : Γ} {x y : Tape Q Γ} {t u : Term}
open MultiwayProduct (PrefixClosed)


/-- With arbitrarily long legal histories omitting z, a finite report
always admits a missing legal prefix other than z. -/
theorem avoiding_word {z : History} (I : SetOfWords)
    (many : ∀ n : Nat, ∃ w, n ≤ List.length w ∧ Legal δ blank x w ∧ ¬ z <+: w) :
    ∃ a, Legal δ blank x a ∧ Ready I a ∧ a ∉ I ∧ a ≠ z := by
  obtain ⟨v,_,hm⟩ := Finset.exists_max_image (insert [] I) List.length
    ⟨[],Finset.mem_insert_self _ _⟩
  obtain ⟨w,hw,⟨y,run⟩,avoid⟩ := many (v.length+1)
  have miss : w ∉ I := by
    intro h
    have := hm w (Finset.mem_insert_of_mem h)
    omega
  let J := w.inits.toFinset
  have spec (a) : a ∈ J ↔ a <+: w := by simp [J]
  have someW : (J \ I).Nonempty :=
    ⟨w,Finset.mem_sdiff.mpr ⟨(spec w).mpr ⟨[],by simp⟩,miss⟩⟩
  obtain ⟨a,ma,lo⟩ := Finset.exists_min_image (J \ I) List.length someW
  obtain ⟨mem,absent⟩ := Finset.mem_sdiff.mp ma
  have pre := (spec a).mp mem
  have other : a ≠ z := by rintro rfl; exact avoid pre
  obtain ⟨c,eq⟩ := pre
  rw [←eq] at run
  refine ⟨a,MultiwayReport.prefix_run δ blank a c run,?_,absent,other⟩
  rintro d b rfl nz
  by_contra h
  have hit := (spec d).mpr ⟨b++c, by rw [←eq,List.append_assoc]⟩
  have k := lo d (Finset.mem_sdiff.mpr ⟨hit,h⟩)
  have := List.length_pos_iff.mpr nz
  rw [List.length_append] at k
  omega

private theorem first_move (r : Reach t u) : t = u ∨ ∃ a, Step t a ∧ Reach a u := by
  induction r with
  | refl => exact .inl rfl
  | tail h s ih =>
    rcases ih with rfl | ⟨a,sa,ra⟩
    · exact .inr ⟨_,s,.refl⟩
    · exact .inr ⟨_,sa,ra.tail s⟩

/-- This obstruction applies to any persistent finite report admitting
exact individual extensions at all reachable terms. -/
theorem avoidance (origin : Term) (out : Term → SetOfWords) (z : History)
    (start : z ∉ out origin)
    (mono : ∀ {a b}, Reach origin a → Reach a b → out a ⊆ out b)
    (add : ∀ {a w}, Reach origin a → Legal δ blank x w → Ready (out a) w →
      ∃ b, Reach a b ∧ out b = insert w (out a))
    (many : ∀ n : Nat, ∃ w, n ≤ List.length w ∧ Legal δ blank x w ∧ ¬ z <+: w) :
    ∃ p : Nat → Term, p 0 = origin ∧ (∀ i, Step (p i) (p (i+1))) ∧ (∀ i, z ∉ out (p i)) := by
  let State := {a : Term // Reach origin a ∧ z ∉ out a}
  have next (a : State) : ∃ b : State, Step a.val b.val := by
    obtain ⟨w,leg,ready,miss,ne⟩ := avoiding_word (out a.val) many
    obtain ⟨u,au,eq⟩ := add a.property.1 leg ready
    rcases first_move au with e | ⟨v,sv,vu⟩
    · rw [←e] at eq
      exact (miss (eq.symm ▸ Finset.mem_insert_self w (out a.val))).elim
    · have h := a.property.1.tail sv
      refine ⟨⟨v,h,?_⟩,sv⟩
      intro bad
      have inside := mono h vu bad
      rw [eq] at inside
      exact (Finset.mem_insert.mp inside).elim (Ne.symm ne) a.property.2
  let path : Nat → State := Nat.rec ⟨origin,.refl,start⟩ (fun _ a => (next a).choose)
  exact ⟨fun i => (path i).val,rfl,fun i => (next (path i)).choose_spec,fun i => (path i).property.2⟩

/-- An unbounded left branch can starve the right child in any such emulation. -/
theorem avoid_right (origin : Term) (out : Term → SetOfWords)
    (start : [true] ∉ out origin)
    (mono : ∀ {a b}, Reach origin a → Reach a b → out a ⊆ out b)
    (add : ∀ {a w}, Reach origin a → Legal δ blank x w → Ready (out a) w →
      ∃ b, Reach a b ∧ out b = insert w (out a))
    (leftward : ∀ n : Nat, Legal δ blank x (List.replicate n false)) :
    ∃ p : Nat → Term, p 0 = origin ∧ (∀ i, Step (p i) (p (i+1))) ∧ (∀ i, [true] ∉ out (p i)) := by
  apply avoidance origin out [true] start mono add
  intro n
  refine ⟨_,by simp, leftward n, ?_⟩
  rintro ⟨b,eq⟩
  have hit : true ∈ List.replicate n false := by rw [←eq]; simp
  simp at hit

end Shield
