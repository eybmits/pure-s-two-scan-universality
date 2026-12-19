import ShieldCone
namespace Shield
open TwoScans TwoScans.Term TwoScans.Frames DirectS
open MultiwayObstruction (Reach)
open DirectMemory MultiwayFork
local infixl:70 " ⋄ " => Term.app
open MultiwayProduct (SetOfWords History)
open DirectMemory.Compiled (Key marker resultTag directory address)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
open MultiwayPermissions (rootAnd empty_node left_node right_node)

def Ready (I : SetOfWords) (w : History) : Prop :=
  ∀ a b : History, a ++ b = w → b ≠ [] → a ∈ I
def Legal (δ : Choices Q Γ) (blank : Γ) (x : Tape Q Γ) (w : History) :=
  ∃ y, Run δ blank x w y

theorem chosenLeft {w : History} {L R} (p : Ready (rootAnd L R) (false::w)) :
    Ready L w := fun a b eq ne => left_node.mp (p (false::a) b (by simp [eq]) ne)
theorem chosenRight {w : History} {L R} (p : Ready (rootAnd L R) (true::w)) :
    Ready R w := fun a b eq ne => right_node.mp (p (true::a) b (by simp [eq]) ne)

theorem putLeft (L R : SetOfWords) (w : History) :
    rootAnd (insert w L) R = insert (false::w) (rootAnd L R) := by
  ext a
  cases a with
  | nil => simp
  | cons b a => cases b <;> simp
theorem putRight (L R : SetOfWords) (w : History) :
    rootAnd L (insert w R) = insert (true::w) (rootAnd L R) := by
  ext a
  cases a with
  | nil => simp
  | cons b a => cases b <;> simp

variable {tags : Tags Q Γ} {δ : Choices Q Γ} {blank : Γ} {x y : Tape Q Γ} {o : Obs}

theorem Seen.same {v} (h : Seen tags δ blank v o) : o.now ∈ o.later := by
  cases h with
  | dead => rfl
  | alive => exact ⟨_,.refl,rfl⟩

theorem Seen.sound (v : Seen tags δ blank (some x) o) (w : History) (seen : w ∈ o.now) :
    Legal δ blank x w := by
  induction w generalizing x o with
  | nil => exact ⟨x,.nil x⟩
  | cons b w ih =>
    rcases decompose _ _ _ v with ⟨zero,_⟩ | ⟨l,r,_,_,hl,hr,rfl⟩
    · simp [zero] at seen
    change b::w ∈ rootAnd l.now r.now at seen
    cases b with
    | false =>
      have hit := left_node.mp seen
      cases h : Heap.tapeStep (δ false) blank x with
      | none => rw [h] at hl; cases hl; contradiction
      | some z =>
        rw [h] at hl
        obtain ⟨_,run⟩ := ih hl hit
        exact ⟨_,.cons false h run⟩
    | true =>
      have hit := right_node.mp seen
      cases h : Heap.tapeStep (δ true) blank x with
      | none => rw [h] at hr; cases hr; contradiction
      | some z =>
        rw [h] at hr
        obtain ⟨_,run⟩ := ih hr hit
        exact ⟨_,.cons true h run⟩

theorem Seen.keeps {v} (a : Seen tags δ blank v o) (w : History) (seen : w ∈ o.now) :
    (∀ I ∈ o.later, w ∈ I) ∧ (∀ i j : History, i ++ j = w → i ∈ o.now) := by
  induction w generalizing v o with
  | nil =>
    cases v with
    | none => cases a; contradiction
    | some x =>
      rcases decompose _ _ _ a with ⟨zero,_⟩ | ⟨l,r,_,_,hl,hr,rfl⟩
      · simp [zero] at seen
      constructor
      · rintro _ ⟨_,_,rfl⟩; exact Finset.mem_insert_self _ _
      · intro i j eq
        have h := (List.append_eq_nil_iff.mp eq).1
        exact h.symm ▸ seen
  | cons b w ih =>
    cases v with
    | none => cases a; contradiction
    | some x =>
      rcases decompose _ _ _ a with ⟨zero,_⟩ | ⟨l,r,_,_,hl,hr,rfl⟩
      · simp [zero] at seen
      change b::w ∈ rootAnd l.now r.now at seen
      constructor
      · rintro _ ⟨_,⟨L,hL,R,hR,rfl⟩,rfl⟩
        change b::w ∈ rootAnd L R
        cases b with
        | false => exact left_node.mpr ((ih hl (left_node.mp seen)).1 _ hL)
        | true => exact right_node.mpr ((ih hr (right_node.mp seen)).1 _ hR)
      · intro i j eq
        change i ∈ rootAnd l.now r.now
        cases i with
        | nil => exact empty_node
        | cons d p =>
          obtain ⟨rfl,e⟩ := List.cons.inj eq
          cases d with
          | false => exact left_node.mpr ((ih hl (left_node.mp seen)).2 p j e)
          | true => exact right_node.mpr ((ih hr (right_node.mp seen)).2 p j e)

theorem Seen.add {w} (run : Run δ blank x w y) (a : Seen tags δ blank (some x) o)
    (ready : Ready o.now w) : insert w o.now ∈ o.later := by
  induction run generalizing o with
  | nil =>
    rcases decompose _ _ _ a with ⟨zero,ok⟩ | ⟨l,r,_,_,hl,hr,h⟩
    · rw [zero]; exact ok
    have mem : [] ∈ o.now := by rw [h]; exact empty_node
    rw [Finset.insert_eq_of_mem mem]; exact a.same
  | @cons b t u z w mv tail ih =>
    rcases decompose _ _ _ a with ⟨zero,_⟩ | ⟨l,r,_,_,hl,hr,rfl⟩
    · have bad := ready [] (b::w) rfl (by simp)
      simp [zero] at bad
    change Ready (rootAnd l.now r.now) (b::w) at ready
    cases b with
    | false =>
      rw [mv] at hl
      have upd := ih hl (chosenLeft ready)
      exact ⟨_,⟨_,upd,_,hr.same,rfl⟩,putLeft _ _ _⟩
    | true =>
      rw [mv] at hr
      have upd := ih hr (chosenRight ready)
      exact ⟨_,⟨_,hl.same,_,upd,rfl⟩,putRight _ _ _⟩

theorem initialSeen {t} (rt : Reach (input tags δ blank x) t) :
    Seen tags δ blank (some x) (obs (read tags cp) t) :=
  .alive (Heap.represents_initial x) rt

theorem sound {t} (rt : Reach (input tags δ blank x) t) {w} (p : w ∈ report tags t) :
    Legal δ blank x w := (initialSeen rt).sound w p

theorem persist {t u} (rt : Reach (input tags δ blank x) t) (tu : Reach t u) :
    report tags t ⊆ report tags u := fun w hw => ((initialSeen rt).keeps w hw).1 _ ⟨_,tu,rfl⟩

theorem closed {t} (rt : Reach (input tags δ blank x) t) :
    MultiwayProduct.PrefixClosed (report tags t) :=
  fun i j h => ((initialSeen rt).keeps _ h).2 i j rfl

theorem one_choice {t} (rt : Reach (input tags δ blank x) t) {w} (leg : Legal δ blank x w)
    (ready : Ready (report tags t) w) :
    ∃ u, Reach t u ∧ report tags u = insert w (report tags t) := by
  obtain ⟨y,run⟩ := leg
  exact Seen.add run (initialSeen rt) ready
end Shield
