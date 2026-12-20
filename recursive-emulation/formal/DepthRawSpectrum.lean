import DepthRawFair

/-! Complete characterization of the possible sequences of finite
labelled images sampled at strictly increasing physical times. The
characterization is unchanged if each step may add at most one word. -/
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
variable (m : Machine₂ (Letters q) (Letters k)) (zero : m.blank=default)
variable (x : Tape (Letters q) (Letters k))

def correct (J : Image (Option Label)) :=
  (J.lookup []).isSome=true ∧ ∀ w y, J.lookup w=some y → y=some (state m x w)

def extendsImage (I J : Image (Option Label)) :=
  ∀ w y, I.lookup w=some y → J.lookup w=some y

def grows (I : Nat → Image (Option Label)) :=
  (∀ i, correct m x (I i)) ∧ ∀ i, extendsImage (I i) (I (i+1))

include zero in
theorem well_formed (r : Reach (input m x) t) : correct m x (decode t) := by
  refine ⟨?_,fun w y h => ?_⟩
  · exact (at_initial m x _ r []).mpr rfl
  · have e := sound_all m zero x r (w:=w) (by simp [present,h])
    simpa [readAt,h] using e

include zero in
theorem inclusion (r : Reach (input m x) t) (p : Reach t u) :
    extendsImage (decode t) (decode u) := by
  intro w y h
  have v := persistent m x r p w (by simp [present,h])
  obtain ⟨z,k⟩ := Option.isSome_iff_exists.mp v
  rw [k,(well_formed m zero x r).2 w y h,(well_formed m zero x (r.trans p)).2 w z k]

def shape : Image (Option Label) → Front
  | .empty => .empty
  | .node _ l r => .node (shape l) (shape r)

theorem shape_ok (J : Image (Option Label)) (w : History) :
    (shape J).contains w=(J.lookup w).isSome := by
  induction J generalizing w with
  | empty => cases w <;> rfl
  | node _ l r il ir =>
    cases w with
    | nil => rfl
    | cons b w => cases b; exact il w; exact ir w

theorem determined {I J : Image (Option Label)}
    (i : correct m x I) (j : correct m x J)
    (same : ∀ w, (I.lookup w).isSome=true ↔ (J.lookup w).isSome=true) : I=J := by
  apply image_ext
  intro w
  have S := same w
  cases h : I.lookup w with
  | none =>
    cases k : J.lookup w <;> simp_all
  | some y =>
    obtain ⟨z,k⟩ := Option.isSome_iff_exists.mp (S.mp (by simp [h]))
    rw [k,i.2 w y h,j.2 w z k]

def samples (s₀ : Term) (strict : Bool) (I : Nat → Image (Option Label)) :=
  ∃ (g : Nat → Term) (f : Nat → Nat), Path s₀ g ∧ StrictMono f ∧
    (strict=true → single g) ∧ ∀ i, decode (g (f i))=I i

include zero in
theorem exact_traces (strict : Bool) (I : Nat → Image (Option Label)) :
    samples (input m x) strict I ↔ grows m x I := by
  constructor
  · rintro ⟨g,f,p,i,_,e⟩
    refine ⟨fun n => ?_,fun n => ?_⟩
    · rw [← e]; exact well_formed m zero x (p.reached _)
    · rw [← e,← e]
      exact inclusion m zero x (p.reached _) (p.segment (i.monotone (Nat.le_succ n)))
  · rintro ⟨good,inc⟩
    have s : Schedule (fun i => shape (I i)) := by
      refine ⟨fun i => (shape_ok _ _).trans (good i).1,fun i w => ?_⟩
      rw [shape_ok,shape_ok]
      intro h
      obtain ⟨y,e⟩ := Option.isSome_iff_exists.mp h
      exact Option.isSome_iff_exists.mpr ⟨y,inc i w y e⟩
    obtain ⟨g,f,p,l,k,_,e⟩ := schedule m x s
    refine ⟨g,f,p,k,fun _ => l,fun i => ?_⟩
    exact determined m x (well_formed m zero x (p.reached _)) (good i)
      (fun w => by rw [← shape_ok (I i) w]; exact e i w)

include zero in
theorem exact_images (J : Image (Option Label)) :
    (∃ t, Reach (input m x) t ∧ decode t=J) ↔ correct m x J := by
  constructor
  · rintro ⟨t,r,rfl⟩; exact well_formed m zero x r
  · intro j
    obtain ⟨g,f,p,_,_,e⟩ := (exact_traces m zero x true (fun _ => J)).mpr
      ⟨fun _ => j,fun _ _ _ a => a⟩
    exact ⟨_,p.reached _,e 0⟩

end Live.Branch.Raw.Uniform
