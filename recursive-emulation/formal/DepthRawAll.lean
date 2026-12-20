import DepthRawUniform

/-! No scheduler, productivity assumption, or extra branch input.
One reader classifies the limits of all infinite paths. It reproduces
each complete finite labelled observation on an interleaved path. -/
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

theorem image_ext {Y : Type} {I J : Image Y} (h : ∀ w, I.lookup w=J.lookup w) : I=J := by
  induction I generalizing J with
  | empty => cases J with
    | empty => rfl
    | node => exact (by have a := h []; contradiction)
  | node y l r ih jh =>
    cases J with
    | empty => exact (by have a := h []; contradiction)
    | node z u v =>
      have e : y=z := Option.some.inj (h [])
      have a : l=u := ih (fun w => h (false::w))
      have b : r=v := jh (fun w => h (true::w))
      rw [a,b,e]

theorem same {i j : Term} (v : ∀ w, present i w ↔ present j w)
    (e : ∀ w, readAt i w=readAt j w) : decode i=decode j := by
  apply image_ext
  intro w
  have a := v w
  have b := e w
  unfold present at a
  unfold readAt at b
  cases h : (decode i).lookup w <;> cases f : (decode j).lookup w <;> simp_all

theorem present_regular (q k : Nat) (w : History) :
    TwoScans.Automata.Regular (fun t => present (wrap q k t) w) := by
  simp only [location]
  exact Live.Branch.regular _ _ _

theorem pruned (q k : Nat) (e : prune t=prune u) (w : History) :
    present (wrap q k t) w ↔ present (wrap q k u) w := by
  rw [location,location]
  exact visibility_prune _ _ e w

def ever (g : Nat → Term) (w : History) := ∃ i, present (g i) w

variable (m : Machine₂ (Letters q) (Letters k)) (x : Tape (Letters q) (Letters k))
variable {g : Nat → Term} {c : Nat → Front}

theorem persistent (r : Reach (input m x) t) (l : Reach t u) (w : History) :
    present t w → present u w := by
  obtain ⟨i,rfl,h⟩ := unwrap_reach r
  obtain ⟨j,rfl,kz⟩ := unwrap_reach l
  rw [location,location]
  exact visible_mono _ _ _ _ h kz w

theorem all_trees (P : History → Prop) :
    (∃ g, Path (input m x) g ∧ (∀ w, ever g w ↔ P w)) ↔ P [] ∧ Closed P := by
  rw [← Raw.all_trees (keys q k) m.delta m.blank x P]
  constructor
  · rintro ⟨g,p,e⟩
    obtain ⟨r,_⟩ := unwrapped_path p
    refine ⟨_,r,fun w => Iff.trans ?_ (e w)⟩
    exact exists_congr (fun i => (at_initial m x _ (p.reached i) w).symm)
  · rintro ⟨g,p,e⟩
    refine ⟨_,wrapped_path p,fun w => Iff.trans ?_ (e w)⟩
    exact exists_congr (fun i => location q k (g i) w)

def single (g : Nat → Term) :=
  ∀ i w v, event (g i) (g (i+1)) w → event (g i) (g (i+1)) v → w=v

theorem schedule (s : Schedule c) :
    ∃ g f, Path (input m x) g ∧ single g ∧ StrictMono f ∧ (∀ n : Nat, ∃ i, n≤f i) ∧
      ∀ i w, present (g (f i)) w ↔ (c i).contains w=true := by
  obtain ⟨g,f,p⟩ := Raw.schedule (keys q k) m.delta m.blank x s
  exact ⟨_,f,wrapped_path p.path,fun i w v a b =>
    (p.one i).2 w v ((event_iff ..).mp a) ((event_iff ..).mp b),p.inc,p.cofinal,
    fun i w => (location ..).trans (p.shows i w)⟩

theorem serialize (r : Path (input m x) g) :
    ∃ h f, Path (input m x) h ∧ single h ∧ StrictMono f ∧
      (∀ n : Nat, ∃ i, n≤f i) ∧ ∀ i, decode (h (f i))=decode (g i) := by
  obtain ⟨p,eq⟩ := unwrapped_path r
  obtain ⟨h,f,l,one,inc,cov,shows,labels⟩ := Raw.serialize (keys q k) m.delta m.blank x p
  refine ⟨_,f,wrapped_path l,fun i w v a b =>
    (one i).2 w v ((event_iff ..).mp a) ((event_iff ..).mp b),inc,cov,fun i => ?_⟩
  rw [eq i]
  apply same
  · intro w
    rw [location,location,shows]
    rfl
  · intro w
    rw [reads,reads,vertex,vertex,labels]
    rfl

end Live.Branch.Raw.Uniform
