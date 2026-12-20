import DepthRawDelay
import DepthRawGlue
import DepthRealize

/-! Any history of observations on the unrestricted graph
admits a refinement on one ordinary infinite S path. All its original
views are reproduced, in order, and each step adds at most one word. -/
namespace Live.Branch.Raw
open TwoScans TwoScans.Term
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
open DepthS.Branch (Machine₂)
open DepthS.Branch.Machine₂ (point)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable {s₀ t u v : Term} {w : History} {d : Bool}

variable {g : Nat → Term}

def union (a : Tags Q Γ) (g : Nat → Term) (w : History) := ∃ i, view a (g i) w
def Productive (a : Tags Q Γ) (g : Nat → Term) :=
  ∀ n, ∃ w : History, n≤w.length ∧ union a g w

def Covers (c : Nat → Front) (P : History → Prop) :=
  ∀ w, (∃ i, (c i).contains w=true) ↔ P w

structure Schedule (c : Nat → Front) : Prop where
  root : ∀ i, (c i).contains []=true
  inc : ∀ i, DepthS.Branch.Cut.Includes (c i) (c (i+1))

structure Replay (a : Tags Q Γ) (s₀ : Term) (g : Nat → Term) (times : Nat → Nat)
    (c : Nat → Front) : Prop where
  path : Path s₀ g
  one : ∀ i, atomic a (g i) (g (i+1))
  inc : StrictMono times
  cofinal : ∀ n, ∃ i, n≤times i
  shows : ∀ i w, view a (g (times i)) w ↔ (c i).contains w=true

variable (a : Tags Q Γ) (δ : Rules Q Γ) (blank : Γ) (x : Tape Q Γ)
variable {c : Nat → Front} {times : Nat → Nat}

theorem schedule (k : Schedule c) :
    ∃ g times, Replay a (seed a δ blank x) g times c := by
  let F (i : Nat) := target a δ blank x (c i)
  have init : Many a (seed a δ blank x) (F 0) := start a δ blank x (k.root 0)
  have link (i : Nat) : Many a (F i) (F (i+1)) :=
    interpolate a δ blank x (k.root i) (k.inc i)
  let e := memory a δ blank
  let h := Heap.initial x
  have dk : Dark (Delay.clock e h) := hot_cap _
  obtain ⟨d,startD,moves⟩ := infinite_left dk
  have dark (i) : Dark (d i) := dk.future (startD ▸ Shield.along moves i)
  let G (i : Nat) := app (d i) (Delay.rest e h (F i))
  have first : Many a (seed a δ blank x) (G 0) := by
    unfold G
    rw [startD]
    exact (Delay.initial e h a).trans ((Delay.transfer e h a dk .refl init).1)
  have next (i) : Many a (G i) (G (i+1)) :=
    (Delay.transfer e h a (dark i) (at_target a δ blank x (c i)) (link i)).1.tail
      (Delay.idle a (dark i) (moves i) _)
  have ne (i) : G (i+1)≠G i :=
    fun z => changed (moves i) (Term.app.inj z.symm).1
  obtain ⟨g,f,z,st,inc,unb,hits⟩ := concatenate (R:=atomic a) G first next
    (fun i => ⟨i+1,Nat.le_succ _,ne i⟩)
  have strict : StrictMono f := strictMono_nat_of_lt_succ (by
    intro i
    apply lt_of_le_of_ne (inc (Nat.le_succ i))
    intro eq
    exact ne i (by rw [← hits,← hits,eq]))
  refine ⟨g,f,⟨z,fun i => (st i).1⟩,st,strict,unb,fun i w => ?_⟩
  rw [hits]
  have see : view a (G i)=view a (F i) :=
    Delay.sees e h a (dark i) (at_target a δ blank x (c i))
  rw [see]
  exact observes a δ blank x (k.root i) w

theorem limit (r : Replay a (seed a δ blank x) g times c) :
    Covers c (union a g) := by
  intro w
  constructor
  · rintro ⟨i,h⟩
    exact ⟨_,(r.shows i w).mpr h⟩
  · rintro ⟨j,h⟩
    obtain ⟨i,le⟩ := r.cofinal j
    exact ⟨i,(r.shows i w).mp (visible_mono a δ blank x
      (r.path.reached j) (r.path.segment le) w h)⟩

theorem labels {i j : Term} (r : Reach (seed a δ blank x) i) (q : Reach (seed a δ blank x) j)
    (e : ∀ w, view a i w ↔ view a j w) (w : History) : inspect a w i=inspect a w j := by
  have some_ {t} (p : Reach (seed a δ blank x) t) {y} (h : inspect a w t=some y) :
      view a t w ∧ y=follow δ blank x w := by
    have l := sound a δ blank x p h
    exact ⟨(read_visible _ _ _ _ p _).mpr (h.trans (congrArg some l)),l⟩
  cases h : inspect a w i with
  | some y =>
    obtain ⟨k,rfl⟩ := some_ r h
    exact ((read_visible _ _ _ _ q _).mp ((e w).mp k)).symm
  | none =>
    cases f : inspect a w j with
    | none => rfl
    | some y =>
      have hit := (read_visible _ _ _ _ r w).mp ((e w).mpr (some_ q f).1)
      rw [h] at hit
      contradiction

theorem serialize (r : Path (seed a δ blank x) g) :
    ∃ h times, Path (seed a δ blank x) h ∧ (∀ i, atomic a (h i) (h (i+1))) ∧
      StrictMono times ∧ (∀ n, ∃ i, n≤times i) ∧
      (∀ i, view a (h (times i))=view a (g i)) ∧
      ∀ i w, inspect a w (h (times i))=inspect a w (g i) := by
  choose c root eq using (fun i => represent a (g i))
  have sch : Schedule c := by
    refine ⟨root,fun i w k => (eq _ _).mp ?_⟩
    exact visible_mono a δ blank x (r.reached i) (.single (r.2 i)) w ((eq i w).mpr k)
  obtain ⟨h,f,s⟩ := schedule a δ blank x sch
  have e (i w) := (s.shows i w).trans (eq i w).symm
  exact ⟨h,f,s.path,s.one,s.inc,s.cofinal,fun i => funext (fun w => propext (e i w)),
    fun i => labels a δ blank x (s.path.reached _) (r.reached _) (e i)⟩

end Live.Branch.Raw
