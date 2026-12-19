import DepthGates
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app

inductive Quiet (N d : Nat) : Term → Term → Nat → Prop
  | stop {t : Term} : scan t = [] → Quiet N d t t 0
  | more {t u v : Term} {c : Nat} : Forced N d t u → scan t = [] →
      Quiet N d u v c → Quiet N d t v (c+1)

variable {a b k l r t u x y z g f : Term} {d N n c : Nat}

theorem Quiet.start (h : Quiet N d t u c) : scan t = [] := by cases h <;> assumption
theorem Quiet.via (h : Quiet N d t u c) : Via N d t d u c := by
  induction h with
  | stop => exact .done
  | more c e _ ih => exact .silent c e ih

theorem Quiet.under (h : Quiet N (d+1) t u c) (nl : nf l = true) (sl : raw l = none) :
    Quiet N d (l ⋄ t) (l ⋄ u) c := by
  induction h with
  | stop g => exact .stop (by simp [scan,scan_nf nl,event,eye_raw sl,g])
  | more c g _ ih =>
    exact .more (forceRight nl c) (by simp [scan,scan_nf nl,event,eye_raw sl,g]) ih

theorem prepareFan (N d n : Nat) (hx : nf x=true) :
    Quiet N d (pad n A ⋄ x) (fan n x) n := by
  induction n generalizing d with
  | zero => exact .stop (scan_nf (plain_s.pairing hx).normal)
  | succ n ih =>
    have h := plainWrap nf_A n
    exact .more (forceRoot N d h.normal hx) (h.on hx)
      ((ih (d+1)).under (by simp [hx]) (raw_s1 x))

theorem prepare (left : strictL N d) (ng : nf g=true)
    (pk : Plain k) (px : Plain x) (nz : nf z=true) (q : Quiet N (d+1) (g ⋄ x) z c) :
    Via N d (feed g k ⋄ x) (d+1) (k ⋄ z) (c+2) := by
  have t := plainFeed ng pk
  have a := pk.pairing px.normal
  refine .silent (forceRoot N d t.normal px.normal) (t.on px.normal) ?_
  exact ((q.under a.normal a.clear).via.comp (preferL left pk px nz)).cost (by omega)

theorem addFan (left : strictL N d) (n) (pk : Plain k) (px : Plain x) :
    Via N d (feed (pad n A) k ⋄ x) (d+1) (k ⋄ fan n x) (n+2) :=
  prepare left (by simp) pk px (by simp [px.normal]) (prepareFan N (d+1) n px.normal)

theorem prepend (left : strictL N d) (nf0 : nf f=true) (pk : Plain k) (px : Plain x) :
    Via N d (feed (s ⋄ f) k ⋄ x) (d+1) (k ⋄ pair f x) 2 := by
  have nz : nf (pair f x)=true := by simp [nf0,px.normal]
  exact prepare left (by simp [nf0]) pk px nz (.stop (scan_nf nz))

theorem unary (left : strictL N d) (pk : Plain k) (px : Plain x) :
    Via N d (feed s k ⋄ x) (d+1) (k ⋄ (s ⋄ x)) 2 := by
  have nz : nf (s ⋄ x)=true := by simp [px.normal]
  exact prepare left nf_s pk px nz (.stop (scan_nf nz))

def loads : Nat → Term → Term
  | 0,k => k
  | n+1,k => feed A (loads n k)

theorem Plain.loadsAll (pk : Plain k) (n) : Plain (loads n k) := by
  induction n with
  | zero => exact pk
  | succ n ih => exact plainFeed nf_A ih

theorem pad_tail (n) (x) : pad n (pair s x) = pad (n+1) x := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (pair s) ih

theorem loadRun (n) (low : 64 ≤ d) (hi : d+n ≤ period N) (pk : Plain k) (px : Plain x) :
    Via N d (loads n k ⋄ x) (d+n) (k ⋄ pad n x) (2*n) := by
  induction n generalizing x d with
  | zero => exact .done
  | succ n ih =>
    rw [← pad_tail,show d+(n+1)=d+1+n by omega]
    have first := prepend (sl_big low (show d < period N by omega)) nf_s (pk.loadsAll n) px
    exact (first.comp (ih (by omega) (by omega) (plain_s.pairing px.normal))).cost (by omega)

/-- The four contractions with the maker are forced. Its right child
then contains a fresh self-application with a stored cell. -/
theorem makeCell (p0 : priority N d=true) (p1 : strictL N (d+1)) (px : Plain x) :
    Via N d (builder ⋄ (s ⋄ x)) (d+2) (x ⋄ cell x) 5 := by
  let X := s ⋄ x
  let m := cell x
  have pm : Plain m := plainCell px.normal
  have nx : nf X=true := by simp [X,px.normal]
  have h₁ : Plain (pair A B) := plainPair A B rfl rfl
  have h₂ : Plain (pair s X) := plain_s.pairing nx
  have h₃ : Plain (pair x m) := px.pairing pm.normal
  have h₄ : Plain (pair m (pair x m)) := pm.pairing h₃.normal
  have left₁ := forceRoot N (d+1) h₁.normal nx
  have left₂ := forceRoot N (d+1) h₂.normal pm.normal
  have e₁ : scan ((pair A B ⋄ X) ⋄ m) = [] := by
    rw [scan_flat (active left₁.1),h₁.on nx,scan_nf pm.normal]; rfl
  have e₂ : scan ((pair s X ⋄ m) ⋄ m) = [] := by
    rw [scan_flat (active left₂.1),h₂.on pm.normal,scan_nf pm.normal]; rfl
  refine .silent (forceRoot N d plainBuilder.normal nx) (plainBuilder.on nx) ?_
  refine .silent (forceLeft pm.normal left₁) e₁ ?_
  refine .silent (forceLeft pm.normal left₂) e₂ ?_
  exact (preferR p0 pm h₃ pm.normal).comp (preferL p1 px pm pm.normal)

end DepthS
