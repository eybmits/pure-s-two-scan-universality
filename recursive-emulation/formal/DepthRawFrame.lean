import DepthRawRead

/-! A single decoder on untyped S trees. Two unary numbers give the
sizes of the state and tape alphabets minus one. Their normal wrapper
is inert under unrestricted reduction. -/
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

abbrev Letters (n : Nat) := Fin (n+1)
def alphabet (n : Nat) : Alphabet (Letters n) :=
  ⟨List.finRange _,List.mem_finRange⟩
def keys (q k : Nat) := Alphabet.tags (alphabet q) (alphabet k)

def wrap (q k : Nat) (t : Term) := pair (pair (markerNat q) (markerNat k)) t
def payload : Term → Term
  | app _ r => r
  | s => s

theorem wrap_move (h : Step t u) : Step (wrap q k t) (wrap q k u) := .right _ h
theorem wrap_reach (h : Reach t u) : Reach (wrap q k t) (wrap q k u) := by
  induction h with
  | refl => exact .refl
  | tail _ g ih => exact ih.tail (wrap_move g)

theorem unwrap_move (h : Step (wrap q k t) u) :
    ∃ r, u=wrap q k r ∧ Step t r := by
  rcases pair_move h with ⟨r,_,e⟩|⟨r,f,e⟩
  · exact (fixed_step (by simp) e).elim
  · exact ⟨r,f,e⟩

theorem unwrap_reach (h : Reach (wrap q k t) u) :
    ∃ r, u=wrap q k r ∧ Reach t r := by
  induction h with
  | refl => exact ⟨_,rfl,.refl⟩
  | tail _ e ih =>
    obtain ⟨r,rfl,g⟩ := ih
    obtain ⟨v,f,m⟩ := unwrap_move e
    exact ⟨v,f,g.tail m⟩

theorem wrapped_path {g : Nat → Term} (p : Path s₀ g) :
    Path (wrap q k s₀) (fun i => wrap q k (g i)) :=
  ⟨congrArg _ p.1,fun i => wrap_move (p.2 i)⟩

theorem unwrapped_path {g : Nat → Term} (p : Path (wrap q k s₀) g) :
    Path s₀ (payload ∘ g) ∧ ∀ i, g i=wrap q k (payload (g i)) := by
  have eq (i) : g i=wrap q k (payload (g i)) := by
    obtain ⟨r,h,_⟩ := unwrap_reach (p.reached i)
    rw [h]; rfl
  refine ⟨⟨by rw [Function.comp_apply,p.1]; rfl,fun i => ?_⟩,eq⟩
  have e := p.2 i
  rw [eq i] at e
  obtain ⟨r,f,m⟩ := unwrap_move e
  rw [Function.comp_apply,Function.comp_apply,f]
  exact m

abbrev Cfg (q k : Nat) := Turing.TM0.Cfg (Letters k) (Letters q)
inductive Label where
  | of (q k : Nat) (y : Cfg q k)

def value (q k : Nat) (t : Term) :=
  (readCall (keys q k) t).map (fun x => Label.of q k (point x))

def body (q k : Nat) (t : Term) :=
  render (value q k) (keys q k).items.length (width (keys q k)) t

/-- The only argument of this reader is the present pure S tree. -/
def decode : Term → Image (Option Label)
  | app (app s (app (app s a) b)) t => body (size a - 1) (size b - 1) t
  | _ => .empty

def present (t : Term) (w : History) := ((decode t).lookup w).isSome=true
def readAt (t : Term) (w : History) := ((decode t).lookup w).join

theorem bounded (t : Term) : (decode t).count ≤ size t := by
  unfold decode
  split
  · rename_i a b z
    unfold body
    apply le_trans (count_bound ..)
    simp only [size]
    omega
  · exact Nat.zero_le _

@[simp] theorem opens (q k : Nat) (t : Term) : decode (wrap q k t) = body q k t := by
  change body (size (markerNat q) - 1) (size (markerNat k) - 1) t=_
  simp

theorem location (q k : Nat) (t : Term) (w : History) :
    present (wrap q k t) w ↔ view (keys q k) t w := by
  simp [present,body,exact_read,view,visible]

theorem reads (q k : Nat) (t : Term) (w : History) :
    readAt (wrap q k t) w = (vertex (keys q k) t w).map (Label.of q k) := by
  rw [readAt,opens,body,exact_read,vertex,inspect]
  cases walk _ _ _ t with
  | none => rfl
  | some z =>
    simp [value,Function.comp_def]

end Live.Branch.Raw.Uniform
