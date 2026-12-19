import LiveAlarm
namespace Live
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
local infixl:70 " ⋄ " => Term.app
variable {a b c d t u v w l r x y : Term}
open DirectMemory.Compiled (marker)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

def bell : List Nat → Sel
  | [] => fun _ => none
  | i::is => Flow.alt (route (alarmPath i)) (bell is)

def detect (n m : Nat) (ports : List Nat) (t : Term) :=
  (loop (bell ports) (successor n m) t).isSome = true

theorem bell_iff (is : List Nat) (t : Term) :
    (bell is t).isSome = true ↔ ∃ i ∈ is, (route (alarmPath i) t).isSome = true := by
  induction is with
  | nil => simp [bell]
  | cons i is ih =>
    cases j : route (alarmPath i) t <;> simp [bell,Flow.alt,j,ih]

theorem iter_first (p : Sel) (i : Nat) (t : Term) :
    iter p (i+1) t = (p t).bind (iter p i) := by
  induction i with
  | zero => simp [iter]
  | succ i ih =>
    rw [iter,ih,Option.bind_assoc]
    rfl

theorem loop_iff (p q : Sel) (sh : Shrink q) (t : Term) :
    (loop p q t).isSome = true ↔
      ∃ i v, iter q i t = some v ∧ (p v).isSome = true := by
  induction t using WellFounded.induction (measure size).wf with
  | h t ih =>
    cases hp : p t with
    | some a =>
      have e : loop p q t = some a := by rw [loop,hp]
      exact ⟨fun _ => ⟨0,t,rfl,by simp [hp]⟩,fun _ => by simp [e]⟩
    | none =>
      cases hq : q t with
      | none =>
        rw [loop_stop hq,hp]
        constructor
        · intro h; contradiction
        · rintro ⟨i,v,hv,x⟩
          cases i with
          | zero => cases hv; simp [hp] at x
          | succ i => rw [iter_first,hq] at hv; contradiction
      | some a =>
        rw [loop_go hp hq sh,ih a (sh hq)]
        constructor
        · rintro ⟨i,v,hv,x⟩
          exact ⟨i+1,v,by rw [iter_first,hq,Option.bind_some,hv],x⟩
        · rintro ⟨i,v,hv,x⟩
          cases i with
          | zero => cases hv; simp [hp] at x
          | succ i =>
            rw [iter_first,hq,Option.bind_some] at hv
            exact ⟨i,v,hv,x⟩

theorem detect_iff (n m : Nat) (ports : List Nat) (t : Term) :
    detect n m ports t ↔
      ∃ i v, iter (successor n m) i t = some v ∧
        ∃ j ∈ ports, (route (alarmPath j) v).isSome = true := by
  simp only [detect,loop_iff _ _ (successor_shrink _ _),bell_iff]

theorem bell_tracks (ports : List Nat) : Flow.Tracks (bell ports) := by
  induction ports with
  | nil => exact Flow.Tracks.fail
  | cons _ _ ih => exact Flow.Tracks.or (Flow.Tracks.path _) ih

theorem detect_prune (n m : Nat) (ports : List Nat) (h : prune t = prune u) :
    detect n m ports t ↔ detect n m ports u := by
  have eq := Flow.Tracks.respects
    (Flow.Tracks.repeat (bell_tracks ports) (Flow.tracks_successor n m) (successor_shrink _ _)) h
  simpa [detect] using (show ((loop (bell ports) (successor n m) t).map prune).isSome = true ↔
      ((loop (bell ports) (successor n m) u).map prune).isSome = true by rw [eq])

variable (tags : Tags Q Γ) (pred : Q → Bool)
def ports := (tags.items.filter (fun k => k.control.any (fun m => pred m.state))).map
    (fun k => tags.items.idxOf k)
def accepts (t : Term) := detect tags.items.length (width tags) (ports tags pred) t
end Live
