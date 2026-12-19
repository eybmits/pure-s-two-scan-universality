import DepthOrder

/-! Scan every application without following a distinguished path.
An entry carries a normal badge. The contraction of an entry on its
argument leaves its badge applied to the identical argument. Read the
same event in both cases. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app

abbrev Event := Term × Term

def badge (z : Term) := pair (s ⋄ (s ⋄ z)) s
def entry (z k : Term) := pair (badge z) k

def badgeOf : Term → Option Term
  | app (app s (app s (app s z))) s => some z
  | _ => none

def raw (f : Term) : Option Term :=
  match f with
  | app (app s a) _ => (badgeOf f).or (badgeOf a)
  | _ => none

def eye (f : Term) := if nf f then raw f else none

def event (l r : Term) : List Event := ((eye l).map (fun h => (h,r))).toList

def scan : Term → List Event
  | s => []
  | app l r => scan l ++ event l r ++ scan r

variable {a b k l r t u x y z : Term} {d N : Nat}

@[simp] theorem nf_badge (z) : nf (badge z) = nf z := by simp [badge]
@[simp] theorem nf_entry (z k) : nf (entry z k) = (nf z && nf k) := by simp [entry]
@[simp] theorem raw_badge (z) : raw (badge z) = some z := rfl
@[simp] theorem raw_entry (z k) : raw (entry z k) = some z := by cases k <;> rfl
@[simp] theorem raw_s : raw s = none := rfl
@[simp] theorem raw_s1 (x) : raw (s ⋄ x) = none := rfl
@[simp] theorem badgeOf_s : badgeOf s = none := rfl
@[simp] theorem badgeOf_s1 (x) : badgeOf (s ⋄ x) = none := rfl
@[simp] theorem badgeOf_pair_s (b) : badgeOf (pair s b) = none := by cases b <;> rfl
@[simp] theorem badgeOf_pair_arg (a b c) : badgeOf (pair a (b ⋄ c)) = none := by simp [pair,badgeOf]
@[simp] theorem raw_pair_s (b) : raw (pair s b) = none := by cases b <;> rfl
@[simp] theorem raw_pair_arg (a b c) : raw (pair a (b ⋄ c)) = badgeOf a := by
  change (badgeOf (pair a (b ⋄ c))).or (badgeOf a) = _
  rw [badgeOf_pair_arg]; rfl
@[simp] theorem raw_pair_pair (a b r) : raw (pair (pair a b) r) = badgeOf (pair a b) := by
  cases r <;> rfl
@[simp] theorem raw_tower (a b r) : raw (pair (s ⋄ pair a b) r) = none := by
  cases r <;> rfl
@[simp] theorem raw_A (r) : raw (pair A r) = none := by cases r <;> rfl

theorem unmarked (h : raw t = none) : badgeOf t = none := by
  cases t with
  | s => rfl
  | app l r =>
    cases l with
    | s => rfl
    | app f a =>
      cases f with
      | app => rfl
      | s =>
        change (badgeOf (pair a r)).or (badgeOf a) = none at h
        cases q : badgeOf (pair a r)
        · exact q
        · rw [q] at h; contradiction

theorem eye_nf (h : nf (l ⋄ r) = true) : eye l = none := by
  have h' : (root l r).isNone = true := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp h).1).1
  unfold eye
  cases l with
  | s => rfl
  | app f g =>
    cases f with
    | s => simp
    | app q a =>
      cases q with
      | s => contradiction
      | app => simp [raw]

theorem scan_nf (h : nf t = true) : scan t = [] := by
  induction t with
  | s => rfl
  | app l r ih jh =>
    have e := eye_nf h
    simp only [nf, Bool.and_eq_true] at h
    simp [scan,ih h.1.2,jh h.2,event,e]

theorem scan_call (ht : nf t = true) (hx : nf x = true) (g : raw t = none) :
    scan (t ⋄ x) = [] := by
  simp [scan,scan_nf ht,scan_nf hx,event,eye,g]

theorem scan_apply (ht : nf t = true) (hx : nf x = true) (g : raw t = some z) :
    scan (t ⋄ x) = [(z,x)] := by
  simp [scan,scan_nf ht,scan_nf hx,event,eye,g,ht]

theorem scan_flat (h : nf l = false) : scan (l ⋄ r) = scan l ++ scan r := by
  simp [scan,event,eye,h]
theorem eye_off (h : nf t = false) : eye t = none := by simp [eye,h]
theorem eye_raw (h : raw t = none) : eye t = none := by simp [eye,h]

theorem scan_sub {p : Event} (h : Occ t u) (k : p ∈ scan t) : p ∈ scan u := by
  induction h with
  | here => exact k
  | left _ ih => simp [scan,ih]
  | right _ ih => simp [scan,ih]

theorem entry_occ (hz : nf z=true) (hk : nf k=true) (h : Occ (entry z k ⋄ x) t) :
    (z,x) ∈ scan t := by
  apply scan_sub h
  simp [scan,event,eye,hz,hk]

theorem badge_occ (hz : nf z=true) (h : Occ (badge z ⋄ x) t) :
    (z,x) ∈ scan t := by
  apply scan_sub h
  simp [scan,event,eye,hz]

end DepthS
