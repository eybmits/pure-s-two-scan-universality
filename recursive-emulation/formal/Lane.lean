import LiveDispatch

/-! A demand-driven route. At each fork, first perform exactly the
forced contractions needed to expose the protected application, then
descend into one child. No step is taken in the other child. -/
namespace Live.LazyTable
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS Shield
local infixl:70 " ⋄ " => Term.app
variable {a b c d t u v w l r x y : Term} {p q : List Bool}

inductive Lane : Term → List Bool → Term → Prop
  | nil (t : Term) : Lane t [] t
  | cons {a l r : Term} {i : Bool} {p : List Bool} {b : Term} : Forced a (app l r) → Dark l →
      Lane (Shield.pick i l r) p b → Lane a (i::p) b

theorem Lane.comp (h : Lane a p b) (j : Lane b q c) : Lane a (p ++ q) c := by
  induction h with
  | nil => exact j
  | cons f dl _ ih => exact .cons f dl (ih j)

theorem Lane.link (h : Lane a p b) : Link a (route p) b := by
  induction h with
  | nil => exact Link.id _
  | cons f dl _ ih => exact (Live.project _ f dl).comp ih

private theorem terminal_unique (f : Forced a b) (g : Forced a c)
    (hb : ¬ Cold b) (hc : ¬ Cold c) : b = c := by
  induction f with
  | endAt =>
    cases g with
    | endAt => rfl
    | more k => exact (hb k).elim
  | more k e _ ih =>
    cases g with
    | endAt => exact (hc k).elim
    | more _ j g =>
      have eq := e.2 _ j.1
      cases eq
      exact ih g hb

theorem Lane.unique (h : Lane a p b) (j : Lane a p c) : b = c := by
  induction h with
  | nil => cases j; rfl
  | cons f dl _ ih =>
    cases j with
    | cons g dx k =>
      have eq := terminal_unique f g (fun z => z _ _ rfl dl) (fun z => z _ _ rfl dx)
      cases eq
      exact ih k

theorem goLeft (ha : nf a=true) (hb : nf b=true) (hx : nf x=true) (h : Hot a) :
    Lane (pair a b ⋄ x) [false] (a ⋄ x) :=
  .cons (force_pair ha hb hx) (h x) (.nil _)

theorem goRight (ha : nf a=true) (hb : nf b=true) (hx : nf x=true) (h : Hot a) :
    Lane (pair a b ⋄ x) [true] (b ⋄ x) :=
  .cons (force_pair ha hb hx) (h x) (.nil _)

theorem goCell (ha : nf a=true) (hx : nf x=true) :
    Lane (cellG a ⋄ x) [true] (x ⋄ pair a x) :=
  .cons (force_cell ha hx) (hot_cap _) (.nil _)

theorem wire_lane (p) (ht : nf t=true) (hot : Hot t) (hx : nf x=true) :
    Lane (wire p t ⋄ x) p (t ⋄ x) := by
  induction p with
  | nil => exact .nil _
  | cons i is ih =>
    have h : nf (wire is t)=true := by simp [ht]
    cases i
    · exact (goLeft h nf_cap hx (wire_hot is hot)).comp ih
    · exact (goRight nf_cap h hx hot_cap).comp ih

theorem strip_lane {bs : List Bool} {n : Nat} {b : Bool}
    (key : bs[n]? = some b) (seg) (hx : nf x=true) :
    Lane (strip seg bs ⋄ x) (hops seg n ++ [false,true]) (gate b ⋄ x) := by
  induction n generalizing bs with
  | zero =>
    cases bs with
    | nil => contradiction
    | cons j js =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at key
      subst j
      exact (goLeft (socket_nf b) (by simp) hx (socket_hot b)).comp
        (goRight nf_cap (gate_nf b) hx hot_cap)
  | succ n ih =>
    cases bs with
    | nil => simp at key
    | cons j js =>
      have a := (goRight (socket_nf j) (show nf (wire seg (strip seg js))=true by simp) hx
        (socket_hot j)).comp (wire_lane seg (strip_nf _ _) (strip_hot _ _) hx)
      rw [hops,List.append_assoc]
      exact a.comp (ih (bs:=js) key)

variable {α : Type} [DecidableEq α]

def PresentLane (seg : List Bool) (l : Alphabet α) (key : α) (env : Term) :=
  ∀ {cmd}, nf cmd=true → Lane (cellG cmd ⋄ env) (true::seg)
    (strip seg (mask l key) ⋄ pair cmd env)

def tapPath (n : Nat) (seg : List Bool) := hops seg (n+1) ++ [false,true]

variable {l : Alphabet α} {seg : List Bool} {key : α} {env cmd : Term}

theorem align_lane (h : PresentLane seg l key env) (ne : nf env=true) (nc : nf cmd=true) (i : α) :
    Lane (pad l seg i cmd ⋄ env) (tapPath l.items.length seg)
      (gate (decide (i=key)) ⋄ pair cmd env) := by
  unfold tapPath
  rw [alignment l seg i,List.append_assoc,List.append_assoc]
  exact (wire_lane _ (by simp [nc]) (hot_cell _) ne).comp
    ((h nc).comp (strip_lane (mask_at l key i) seg (by simp [nc,ne])))

open DirectMemory.Compiled (marker)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (e : Store Q Γ)

theorem toStripV (i : Desc Q Γ) (hx : nf x=true) :
    Lane (e.enc i ⋄ x) [false,false] (strip segV (mask e.tags i.tag) ⋄ x) := by
  obtain ⟨z,t,ht,j⟩ := e.enc_parts i
  rw [j]
  have h := head_nf e.tags i.tag z
  have n : nf (pair (strip segU (mask e.tags i.tag))
      (pair (strip [] (lamps i.tag z)) (s ⋄ marker e.tags i.tag)))=true := by
    simp [Compiled.marker]
  exact (goLeft h ht hx (head_hot _ _ _)).comp
    ((goLeft (strip_nf _ _) n hx (strip_hot _ _)).comp (Lane.nil _))

theorem toStripU (i : Desc Q Γ) (hx : nf x=true) :
    Lane (e.enc i ⋄ x) [false,true,false] (strip segU (mask e.tags i.tag) ⋄ x) := by
  obtain ⟨z,t,ht,j⟩ := e.enc_parts i
  rw [j]
  have h := head_nf e.tags i.tag z
  have n : nf (pair (strip [] (lamps i.tag z)) (s ⋄ marker e.tags i.tag))=true := by
    simp [Compiled.marker]
  exact (goLeft h ht hx (head_hot _ _ _)).comp
    ((goRight (strip_nf _ _) (by simp [n]) hx (strip_hot _ _)).comp
      ((goLeft (strip_nf _ _) n hx (strip_hot _ _)).comp (Lane.nil _)))

theorem presentV (u v : Desc Q Γ) : PresentLane segV e.tags v.tag (envG (e.enc u) (e.enc v)) := by
  intro cmd nc
  have ne : nf (envG (e.enc u) (e.enc v))=true := by simp
  have hx : nf (pair cmd (envG (e.enc u) (e.enc v)))=true := by simp [nc]
  exact (goCell nc ne).comp ((goLeft (e.ne v) (by simp) hx (e.he v)).comp (toStripV e v hx))

theorem presentU (u v : Desc Q Γ) :
    PresentLane segU e.tags u.tag (pack (e.second v.tag) (envG (e.enc u) (e.enc v))) := by
  intro cmd nc
  let a := envG (e.enc u) (e.enc v)
  let b := pack (e.second v.tag) a
  have na : nf a=true := by simp [a]
  have nb : nf b=true := by simp [b,na]
  have hx : nf (pair cmd b)=true := by simp [nc,nb]
  have f1 := goRight nf_cap (show nf (pair (e.second v.tag) a)=true by simp [na]) hx hot_cap
  have f2 := goRight (e.ns v.tag) na hx (e.hs _)
  have f3 := goRight (e.ne v) (show nf (pair (e.enc v) (pair (e.enc u) (cellG (e.enc v))))=true by simp) hx (e.he _)
  have f4 := goRight (e.ne v) (show nf (pair (e.enc u) (cellG (e.enc v)))=true by simp) hx (e.he _)
  have f5 := goLeft (e.ne u) (show nf (cellG (e.enc v))=true by simp) hx (e.he _)
  exact (goCell nc nb).comp (f1.comp (f2.comp (f3.comp (f4.comp (f5.comp (toStripU e u hx))))))

end Live.LazyTable
