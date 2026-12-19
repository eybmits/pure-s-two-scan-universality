import BranchGraph

/-!
Access to a fresh, unreduced payload. A selector may report a payload after
one of its siblings has had to execute many steps. To control the order of
branch exposure, execute that sibling alone and freeze the payload. This
property does not follow from the eventual sweep theorem alone.
-/
namespace Live.Branch
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
open MultiwayCuts (pair_reach)
local infixl:70 " ⋄ " => Term.app

def Lifts (K : Term → Term) := ∀ {x y}, Reach x y → Reach (K x) (K y)
def Free (p : Sel) : Prop :=
  ∀ {t u}, p t = some u → ∃ K : Term → Term, Lifts K ∧ K u = t ∧
    ∀ {v}, Reach u v → p (K v) = some v

/-- K can be prepared with the fresh payload b and held fixed while b
evolves, without disturbing the selector that leads to the payload. -/
def Socket (a : Term) (p : Sel) (b : Term) : Prop :=
  ∃ K : Term → Term, Lifts K ∧ Reach a (K b) ∧
    ∀ {v}, Reach b v → p (K v) = some v

variable {a b c t u x : Term} {p q : Sel}

theorem Free.step (i : Bool) : Free (Live.step i) := by
  intro t u hit
  cases t with
  | s => contradiction
  | app l r =>
    rw [Live.step] at hit
    split at hit
    · rename_i hot
      cases hit
      cases i with
      | false =>
        refine ⟨(· ⋄ r),fun h => pair_reach h .refl,rfl,?_⟩
        intro v hv
        exact ite_eq_left (hot.future hv)
      | true =>
        refine ⟨(l ⋄ ·),fun h => pair_reach .refl h,rfl,?_⟩
        intro v hv
        exact ite_eq_left hot
    · contradiction

theorem Free.seq (i : Free p) (j : Free q) : Free (p ⊙ₗ q) := by
  intro t u hit
  obtain ⟨v,h,k⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨f,m,a,s⟩ := i h
  obtain ⟨g,n,b,z⟩ := j k
  refine ⟨f ∘ g,fun e => m (n e),by simp [b,a],?_⟩
  intro y r
  exact Option.bind_eq_some_iff.mpr ⟨_,s (b ▸ n r),z r⟩

theorem Free.path (w : List Bool) : Free (route w) := by
  induction w with
  | nil =>
    intro t u hit
    cases hit
    exact ⟨id,fun e => e,rfl,fun _ => rfl⟩
  | cons i w ih => exact Free.seq (Free.step i) ih

theorem Free.port (n : Nat) (seg : List Bool) : Free (Live.port n seg) :=
  Free.seq (Free.seq (Free.path _) (Free.seq (Free.step _) (Free.step _)))
    (Free.seq (Free.step _) (Free.step _))

theorem Free.install : Free installPath :=
  Free.seq (Free.step _) (Free.seq (Free.step _) (Free.seq (Free.step _) (Free.step _)))

theorem Free.socket (l : Link a p b) (h : Free p) : Socket a p b := by
  obtain ⟨n,k⟩ := l.transfer inner
  obtain ⟨K,m,e,j⟩ := h (k 0)
  exact ⟨K,m,by rw [show K b = _ from e]; exact inner.later _ _,j⟩

theorem Socket.comp (i : Socket a p b) (j : Socket b q c) : Socket a (p ⊙ₗ q) c := by
  obtain ⟨f,m,u,s⟩ := i
  obtain ⟨g,n,v,z⟩ := j
  refine ⟨f ∘ g,fun e => m (n e),u.trans (m v),?_⟩
  intro y r
  exact Option.bind_eq_some_iff.mpr ⟨_,s (v.trans (n r)),z r⟩

theorem Socket.step {side} (h : Link a (Live.step side) b) : Socket a (Live.step side) b :=
  Free.socket h (Free.step side)

theorem Socket.altLeft (i : Socket a p b) : Socket a (Flow.alt p q) b := by
  obtain ⟨f,m,u,s⟩ := i
  exact ⟨f,m,u,fun r => by simp [Flow.alt,s r]⟩

theorem Socket.altRight (no : Block a p) (i : Socket a q b) : Socket a (Flow.alt p q) b := by
  obtain ⟨f,m,u,s⟩ := i
  exact ⟨f,m,u,fun r => by simp [Flow.alt,no (u.trans (m r)),s r]⟩

theorem Socket.loop_done (i : Socket a p b) : Socket a (loop p q) b := by
  obtain ⟨f,m,u,s⟩ := i
  exact ⟨f,m,u,fun r => by rw [loop,s r]⟩

theorem Socket.loop_next (no : Block a p) (i : Socket a q b) (shr : Shrink q)
    (j : Socket b (loop p q) c) : Socket a (loop p q) c := by
  obtain ⟨f,m,u,s⟩ := i.comp j
  refine ⟨f,m,u,?_⟩
  intro y r
  obtain ⟨v,k,h⟩ := Option.bind_eq_some_iff.mp (s r)
  exact (loop_go (no (u.trans (m r))) k shr).trans h

/-- At each row, earlier mismatches stay blocked. Later rows can be frozen. -/
private theorem access_aux {α : Type} (src : α → Term) (hn : ∀ i, nf (src i)=true)
    (hh : ∀ i, Hot (src i)) (hx : nf x=true) (key : α) (port : Sel)
    (hit : Socket (src key ⋄ x) port b)
    (miss : ∀ i, i ≠ key → Block (src i ⋄ x) port)
    (is : List α) (mem : key ∈ is) :
    Socket (bankAux src is ⋄ x) (select is.length port) b := by
  induction is with
  | nil => contradiction
  | cons i is ih =>
    have l : Link (bankAux src (i::is) ⋄ x) L (src i ⋄ x) :=
      lft (hn i) (bankAux_nf _ hn is) hx (hh i)
    have r : Link (bankAux src (i::is) ⋄ x) R (bankAux src is ⋄ x) :=
      rgt (hn i) (bankAux_nf _ hn is) hx (hh i)
    by_cases same : i = key
    · subst i
      exact Socket.altLeft ((Socket.step l).comp hit)
    · exact Socket.altRight (l.block (miss i same))
        ((Socket.step r).comp (ih (List.mem_of_ne_of_mem (Ne.symm same) mem)))

theorem access {α : Type} [DecidableEq α] {l : Alphabet α} {key : α} {seg : List Bool}
    (h : Present seg l key x) (ne : nf x=true) (cmd : α → Term)
    (hn : ∀ i, nf (cmd i)=true) (hh : ∀ i, Hot (cmd i)) :
    Socket (switch l seg cmd ⋄ x) (switchOut l.items.length (width l) seg)
      (cmd key ⋄ pack (cmd key) x) :=
  access_aux (fun i => pad l seg i (cmd i)) (fun i => pad_nf l seg i _ (hn i))
    (fun i => pad_hot l seg i _ (hh i)) ne key _
    (Free.socket (row_link h ne (hn _) (hh _)) (Free.port _ _))
    (fun i miss => row_block h ne (hn i) miss) _ (List.mem_dedup.mpr (l.cover key))

end Live.Branch
