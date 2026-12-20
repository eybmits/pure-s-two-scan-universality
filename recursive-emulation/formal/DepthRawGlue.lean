import DepthStream

/-! Concatenation of countably many finite reduction paths, with no
artificial identity steps. Empty segments are allowed. -/
namespace Live.Branch.Raw

variable {X : Type} {s u v : X} {R : X → X → Prop}

structure Segment (R : X → X → Prop) (s : X) where
  len : Nat
  atTime : Nat → X
  initial : atTime 0=s
  steps : ∀ i, i<len → R (atTime i) (atTime (i+1))

namespace Segment

def last (p : Segment R s) := p.atTime p.len

def extendsTo (p q : Segment R s) :=
  p.len ≤ q.len ∧ ∀ n ≤ p.len, q.atTime n=p.atTime n

theorem extendsTo.trans {p q r : Segment R s} (h : p.extendsTo q) (g : q.extendsTo r) :
    p.extendsTo r :=
  ⟨le_trans h.1 g.1,fun i e => (g.2 i (le_trans e h.1)).trans (h.2 i e)⟩

theorem more (p : Segment R s) (h : R p.last u) :
    ∃ q : Segment R s, p.extendsTo q ∧ q.last=u := by
  let f (i : Nat) := if i≤p.len then p.atTime i else u
  have eq (i : Nat) (k : i ≤ p.len) : f i=p.atTime i := ite_eq_left k
  have end_ : f (p.len+1)=u := ite_eq_right (by omega)
  have st (i : Nat) (k : i < p.len+1) : R (f i) (f (i+1)) := by
    rw [eq i (by omega)]
    rcases Nat.eq_or_lt_of_le (show i≤p.len by omega) with rfl|a
    · rw [end_]; exact h
    · rw [eq (i+1) a]
      exact p.steps i a
  exact ⟨⟨p.len+1,f,(eq 0 (Nat.zero_le _)).trans p.initial,st⟩,
    ⟨Nat.le_succ _,eq⟩,end_⟩

theorem append (p : Segment R s) (h : Relation.ReflTransGen R p.last u) :
    ∃ q : Segment R s, p.extendsTo q ∧ q.last=u := by
  induction h with
  | refl => exact ⟨p,⟨le_rfl,fun _ _ => rfl⟩,rfl⟩
  | tail _ g ih =>
    obtain ⟨q,k,rfl⟩ := ih
    obtain ⟨r,j,e⟩ := q.more g
    exact ⟨r,k.trans j,e⟩

end Segment

theorem concatenate (F : Nat → X) (init : Relation.ReflTransGen R s (F 0))
    (step : ∀ i, Relation.ReflTransGen R (F i) (F (i+1)))
    (moving : ∀ i, ∃ j ≥ i, F j≠F i) :
    ∃ (g : Nat → X) (times : Nat → Nat), g 0=s ∧ (∀ n, R (g n) (g (n+1))) ∧
      Monotone times ∧ (∀ n, ∃ i, n≤times i) ∧ ∀ i, g (times i)=F i := by
  let emp : Segment R s := ⟨0,fun _ => s,rfl,fun n h => by omega⟩
  obtain ⟨p,_,start⟩ := emp.append init
  let T := Nat × Segment R s
  let P (v : T) := v.2.last=F v.1
  let grow (v w : T) := w.1=v.1+1 ∧ v.2.extendsTo w.2
  have next (v : T) (h : P v) : ∃ w, grow v w ∧ P w := by
    have e := step v.1
    unfold P at h
    rw [← h] at e
    obtain ⟨q,k,l⟩ := v.2.append e
    exact ⟨(v.1+1,q),⟨rfl,k⟩,l⟩
  obtain ⟨r,z,inc,end_⟩ :=
    DepthS.Branch.path_of_serial (x:=(0,p)) grow P start next
  let B (i : Nat) := (r i).2
  have index (n) : (r n).1=n := by
    induction n with
    | zero => rw [z]
    | succ i ih => rw [(inc i).1,ih]
  have atEnd (i : Nat) : (B i).last=F i := (end_ i).trans (congrArg F (index i))
  have agree (i j : Nat) (h : i≤j) : (B i).extendsTo (B j) := by
    induction h with
    | refl => exact ⟨le_rfl,fun _ _ => rfl⟩
    | step _ ih => exact ih.trans (inc _).2
  have cover (n : Nat) : ∃ i, n≤(B i).len := by
    induction n with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨i,hi⟩ := ih
      obtain ⟨j,hj,ne⟩ := moving i
      have m := agree i j hj
      have lt : (B i).len < (B j).len := by
        apply lt_of_le_of_ne m.1
        intro e
        apply ne
        rw [← atEnd,← atEnd,Segment.last,Segment.last,← e]
        exact m.2 _ le_rfl
      exact ⟨j,by omega⟩
  choose K bound using (fun n => cover n)
  let g (n : Nat) := (B (K n)).atTime n
  have atTime (n i) (h : n≤(B i).len) : g n=(B i).atTime n := by
    rcases le_total (K n) i with e|e
    · exact ((agree _ _ e).2 _ (bound n)).symm
    · exact (agree _ _ e).2 _ h
  refine ⟨g,fun i => (B i).len,(B (K 0)).initial,?_,fun i j e => (agree i j e).1,cover,
    fun i => (atTime _ i le_rfl).trans (atEnd i)⟩
  intro n
  obtain ⟨i,a⟩ := cover (n+1)
  rw [atTime _ i (by omega),atTime _ i a]
  exact (B i).steps n a

end Live.Branch.Raw
