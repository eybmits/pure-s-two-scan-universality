import DepthMemory
import DepthRawClockFair

/-!
One causal reader for every raw binary compiler. It remembers just the
current history, never a copy of the input, table, or configuration.
A contraction in the third component permits a single bit to be appended.
The bit is determined by the sizes of the first two components.
-/
namespace Live.Branch.Raw.Uniform.Causal
open TwoScans TwoScans.Term DirectMemory Shield Clocks
open MultiwayObstruction (Reach)
open DepthS.Branch (Machine₂ stem stem_length)
open DepthS.Branch.Machine₂ (point walk)
open MultiwayChain (full develops)
variable {q k : Nat} {t u a b t' a' b' : Term} {w v : History}
variable {X Y : Term × History}

def bit (t a : Term) := decide (size a < size t)
def update (l r : Term) (w : History) : History :=
  if slot₃ l = slot₃ r then w else
    let v := w ++ [bit (slot₁ r) (slot₂ r)]
    if ((decode (slot₁ r)).lookup v).isSome then v else w

abbrev machine : DepthS.Memory.Monitor History Step where
  edge p p' := Step p.1 p'.1 ∧ p'.2=update p.1 p'.1 p.2
  project h := h.1
  total w e := ⟨update _ _ w,e,rfl⟩

def display (p : Term × History) := readAt (slot₁ p.1) p.2

theorem advance (e : machine.edge X Y) :
    Y.2=X.2 ∨ ∃ d, Y.2=X.2++[d] ∧ present (slot₁ Y.1) Y.2 := by
  rw [e.2,update]
  split
  · exact .inl rfl
  · dsimp only
    split
    · exact .inr ⟨_,rfl,by assumption⟩
    · exact .inl rfl

theorem prefix_run (r : machine.run X Y) : X.2 <+: Y.2 := by
  induction r with
  | refl => exact ⟨[],by simp⟩
  | tail _ e ih =>
    refine ih.trans ?_
    rcases advance e with h|⟨d,h,_⟩
    · rw [h]
    · exact ⟨[d],h.symm⟩

theorem run₁ (p : Reach t t') :
    machine.run (frame t a b,w) (frame t' a b,w) :=
  p.lift (fun y => (frame y a b,w)) (fun _ _ h => ⟨step₁ h,by simp [update]⟩)

theorem run₂ (p : Reach a a') :
    machine.run (frame t a b,w) (frame t a' b,w) :=
  p.lift (fun y => (frame t y b,w)) (fun _ _ h => ⟨step₂ h,by simp [update]⟩)

theorem commit (e : Step b b') (d : Bool) (k : bit t a=d) (h : present t (w++[d])) :
    machine.edge (frame t a b,w) (frame t a b',w++[d]) := by
  refine ⟨step₃ e,?_⟩
  unfold present at h
  simp [update,step_ne e,k,h]

variable (m : Machine₂ (Letters q) (Letters k)) (zero : m.blank=default)
variable (x : Tape (Letters q) (Letters k))

def initial : Term × History := (frame (input m x) clock clock,[])

theorem slots (r : machine.run (initial m x) X) :
    X.1=frame (slot₁ X.1) (slot₂ X.1) (slot₃ X.1) ∧
    Reach (input m x) (slot₁ X.1) ∧ Reach clock (slot₂ X.1) ∧ Reach clock (slot₃ X.1) := by
  obtain ⟨_,_,_,e,l,h,k⟩ := reach_split (machine.forget r)
  rw [e]
  exact ⟨rfl,l,h,k⟩

theorem visible (r : machine.run (initial m x) X) : present (slot₁ X.1) X.2 := by
  induction r with
  | refl => exact (at_initial m x _ .refl []).mpr rfl
  | @tail y z g e ih =>
    rcases advance e with h|⟨_,_,p⟩
    · rw [h]
      have k := machine.project e
      rw [(slots m x g).1,(slots m x (g.tail e)).1] at k
      exact persistent m x (slots m x g).2.1 (reach_iff.mp (.single k)).1 _ ih
    · exact p

include zero in
theorem sound (r : machine.run (initial m x) X) : display X=some (state m x X.2) :=
  sound_all m zero x (slots m x r).2.1 (visible m x r)

theorem walk_append (y : Cfg q k) (v w : History) :
    m.walk y (v++w)=m.walk (m.walk y v) w := by
  induction v generalizing y with
  | nil => rfl
  | cons d v ih => exact ih _

include zero in
theorem local_step (r : machine.run (initial m x) X) (e : machine.edge X Y) :
    (Y.2=X.2 ∧ display Y=display X) ∨ ∃ d, Y.2=X.2++[d] ∧
      display Y=some (Label.of q k (m.move (m.walk (point x) X.2) d)) := by
  rw [sound m zero x r,sound m zero x (r.tail e)]
  rcases advance e with h|⟨d,h,_⟩
  · exact .inl ⟨h,by rw [h]⟩
  · exact .inr ⟨d,h,by rw [h,state,walk_append]; rfl⟩

theorem available (p : Reach (input m x) t) (v : History) :
    ∃ z, Reach t z ∧ present z v := by
  by_cases h : present t v
  · exact ⟨_,.refl,h⟩
  obtain ⟨_,_,u,e,_,k⟩ := downstream m x p h
  exact ⟨_,u.tail e,k⟩

/-- While the third component waits we can prepare either next choice,
even beyond arbitrary prescribed reducts of the initial data and clock. -/
theorem prepare_next (p : Reach (input m x) t) (l : Reach clock a)
    (w : History) (d : Bool) :
    ∃ t' a', Reach t t' ∧ Reach a a' ∧ bit t' a'=d ∧ present t' (w++[d]) := by
  obtain ⟨z,k,h⟩ := available m x p (w++[d])
  cases d with
  | false =>
    obtain ⟨a',i,j⟩ := clock_grow l (size z)
    exact ⟨z,a',k,i,by simp [bit,Nat.not_lt_of_ge j.le],h⟩
  | true =>
    obtain ⟨z',i,j⟩ := grow m x (p.trans k) (size a)
    exact ⟨z',a,k.trans i,.refl,by simp [bit,j],persistent m x (p.trans k) i _ h⟩

theorem next_choice (r : machine.run (initial m x) X) (d : Bool) :
    ∃ Y Z, machine.run X Y ∧ Y.2=X.2 ∧ machine.edge Y Z ∧ Z.2=X.2++[d] := by
  obtain ⟨e,p,l,h⟩ := slots m x r
  obtain ⟨t',a',k,i,j,v⟩ := prepare_next m x p l X.2 d
  obtain ⟨b',g⟩ := clock_step h
  refine ⟨(frame t' a' (slot₃ X.1),X.2),(frame t' a' b',X.2++[d]),?_,rfl,commit g d j v,rfl⟩
  have eq : X=(frame (slot₁ X.1) (slot₂ X.1) (slot₃ X.1),X.2) := Prod.ext e rfl
  exact eq.symm ▸ (show machine.run (frame (slot₁ X.1) (slot₂ X.1) (slot₃ X.1),X.2)
    (frame t' a' (slot₃ X.1),X.2) from (run₁ k).trans (run₂ i))

theorem all_choices (r : machine.run (initial m x) X) (v : History) :
    ∃ Y, machine.run X Y ∧ Y.2=X.2++v := by
  induction v generalizing X with
  | nil => exact ⟨_,.refl,by simp⟩
  | cons d v ih =>
    obtain ⟨Y,Z,h,_,e,k⟩ := next_choice m x r d
    obtain ⟨U,p,q⟩ := ih (r.trans (h.tail e))
    exact ⟨U,(h.tail e).trans p,by rw [q,k,List.append_assoc]; rfl⟩

include zero in
theorem exact_future (r : machine.run (initial m x) X) (y : Label) :
    (∃ Y, machine.run X Y ∧ display Y=some y) ↔
      ∃ v, Label.of q k (m.walk (m.walk (point x) X.2) v)=y := by
  constructor
  · rintro ⟨Y,p,h⟩
    obtain ⟨v,e⟩ := prefix_run p
    rw [sound m zero x (r.trans p),state,← e,walk_append] at h
    exact ⟨v,Option.some.inj h⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨Y,p,h⟩ := all_choices m x r v
    exact ⟨Y,p,by rw [sound m zero x (r.trans p),state,h,walk_append]⟩

/-- At the very same raw term all words of any prescribed length can
coexist as distinct memory states. No later decisions are needed. -/
theorem common_at (n : Nat) :
    ∃ z, ∀ w : History, w.length=n → machine.run (initial m x) (z,w) := by
  induction n with
  | zero =>
    refine ⟨(initial m x).1,fun w h => ?_⟩
    rw [List.eq_nil_of_length_eq_zero h]
    exact .refl
  | succ n ih =>
    obtain ⟨z,g⟩ := ih
    obtain ⟨e,p,l,h⟩ := slots m x (g (List.replicate n false) (by simp))
    change z=frame (slot₁ z) (slot₂ z) (slot₃ z) at e
    obtain ⟨b',f⟩ := clock_step h
    let D := fun w : History => w.length=n+1
    have acts (w : {w // D w}) : ∃ t' a', Reach (slot₁ z) t' ∧ Reach (slot₂ z) a' ∧
        machine.run (initial m x) (frame t' a' b',w.val) := by
      obtain ⟨w,hw⟩ := w
      unfold D at hw
      have last : ∃ v d, w=v++[d] := by
        cases e : w.reverse with
        | nil => simp [List.reverse_eq_nil_iff.mp e] at hw
        | cons d u => exact ⟨u.reverse,d,by rw [← List.reverse_reverse w,e,List.reverse_cons]⟩
      obtain ⟨v,d,rfl⟩ := last
      have k := g v (by simpa using hw)
      rw [e] at k
      obtain ⟨t',a',j,o,i,u⟩ := prepare_next m x p l v d
      exact ⟨t',a',j,o,((k.trans (run₁ j)).trans (run₂ o)).tail (commit f d i u)⟩
    have unify (fin : Finset {w // D w}) : ∃ t' a', Reach (slot₁ z) t' ∧ Reach (slot₂ z) a' ∧
        ∀ w ∈ fin, machine.run (initial m x) (frame t' a' b',w.val) := by
      classical
      induction fin using Finset.induction_on with
      | empty => exact ⟨_,_,.refl,.refl,by simp⟩
      | insert i J _ ih =>
        obtain ⟨u,v,j,k,P⟩ := ih
        obtain ⟨u',v',j',k',Q⟩ := acts i
        obtain ⟨t',c,c'⟩ := MultiwayObstruction.confluent j j'
        obtain ⟨a',d,d'⟩ := MultiwayObstruction.confluent k k'
        refine ⟨t',a',j.trans c,k.trans d,fun w hw => ?_⟩
        rcases Finset.mem_insert.mp hw with rfl|b
        · exact (Q.trans (run₁ c')).trans (run₂ d')
        · exact ((P w b).trans (run₁ c)).trans (run₂ d)
    have finiteWords (k : Nat) : ∃ J : Finset History, ∀ w : History, w.length=k → w ∈ J := by
      induction k with
      | zero => exact ⟨{[]},fun w h => by simp [List.eq_nil_of_length_eq_zero h]⟩
      | succ k ih =>
        obtain ⟨J,g⟩ := ih
        refine ⟨J.image (false :: ·) ∪ J.image (true :: ·),fun w hw => ?_⟩
        cases w with
        | nil => contradiction
        | cons d w =>
          have l := g w (by simpa using hw)
          cases d
          · exact Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem _ l))
          · exact Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ l))
    classical
    obtain ⟨J,j⟩ := finiteWords (n+1)
    obtain ⟨u,v,_,_,ready⟩ := unify (J.subtype D)
    exact ⟨frame u v b',fun w hw => ready ⟨w,hw⟩ (by simp [j w hw])⟩

end Live.Branch.Raw.Uniform.Causal
