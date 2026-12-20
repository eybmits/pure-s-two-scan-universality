import DepthCausal

/-!
Arbitrary prescribed infinite streams are possible with development
fairness, and conversely every fair path makes infinitely many choices.
The reader is evaluated on every contraction, without access to the
stream prescribed in the existence proof.
-/
namespace Live.Branch.Raw.Uniform.Causal
open TwoScans TwoScans.Term DirectMemory Shield Clocks
open MultiwayObstruction (Reach)
open DepthS.Branch (Machine₂ stem stem_length)
open DepthS.Branch.Machine₂ (point walk)
open MultiwayChain (full develops)
variable {q k : Nat} {t u a b t' a' b' : Term} {w v : History}
variable {X Y : Term × History}
variable {g : Nat → Term × History}

def Run (start : Term × History) (g : Nat → Term × History) :=
  g 0=start ∧ ∀ i, machine.edge (g i) (g (i+1))

theorem Run.raw (p : Run X g) : Path X.1 (Prod.fst ∘ g) :=
  ⟨congrArg Prod.fst p.1,fun i => machine.project (p.2 i)⟩

theorem Run.segment (p : Run X g) {i j : Nat} (l : i≤j) : machine.run (g i) (g j) := by
  induction l with
  | refl => exact .refl
  | step _ ih => exact ih.tail (p.2 _)

theorem Run.reached (p : Run X g) (i : Nat) : machine.run X (g i) := by
  simpa only [p.1] using p.segment (Nat.zero_le i)

variable (m : Machine₂ (Letters q) (Letters k)) (zero : m.blank=default)
variable (x : Tape (Letters q) (Letters k))

theorem targets (l : Reach (input m x) t) (k : Reach clock a)
    (w : History) (β : Nat → Bool) :
    ∃ T A : Nat → Term, T 0=t ∧ A 0=a ∧ ∀ i,
      Reach (T i) (T (i+1)) ∧ Reach (A i) (A (i+1)) ∧
      Reach (full t i) (T i) ∧ Reach (full a i) (A i) ∧
      bit (T (i+1)) (A (i+1))=β i ∧ present (T (i+1)) ((w++stem β i)++[β i]) := by
  let B := Nat × Term × Term
  let P (v : B) := Reach (full t v.1) v.2.1 ∧ Reach (full a v.1) v.2.2
  let R (v u : B) := u.1=v.1+1 ∧ Reach v.2.1 u.2.1 ∧ Reach v.2.2 u.2.2 ∧
    bit u.2.1 u.2.2=β v.1 ∧ present u.2.1 ((w++stem β v.1)++[β v.1])
  have serial (v : B) (h : P v) : ∃ u, R v u ∧ P u := by
    obtain ⟨y,e,d⟩ := MultiwayObstruction.confluent h.1 (develops (Nat.le_succ v.1))
    obtain ⟨z,f,j⟩ := MultiwayObstruction.confluent h.2 (develops (Nat.le_succ v.1))
    have v₁ : Reach t y := (develops (t:=t) (Nat.zero_le _)).trans d
    have v₂ : Reach a z := (develops (t:=a) (Nat.zero_le _)).trans j
    obtain ⟨T,A,p,q,g,h⟩ := prepare_next m x (l.trans v₁) (k.trans v₂) (w++stem β v.1) (β v.1)
    exact ⟨(v.1+1,T,A),⟨rfl,e.trans p,f.trans q,g,h⟩,d.trans p,j.trans q⟩
  obtain ⟨r,i,e,p⟩ := DepthS.Branch.path_of_serial (x:=(0,t,a)) R P ⟨.refl,.refl⟩ serial
  have n (j) : (r j).1=j := by
    induction j with
    | zero => rw [i]
    | succ j ih => rw [(e j).1,ih]
  refine ⟨fun i => (r i).2.1,fun i => (r i).2.2,by simp [i],by simp [i],fun j => ?_⟩
  obtain ⟨_,u,v,c,r'⟩ := e j
  obtain ⟨s₁,s₂⟩ := p j
  rw [n] at c r' s₁ s₂
  exact ⟨u,v,s₁,s₂,c,r'⟩

theorem fair_from_frame (l : Reach (input m x) t) (k : Reach clock a) (h : Reach clock b)
    (w : History) (β : Nat → Bool) :
    ∃ (g : Nat → Term × History) (j : Nat → Nat), Run (frame t a b,w) g ∧
      DevelopmentFair (Prod.fst ∘ g) ∧ StrictMono j ∧ ∀ i, (g (j i)).2=w++stem β i := by
  obtain ⟨T,A,i₁,i₂,e⟩ := targets m x l k w β
  obtain ⟨H,p,f⟩ := fair_exists singleton emptyTape h
  let F (i : Nat) := (frame (T i) (A i) (H i),w++stem β i)
  have st (i) : machine.run (F i) (F (i+1)) := by
    obtain ⟨u,v,_,_,d,r⟩ := e i
    dsimp only [F]
    rw [stem,← List.append_assoc]
    exact ((run₁ u).trans (run₂ v)).tail (commit (p.2 i) (β i) d r)
  have ne (i) : F (i+1)≠F i := by
    intro eq
    have u := congrArg (fun y : Term × History => y.2.length) eq
    simp [F] at u
  have base : F 0=(frame t a b,w) := by simp [F,i₁,i₂,p.1,stem]
  obtain ⟨g,j,z,e',mono,_,eq⟩ := concatenate (R:=machine.edge) F
    (s:=(frame t a b,w)) (by rw [base]) st (fun i => ⟨i+1,Nat.le_succ _,ne i⟩)
  have r : Run (frame t a b,w) g := ⟨z,e'⟩
  refine ⟨g,j,r,?_,?_,fun i => by rw [eq]⟩
  · apply fair_checkpoints r.raw p f
    intro i
    exact ⟨j i,T i,A i,by rw [Function.comp_apply,eq],(e i).2.2.1,(e i).2.2.2.1⟩
  · apply strictMono_nat_of_lt_succ
    intro i
    refine lt_of_le_of_ne (mono (Nat.le_succ _)) (fun k => ne i ?_)
    rw [← eq,← eq,k]

theorem fair_from (r : machine.run (initial m x) X) (β : Nat → Bool) :
    ∃ (g : Nat → Term × History) (j : Nat → Nat), Run X g ∧
      DevelopmentFair (Prod.fst ∘ g) ∧ StrictMono j ∧ ∀ i, (g (j i)).2=X.2++stem β i := by
  obtain ⟨e,l,k,h⟩ := slots m x r
  obtain ⟨g,j,p,f,v,u⟩ := fair_from_frame m x l k h X.2 β
  exact ⟨g,j,⟨p.1.trans (Prod.ext e.symm rfl),p.2⟩,f,v,u⟩

theorem fair_ready (p : Run (initial m x) g) (f : DevelopmentFair (Prod.fst ∘ g))
    (v : History) : ∃ n, ∀ j≥n, present (slot₁ (g j).1) v := by
  obtain ⟨z,k,h⟩ := available m x (t:=input m x) .refl v
  obtain ⟨n,r⟩ := ((fair_components p.raw).mp f).1 z k
  exact ⟨n,fun _ e => persistent m x k (r.trans (component_segment p.raw e).1) _ h⟩

theorem fair_change (p : Run (initial m x) g) (f : DevelopmentFair (Prod.fst ∘ g))
    (i : Nat) : ∃ n≥i, (g n).2≠(g i).2 := by
  by_contra no
  have eq (n) (k : n≥i) : (g n).2=(g i).2 := Classical.byContradiction fun h => no ⟨n,k,h⟩
  obtain ⟨u,l⟩ := fair_ready m x p f ((g i).2++[false])
  obtain ⟨v,r⟩ := fair_ready m x p f ((g i).2++[true])
  obtain ⟨j,h,t,a,b,c,y,z,e⟩ := third_moves p.raw f (clock_unbounded .refl) (max i (max u v))
  have ok : present t ((g i).2++[bit t a]) := by
    have d := l j (by omega)
    have k := r j (by omega)
    simp only [Function.comp_apply] at y
    rw [y,slot₁_frame] at d k
    cases bit t a
    · exact d
    · exact k
  have step := (p.2 j).2
  simp only [Function.comp_apply] at y z
  rw [eq (j+1) (by omega),eq j (by omega),y,z] at step
  unfold present at ok
  have bad := congrArg List.length step
  simp [update,step_ne e,ok] at bad

theorem fair_progress (p : Run (initial m x) g) (f : DevelopmentFair (Prod.fst ∘ g))
    (N : Nat) : ∃ n, ∀ j≥n, N ≤ (g j).2.length := by
  induction N with
  | zero => exact ⟨0,fun j _ => Nat.zero_le _⟩
  | succ N ih =>
    obtain ⟨i,h⟩ := ih
    obtain ⟨n,k,e⟩ := fair_change m x p f i
    have lt : (g i).2.length < (g n).2.length := by
      obtain ⟨v,l⟩ := prefix_run (p.segment k)
      rw [← l,List.length_append]
      cases v with
      | nil => simp at l; exact (e l.symm).elim
      | cons => simp
    exact ⟨n,fun j a => le_trans (Nat.succ_le_of_lt (lt_of_le_of_lt (h i le_rfl) lt))
      (prefix_run (p.segment a)).length_le⟩

include zero in
theorem fair_stream (β : Nat → Bool) :
    ∃ (g : Nat → Term × History) (j : Nat → Nat), Run (initial m x) g ∧
      DevelopmentFair (Prod.fst ∘ g) ∧ StrictMono j ∧
      (∀ i, (g (j i)).2=stem β i ∧ display (g (j i))=some (state m x (stem β i))) ∧
      (∀ n, (g n).2=stem β (g n).2.length ∧ display (g n)=some (state m x (g n).2)) := by
  obtain ⟨g,j,p,f,h,k⟩ := fair_from m x (X:=initial m x) .refl β
  have eq (i) : (g (j i)).2=stem β i := k i
  refine ⟨g,j,p,f,h,fun i => ⟨eq i,by rw [sound m zero x (p.reached _),eq]⟩,
    fun n => ⟨?_,sound m zero x (p.reached n)⟩⟩
  have pref (i j) (h : i≤j) : stem β i <+: stem β j := by
    induction h with
    | refl => exact ⟨[],by simp⟩
    | step _ ih => exact ih.trans ⟨[_],rfl⟩
  have a := prefix_run (p.segment (show n ≤ j n from h.id_le n))
  rw [eq] at a
  have l := a.length_le
  rw [stem_length] at l
  obtain ⟨v,e⟩ := a
  obtain ⟨u,r⟩ := pref _ _ l
  have same := congrArg (List.take (g n).2.length) (e.trans r.symm)
  rw [List.take_left, List.take_append_of_le_length (by simp),List.take_of_length_le (by simp)] at same
  exact same

end Live.Branch.Raw.Uniform.Causal
