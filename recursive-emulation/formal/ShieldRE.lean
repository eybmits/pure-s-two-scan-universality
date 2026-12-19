import ShieldEncoding

/-! Saturate finite lists of pairs of prefix codes carrying bottom-up
states. Each generation applies congruence, a root S contraction and
transitivity. These lists witness recursive enumerability only. -/
namespace Shield.Universal
open TwoScans TwoScans.Term TwoScans.Automata
open MultiwayObstruction (Reach)

namespace Enumeration

variable {Q : Type}
abbrev Entry (Q : Type) := List Bool × Q
abbrev Edge (Q : Type) := Entry Q × Entry Q
def tag (A : Fold Q) (t : Term) : Entry Q := (code t,A.run t)
def join (A : Fold Q) (p q : Entry Q) : Entry Q :=
  (true :: (p.1 ++ q.1), A.fork p.2 q.2)
def both (A : Fold Q) (p q : Edge Q) : Edge Q :=
  (join A p.1 q.1,join A p.2 q.2)
def root (A : Fold Q) (x y z : Entry Q) : Edge Q :=
  (join A (join A (join A (tag A s) x) y) z,join A (join A x z) (join A y z))
def chain (p q : Edge Q) : Edge Q :=
  if p.2.1 = q.1.1 then (p.1,q.2) else p
def next (A : Fold Q) (p q r : Edge Q) : List (Edge Q) :=
  [p,both A p q,root A p.1 q.1 r.1,chain p q]
def grow (A : Fold Q) (xs : List (Edge Q)) :=
  xs.flatMap fun p => xs.flatMap fun q => xs.flatMap fun r => next A p q r
def stage (A : Fold Q) (n : Nat) : List (Edge Q) :=
  Nat.rec [(tag A s,tag A s)] (fun _ xs => grow A xs) n

variable (A : Fold Q)

theorem sound (n : Nat) {e : Edge Q} (h : e ∈ stage A n) :
    ∃ a b, e = (tag A a,tag A b) ∧ Reach a b := by
  induction n generalizing e with
  | zero =>
    exact ⟨s,s,List.mem_singleton.mp h,.refl⟩
  | succ n ih =>
    change e ∈ grow A (stage A n) at h
    simp only [grow,List.mem_flatMap] at h
    obtain ⟨p,hp,q,hq,r,hr,he⟩ := h
    obtain ⟨a,b,rfl,ab⟩ := ih hp
    obtain ⟨c,d,rfl,cd⟩ := ih hq
    obtain ⟨x,y,rfl,_⟩ := ih hr
    simp only [next,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · exact ⟨a,b,rfl,ab⟩
    · exact ⟨app a c,app b d,rfl,MultiwayCuts.pair_reach ab cd⟩
    · exact ⟨_,_,rfl,.single (.root a c x)⟩
    · unfold chain
      split
      · next h =>
          cases code_inj (show code b = code c from h)
          exact ⟨a,d,rfl,ab.trans cd⟩
      · exact ⟨a,b,rfl,ab⟩

theorem emit {n : Nat} {p q r e : Edge Q} (hp : p ∈ stage A n)
    (hq : q ∈ stage A n) (hr : r ∈ stage A n) (he : e ∈ next A p q r) :
    e ∈ stage A (n+1) :=
  List.mem_flatMap.mpr ⟨p,hp,List.mem_flatMap.mpr ⟨q,hq,List.mem_flatMap.mpr ⟨r,hr,he⟩⟩⟩

theorem later {n m : Nat} {p : Edge Q} (h : p ∈ stage A n) (le : n ≤ m) :
    p ∈ stage A m := by
  induction le with
  | refl => exact h
  | step _ ih => exact emit A ih ih ih (by simp [next])

def Seen (p : Edge Q) := ∃ n, p ∈ stage A n

theorem close {p q r e : Edge Q} (hp : Seen A p) (hq : Seen A q)
    (hr : Seen A r) (he : e ∈ next A p q r) : Seen A e := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hq
  obtain ⟨k,hk⟩ := hr
  exact ⟨i+j+k+1,emit A (later A hi (by omega)) (later A hj (by omega))
    (later A hk (by omega)) he⟩

theorem paired {p q : Edge Q} (hp : Seen A p) (hq : Seen A q) :
    Seen A (both A p q) :=
  close A hp hq hp (by simp [next])

theorem diagonal (t : Term) : Seen A (tag A t,tag A t) := by
  induction t with
  | s => exact ⟨0,List.mem_singleton_self _⟩
  | app _ _ ih jh => exact paired A ih jh

theorem single {a b} (h : Step a b) : Seen A (tag A a,tag A b) := by
  induction h with
  | root x y z =>
    exact close A (diagonal A x) (diagonal A y) (diagonal A z)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  | left r _ ih => exact paired A ih (diagonal A r)
  | right l _ ih => exact paired A (diagonal A l) ih

theorem complete {a b} (h : Reach a b) : Seen A (tag A a,tag A b) := by
  induction h with
  | refl => exact diagonal A _
  | tail _ step ih =>
    exact close A ih (single A step) ih (by simp [next,chain])

section
variable [Primcodable Q] [Fintype Q]
open Primrec

theorem join_pr : Primrec₂ (join A) := by
  have fork : Primrec₂ A.fork := dom_finite _
  exact to₂ (pair
    (list_cons.comp (const true) (list_append.comp (fst.comp fst) (fst.comp snd)))
    (fork.comp (snd.comp fst) (snd.comp snd)))

theorem next_pr {X : Type} [Primcodable X] {p q r : X → Edge Q}
    (hp : Primrec p) (hq : Primrec q) (hr : Primrec r) :
    Primrec fun x => next A (p x) (q x) (r x) := by
  have px := fst.comp hp
  have qx := fst.comp hq
  have rx := fst.comp hr
  have ap := join_pr A
  have hboth := pair (ap.comp px qx) (ap.comp (snd.comp hp) (snd.comp hq))
  have hroot := pair (ap.comp (ap.comp (ap.comp (const (tag A s)) px) qx) rx)
    (ap.comp (ap.comp px rx) (ap.comp qx rx))
  have hchain : Primrec fun x => chain (p x) (q x) :=
    Primrec.ite (Primrec.eq.comp (fst.comp (snd.comp hp)) (fst.comp qx))
      (pair px (snd.comp hq)) hp
  exact list_cons.comp hp (list_cons.comp hboth (list_cons.comp hroot
    (list_cons.comp hchain (const []))))

theorem grow_pr : Primrec (grow A) := by
  unfold grow
  apply list_flatMap Primrec.id
  unfold Primrec₂
  apply list_flatMap fst
  unfold Primrec₂
  apply list_flatMap (fst.comp fst)
  unfold Primrec₂
  exact next_pr A (snd.comp (fst.comp fst)) (snd.comp fst) snd

theorem stage_pr : Primrec (stage A) :=
  nat_rec₁ _ (to₂ ((grow_pr A).comp snd))

theorem test_pr (f : Q → Bool) : PrimrecRel fun (w : List Bool) (n : Nat) =>
    ∃ p ∈ stage A n, p.1.1 = w ∧ f p.2.2 = true := by
  have h : PrimrecRel fun (p : Edge Q) (w : List Bool) =>
      p.1.1 = w ∧ f p.2.2 = true :=
    PrimrecPred.and (Primrec.eq.comp (fst.comp (fst.comp fst)) snd)
      (Primrec.eq.comp ((dom_finite f).comp (snd.comp (snd.comp fst))) (const true))
  exact h.exists_mem_list.comp ((stage_pr A).comp snd) fst

end
end Enumeration

open Enumeration

theorem re_exist {p : List Bool → Nat → Prop} (h : PrimrecRel p) :
    REPred fun w => ∃ n, p w n := by
  obtain ⟨d,h⟩ := h
  let f (w : List Bool) (n : Nat) := @decide (p w n) (d (w,n))
  have hf : Primrec₂ f := h
  have hr : Partrec₂ fun w n => Part.some (f w n) := hf.to_comp
  refine (Partrec.rfind hr).dom_re.of_eq ?_
  intro w
  refine (Nat.rfind_dom (p := fun n => Part.some (f w n))).trans ?_
  simp [f]

/-- Every regular target gives a recursively enumerable reachability problem
on prefix strings. Ill-formed strings cannot be accepted. -/
theorem regular_re {L : Term → Prop} (h : Regular L) : REPred (problem L) := by
  classical
  obtain ⟨Q,states,A,f,ok⟩ := h
  let : Fintype Q := Fintype.ofList states.enum states.covers
  let : Primcodable Q := Primcodable.ofEquiv _ (Fintype.equivFin Q)
  refine (re_exist (test_pr A f)).of_eq ?_
  intro w
  constructor
  · rintro ⟨n,e,he,eq,flag⟩
    obtain ⟨a,b,rfl,red⟩ := Enumeration.sound A n he
    exact ⟨a,b,eq,red,(ok b).mp flag⟩
  · rintro ⟨a,b,eq,red,hb⟩
    obtain ⟨n,he⟩ := Enumeration.complete A red
    exact ⟨n,_,he,eq,(ok b).mpr hb⟩


end Shield.Universal
