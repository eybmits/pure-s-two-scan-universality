import ShieldSweep

namespace Shield
open TwoScans TwoScans.Term TwoScans.Frames DirectS
open MultiwayObstruction (Reach)
open DirectMemory MultiwayFork
local infixl:70 " ⋄ " => Term.app

open MultiwayProduct (SetOfWords)
structure Snapshot where
  words : SetOfWords
  record : List Bool → Option Term

instance : EmptyCollection Snapshot := ⟨⟨∅,fun _ => none⟩⟩
abbrev Read := Term → Snapshot
variable {a b c t u v l r x y z : Term} {F G H : Read}

/-- Both the complete set of future observations and the present observation agree. -/
structure MatchAt (F G : Read) (t u : Term) : Prop where
  now : F t = G u
  forth : ∀ t', Reach t t' → ∃ u', Reach u u' ∧ F t' = G u'
  back : ∀ u', Reach u u' → ∃ t', Reach t t' ∧ F t' = G u'

theorem MatchAt.trans (p : MatchAt F G t u) (q : MatchAt G H u v) : MatchAt F H t v := by
  refine ⟨p.now.trans q.now,?_,?_⟩
  · intro w r
    obtain ⟨_,i,j⟩ := p.forth _ r
    obtain ⟨_,k,m⟩ := q.forth _ i
    exact ⟨_,k,j.trans m⟩
  · intro w r
    obtain ⟨_,i,j⟩ := q.back _ r
    obtain ⟨_,k,m⟩ := p.back _ i
    exact ⟨_,k,m.trans j⟩

namespace Sweep
def atTime (f : Sweep) : Nat → Term → Term
  | 0,t => t
  | n+1,t => f.atTime n (f.run t)
variable (f : Sweep)

theorem later (n : Nat) (t : Term) : Reach t (f.atTime n t) := by
  induction n generalizing t with
  | zero => exact .refl
  | succ n ih => exact (f.steps _).trans (ih _)

theorem plus (n m : Nat) (t : Term) :
    f.atTime (n+m) t = f.atTime m (f.atTime n t) := by
  induction n generalizing t with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add]; exact ih _

theorem on_dark (n : Nat) (d : Dark l) :
    f.atTime n (l ⋄ r) = (f.atTime n l) ⋄ (f.atTime n r) := by
  induction n generalizing l r with
  | zero => rfl
  | succ n ih =>
    rw [atTime, f.both d]
    exact ih (d.future (f.steps _))

theorem executes (h : Forced a b) : ∃ n, f.atTime n a = b := by
  induction h with
  | endAt => exact ⟨0,rfl⟩
  | more _ k _ ih =>
    obtain ⟨n,m⟩ := ih
    exact ⟨n+1,by rw [atTime,f.only k,m]⟩
end Sweep

structure Route (a : Term) (F : Read) (b : Term) (G : Read) : Prop where
  src : F a = ∅
  dst : G b = ∅
  transfer : ∀ f : Sweep, ∃ n, ∀ k, F (f.atTime (n+k) a) = G (f.atTime k b)
  visit : ∀ t, Reach a t → ∃ u, Reach b u ∧ MatchAt F G t u

theorem Route.comp (p : Route a F b G) (q : Route b G c H) : Route a F c H := by
  refine ⟨p.src,q.dst,?_,?_⟩
  · intro f
    obtain ⟨n,h⟩ := p.transfer f
    obtain ⟨m,r⟩ := q.transfer f
    exact ⟨n+m,fun k => by rw [Nat.add_assoc,h,r]⟩
  intro t r
  obtain ⟨_,i,j⟩ := p.visit _ r
  obtain ⟨_,k,m⟩ := q.visit _ i
  exact ⟨_,k,j.trans m⟩

theorem Only.cases' (a1 : Only a b) (p : Reach a t) : t = a ∨ Reach b t := by
  induction p with
  | refl => exact .inl rfl
  | tail _ st ih =>
    rcases ih with rfl | r
    · exact .inr ((a1.2 _ st).symm ▸ (Relation.ReflTransGen.refl : Reach b b))
    · exact .inr (r.tail st)

theorem Forced.reach (p : Forced a b) : Reach a b := by
  induction p with
  | endAt => exact .refl
  | more _ k _ ih => exact (Relation.ReflTransGen.single k.1).trans ih

theorem Forced.cone (p : Forced a b) (q : Reach a t) : (Cold t ∧ Reach t b) ∨ Reach b t := by
  induction p with
  | endAt => exact .inr q
  | more h k l ih =>
    rcases k.cases' q with rfl | j
    · exact .inl ⟨h,(Relation.ReflTransGen.single k.1).trans l.reach⟩
    · exact ih j

def Quiet (F : Read) := ∀ t, Cold t → F t = ∅
def pick (bit : Bool) (x y : Term) := if bit then y else x

theorem project (bit : Bool) (p : Forced a (l ⋄ r)) (cold : Cold a)
    (dl : Dark l) (silence : Quiet F) (empty : G (pick bit l r) = ∅)
    (see : ∀ x y, Reach l x → Reach r y → F (x ⋄ y) = G (pick bit x y)) :
    Route a F (pick bit l r) G := by
  refine ⟨silence a cold,empty,?_,?_⟩
  · intro f
    obtain ⟨n,h⟩ := f.executes p
    refine ⟨n,fun k => ?_⟩
    rw [f.plus,h,f.on_dark k dl,see _ _ (f.later k _) (f.later k _)]
    cases bit <;> rfl
  intro t rt
  rcases p.cone rt with ⟨ct,go⟩ | live
  · refine ⟨_,.refl,⟨(silence _ ct).trans empty.symm,?_,?_⟩⟩
    · intro t' h
      rcases p.cone (rt.trans h) with ⟨ct',_⟩ | done
      · exact ⟨_,.refl,(silence _ ct').trans empty.symm⟩
      obtain ⟨x,y,rfl,hx,hy⟩ := dl.cone done
      exact ⟨_,by cases bit <;> assumption,see _ _ hx hy⟩
    · intro v h
      cases bit with
      | false => exact ⟨_,go.trans (MultiwayCuts.pair_reach h .refl),see _ _ h .refl⟩
      | true => exact ⟨_,go.trans (MultiwayCuts.pair_reach .refl h),see _ _ .refl h⟩
  · obtain ⟨x,y,rfl,hx,hy⟩ := dl.cone live
    refine ⟨pick bit x y,by cases bit <;> assumption,⟨see _ _ hx hy,?_,?_⟩⟩
    · intro t' h
      obtain ⟨v,w,rfl,hv,hw⟩ := (dl.future hx).cone h
      exact ⟨_,by cases bit <;> assumption,see _ _ (hx.trans hv) (hy.trans hw)⟩
    · intro v h
      cases bit with
      | false => exact ⟨_,MultiwayCuts.pair_reach h .refl,see _ _ (hx.trans h) hy⟩
      | true => exact ⟨_,MultiwayCuts.pair_reach .refl h,see _ _ hx (hy.trans h)⟩

theorem cold_left (m : ¬Dark l) (r) : Cold (l ⋄ r) := by
  rintro _ _ eq
  cases eq
  exact m
theorem cold_via {t u} (p : Step t u) (n : ¬Dark u) : ¬Dark t := fun k => n (k.after p)

theorem force_pair {a b x} (ha : nf a=true) (hb : nf b=true) (hx : nf x=true) :
    Forced (pair a b ⋄ x) ((a ⋄ x) ⋄ (b ⋄ x)) :=
  .more (cold_pair _ _ _) (unique_root ha hb hx) .endAt

theorem force_cell {u x} (hu : nf u=true) (hx : nf x=true) :
    Forced (cellG u ⋄ x) ((cap ⋄ pair u x) ⋄ (x ⋄ pair u x)) :=
  .more (cold_pair _ _ _) (unique_root (by simp) (by simp [hu]) hx)
    (force_pair nf_cap hx (by simp [hu,hx]))

theorem force_feed {g k z} (hg : nf g=true) (hk : nf k=true) (hz : nf z=true) (hh : nf (g ⋄ z)=true) :
    Forced (feed g k ⋄ z) ((k ⋄ (g ⋄ z)) ⋄ (z ⋄ (g ⋄ z))) :=
  .more (cold_pair _ _ _) (unique_root (by simp [hk]) hg hz) (force_pair hk hz hh)

theorem force_maker {u} (hu : nf u=true) :
    let x := s ⋄ u
    let n := cellG u
    Forced (maker ⋄ x) ((n ⋄ n) ⋄ ((x ⋄ n) ⋄ n)) := by
  let x := s ⋄ u
  let n := cellG u
  have hx : nf x=true := by simp [x,hu]
  have hn : nf n=true := by simp [n,hu]
  have hxn : nf (x ⋄ n)=true := by simp [x,hu,hn]
  have z1 : Only (maker ⋄ x) (w1 x ⋄ n) := unique_root (by simp) (by simp) hx
  have z2 : Only (w1 x) (w2 x) := unique_root nf_A (by simp) hx
  have z3 : Only (w2 x) (w3 x) := unique_root nf_s hx hn
  have z4 : Only (w3 x ⋄ n) ((n ⋄ n) ⋄ ((x ⋄ n) ⋄ n)) := unique_root hn hxn hn
  have c2 := cold_via z3.1 (pair_cold _ _)
  have c1 := cold_via z2.1 c2
  exact .more (cold_pair _ _ _) z1 (.more (cold_left c1 n) (z2.left ⟨_,_,_,rfl⟩ hn)
    (.more (cold_left c2 n) (z3.left ⟨_,_,_,rfl⟩ hn) (.more (cold_pair _ _ _) z4 .endAt)))
end Shield
