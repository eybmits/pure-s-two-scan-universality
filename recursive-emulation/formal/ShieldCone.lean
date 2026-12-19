import ShieldStep
namespace Shield
open TwoScans TwoScans.Term TwoScans.Frames DirectS
open MultiwayObstruction (Reach)
open DirectMemory MultiwayFork
local infixl:70 " ⋄ " => Term.app
open MultiwayProduct (SetOfWords History)
open DirectMemory.Compiled (Key marker resultTag directory address)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
open MultiwayPermissions (rootAnd empty_node left_node right_node)

@[ext] structure Obs where
  now : SetOfWords
  data : History → Option Term
  later : Set SetOfWords

def obs (F : Read) (t : Term) : Obs :=
  ⟨(F t).words, (F t).record, {I | ∃ u, Reach t u ∧ (F u).words = I}⟩
def Obs.idle : Obs := ⟨∅,fun _ => none,{∅}⟩
def plus (ctx : Term) (o : Obs) : Obs := ⟨insert [] o.now,recordAt ctx o.data,{I | ∃ J ∈ o.later, insert [] J = I}⟩
def both (l r : Obs) : Obs := ⟨joinSet l.now r.now,combine l.data r.data,
  {I | ∃ X ∈ l.later, ∃ Y ∈ r.later, joinSet X Y = I}⟩

theorem MatchAt.eq {F G : Read} {t u} (p : MatchAt F G t u) : obs F t = obs G u := by
  apply Obs.ext (congrArg Snapshot.words p.now) (congrArg Snapshot.record p.now)
  ext I
  constructor
  · rintro ⟨v,h,rfl⟩
    obtain ⟨_,r,e⟩ := p.forth _ h
    exact ⟨_,r,congrArg Snapshot.words e.symm⟩
  · rintro ⟨v,h,rfl⟩
    obtain ⟨_,r,e⟩ := p.back _ h
    exact ⟨_,r,congrArg Snapshot.words e⟩

theorem hideOne {a b} {F : Read} (p : Only a b) (same : F a = F b) : obs F a = obs F b := by
  apply MatchAt.eq
  refine ⟨same,?_,fun u h => ⟨u,(Relation.ReflTransGen.single p.1).trans h,rfl⟩⟩
  intro t r
  rcases p.cases' r with rfl | h
  · exact ⟨_,.refl,same⟩
  · exact ⟨_,h,rfl⟩

theorem forkObs (tags : Tags Q Γ) (k : Key Q Γ) {l r : Term} (d : Dark l) :
    obs (read tags ([],.fork k)) (l ⋄ r) =
    both (obs (read tags (branch tags k)) l) (obs (read tags (branch tags k)) r) := by
  have f := seeFork tags k (r:=r) d
  apply Obs.ext (congrArg Snapshot.words f) (congrArg Snapshot.record f)
  ext I
  constructor
  · rintro ⟨t,h,rfl⟩
    obtain ⟨x,y,rfl,hx,hy⟩ := d.cone h
    exact ⟨_,⟨_,hx,rfl⟩,_,⟨_,hy,rfl⟩,congrArg Snapshot.words (seeFork tags k (r:=y) (d.future hx)).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_,MultiwayCuts.pair_reach hx hy,congrArg Snapshot.words (seeFork tags k (r:=y) (d.future hx))⟩

theorem plusObs (e : Book Q Γ) (h : Heap Q Γ) {l r : Term} (hl : Reach (cap ⋄ e.ctx h) l) :
    obs (read e.tags cp) (l ⋄ r) = plus (e.ctx h) (obs (read e.tags (goKey (Book.key h))) r) := by
  have d := (hot_cap _).future hl
  have f := seeKey e.tags (r:=r) d (e.key_read h hl)
  rw [old_stable (e.nc h) hl] at f
  apply Obs.ext (congrArg Snapshot.words f) (congrArg Snapshot.record f)
  ext I
  constructor
  · rintro ⟨t,p,rfl⟩
    obtain ⟨x,y,rfl,hx,hy⟩ := d.cone p
    exact ⟨_,⟨_,hy,rfl⟩,congrArg Snapshot.words (seeKey e.tags (r:=y) (d.future hx) (e.key_read h (hl.trans hx))).symm⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_,MultiwayCuts.pair_reach (Relation.ReflTransGen.refl : Reach l l) hy,
      congrArg Snapshot.words (seeKey e.tags (r:=y) d (e.key_read h hl))⟩

variable (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ)

inductive Seen : Option (Tape Q Γ) → Obs → Prop
  | dead : Seen none Obs.idle
  | alive {h : Heap Q Γ} {x : Tape Q Γ} {t : Term} : h.Represents x →
      Reach (node tags δ blank h) t → Seen (some x) (obs (read tags cp) t)

theorem armSeen {h : Heap Q Γ} {x : Tape Q Γ} (rep : h.Represents x) (b : Bool)
    {t} (r : Reach (arm tags δ blank h b) t) :
    Seen tags δ blank (Heap.tapeStep (δ b) blank x) (obs (look tags h) t) := by
  have rel := Heap.machine_step_correct (δ b) blank rep
  cases mv : Heap.machineStep (δ b) blank h <;> rw [mv] at rel <;>
    cases src : Heap.tapeStep (δ b) blank x <;> rw [src] at rel
  · have zero {t} (a : Reach (arm tags δ blank h b) t) := disabled tags δ blank h b mv a
    have eq : obs (look tags h) t = Obs.idle := by
      apply Obs.ext (congrArg Snapshot.words (zero r)) (congrArg Snapshot.record (zero r))
      ext I
      constructor
      · rintro ⟨u,p,rfl⟩
        exact Set.mem_singleton_iff.mpr (congrArg Snapshot.words (zero (r.trans p)))
      · intro k
        have eq : I = ∅ := k
        exact ⟨_,.refl,(congrArg Snapshot.words (zero r)).trans eq.symm⟩
    rw [eq]; exact .dead
  · contradiction
  · contradiction
  · obtain ⟨u,ru,w⟩ := (enabled tags δ blank h _ b rep.2.1 mv).visit _ r
    rw [w.eq]
    exact .alive rel ru

theorem forkSeen {h : Heap Q Γ} {x : Tape Q Γ} (rep : h.Represents x)
    {t} (r : Reach ((book tags δ blank).tab ⋄ (book tags δ blank).arg h) t) :
    ∃ l r, Seen tags δ blank (Heap.tapeStep (δ false) blank x) l ∧
      Seen tags δ blank (Heap.tapeStep (δ true) blank x) r ∧
      obs (read tags ([],.fork (Book.key h))) t = both l r := by
  let e := book tags δ blank
  let F := read tags ([],.fork (Book.key h))
  have p := unique_root (dir_nf tags δ blank false) (dir_nf tags δ blank true) (e.na h)
  have dark : Dark (arm tags δ blank h false) := dir_hot tags δ blank false _
  rcases p.cases' r with rfl | done
  · have same : F (e.tab ⋄ e.arg h) = F (arm tags δ blank h false ⋄ arm tags δ blank h true) := by
      have q := quiet tags ([],.fork (Book.key h)) _ (cold_left (cool e.normal) (e.arg h))
      refine q.trans ?_
      unfold F
      rw [seeFork tags _ dark]
      change ∅ = merge (look tags h (arm tags δ blank h false)) (look tags h (arm tags δ blank h true))
      simp [arm_blank,merge_empty]
    exact ⟨_,_,armSeen tags δ blank rep false .refl,armSeen tags δ blank rep true .refl,
      (hideOne p same).trans (forkObs tags _ dark)⟩
  · obtain ⟨l,r,rfl,h1,h2⟩ := dark.cone done
    exact ⟨_,_,armSeen tags δ blank rep false h1,armSeen tags δ blank rep true h2,
      forkObs tags _ (dark.future h1)⟩

/-- Decomposition at every reachable snapshot, with precisely the possible
future observations of each side. -/
theorem decompose {x : Tape Q Γ} {o : Obs} (v : Seen tags δ blank (some x) o) :
    (o.now = ∅ ∧ {[]} ∈ o.later) ∨
    ∃ l r, ∃ h : Heap Q Γ, h.Represents x ∧ Seen tags δ blank (Heap.tapeStep (δ false) blank x) l ∧
      Seen tags δ blank (Heap.tapeStep (δ true) blank x) r ∧ o = plus ((book tags δ blank).ctx h) (both l r) := by
  cases v with
  | @alive h _ t rep rt =>
    let e := book tags δ blank
    have p := e.launch h
    have w := e.seek h rep.2.1
    rcases p.cone rt with ⟨ct,new⟩ | live
    · refine .inl ⟨congrArg Snapshot.words (quiet tags cp t ct),_,new,?_⟩
      have out := seeKey e.tags (r:=e.next h) (hot_cap _) (e.key_read h .refl)
      rw [w.src] at out
      exact congrArg Snapshot.words out
    · obtain ⟨l,r,rfl,hl,hr⟩ := (hot_cap _).cone live
      obtain ⟨u,hu,eq⟩ := w.visit _ hr
      obtain ⟨a,b,ha,hb,hbth⟩ := forkSeen tags δ blank rep hu
      exact .inr ⟨a,b,h,rep,ha,hb,(plusObs e h hl).trans (congrArg (plus (e.ctx h)) (eq.eq.trans hbth))⟩
end Shield
