import ShieldHardness

/-! Passive comparison systems. A fixed wrapper may contain any number of
copies of its input, including none. A regular test sees only a finite orbit.
The separation is on raw prefix strings, with arbitrary computable encoders. -/
namespace Shield.Universal.Copier
open TwoScans TwoScans.Term TwoScans.Automata
open Enumeration

/-- Prefix language, including the requirement that the entire string is
the code of a single term. -/
def coded (L : Term → Prop) (w : List Bool) := ∃ t, code t = w ∧ L t

/-- Every input tree occurs as the left component of a generated edge by
the stage indexed by its prefix length. -/
theorem bounded_diag {Q} (A : Fold Q) (t : Term) :
    (tag A t,tag A t) ∈ stage A (code t).length := by
  induction t with
  | s => exact later A (n := 0) (List.mem_singleton_self _) (Nat.zero_le _)
  | app l r ih jh =>
    simp only [code,List.length_cons,List.length_append]
    have hl := later A ih (Nat.le_add_right (code l).length (code r).length)
    have hr := later A jh (Nat.le_add_left (code r).length (code l).length)
    exact emit A hl hr hl (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- Primitive recursive membership in any regular tree language, without
a promise that the prefix string parses. Only the source state is tested. -/
theorem coded_pr {L : Term → Prop} (h : Regular L) : PrimrecPred (coded L) := by
  classical
  obtain ⟨Q,states,A,f,ok⟩ := h
  let : Fintype Q := Fintype.ofList states.enum states.covers
  let : Primcodable Q := Primcodable.ofEquiv _ (Fintype.equivFin Q)
  have good : PrimrecRel fun (p : Edge Q) (w : List Bool) =>
      p.1.1 = w ∧ f p.1.2 = true := by
    open Primrec in
      exact PrimrecPred.and (Primrec.eq.comp (fst.comp (fst.comp fst)) snd)
        (Primrec.eq.comp ((dom_finite f).comp (snd.comp (fst.comp fst))) (const true))
  refine (good.exists_mem_list.comp ((stage_pr A).comp Primrec.list_length)
    Primrec.id).of_eq ?_
  intro w
  constructor
  · rintro ⟨e,he,eq,flag⟩
    obtain ⟨a,b,rfl,_⟩ := Enumeration.sound A w.length he
    exact ⟨a,eq,(ok a).mp flag⟩
  · rintro ⟨t,rfl,ht⟩
    exact ⟨_,bounded_diag A t,rfl,(ok t).mpr ht⟩

/-- Each state in an orbit has its first occurrence before the number of
states. This quantitative bound does not depend on the wrapping context. -/
theorem first_visit {Q : Type} [Fintype Q] (f : Q → Q) (q : Q) (n : Nat) :
    ∃ k < Fintype.card Q, f^[k] q = f^[n] q := by
  classical
  have ex : ∃ k : Nat, f^[k] q = f^[n] q := ⟨n,rfl⟩
  let k := Nat.find ex
  have hit : f^[k] q = f^[n] q := Nat.find_spec ex
  have sep (i j : Nat) (lt : i < j) (le : j ≤ k) (e : f^[i] q = f^[j] q) : False := by
    have short : f^[k-j+i] q = f^[n] q := by
      rw [Function.iterate_add_apply,e,← Function.iterate_add_apply,Nat.sub_add_cancel le]
      exact hit
    have lb : k ≤ k-j+i := Nat.find_min' ex short
    omega
  have inj : Function.Injective (fun i : Fin (k+1) => f^[i.val] q) := by
    intro i j h
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt|eq|gt
    · exact (sep _ _ lt (by omega) h).elim
    · exact eq
    · exact (sep _ _ gt (by omega) h.symm).elim
  have bound := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin] at bound
  exact ⟨k,bound,hit⟩

inductive Context
  | hole
  | fixed (t : Term)
  | app (l r : Context)

def Context.fill : Context → Term → Term
  | .hole, x => x
  | .fixed t, _ => t
  | .app l r, x => Term.app (l.fill x) (r.fill x)

def Context.act {Q} (A : Fold Q) : Context → Q → Q
  | .hole, q => q
  | .fixed t, _ => A.run t
  | .app l r, q => A.fork (l.act A q) (r.act A q)

theorem Context.once {Q} (C : Context) (A : Fold Q) (t : Term) :
    A.run (C.fill t) = C.act A (A.run t) := by
  induction C with
  | hole | fixed => rfl
  | app _ _ ih jh => simp only [fill,Fold.run,act,ih,jh]

theorem Context.run {Q} (C : Context) (A : Fold Q) (t : Term) (n : Nat) :
    A.run (C.fill^[n] t) = (C.act A)^[n] (A.run t) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',once,ih,Function.iterate_succ_apply']

def orbit (C : Context) (L : Term → Prop) (t : Term) := ∃ n : Nat, L (C.fill^[n] t)

theorem uniform_bound {L : Term → Prop} (h : Regular L) :
    ∃ N : Nat, ∀ C t, orbit C L t ↔ ∃ n < N, L (C.fill^[n] t) := by
  classical
  obtain ⟨Q,states,A,f,ok⟩ := h
  let : Fintype Q := Fintype.ofList states.enum states.covers
  refine ⟨Fintype.card Q,fun C t => ⟨?_,?_⟩⟩
  · rintro ⟨n,hn⟩
    obtain ⟨k,lt,eq⟩ := first_visit (C.act A) (A.run t) n
    exact ⟨k,lt,(ok _).mp (by rw [C.run,eq,← C.run]; exact (ok _).mpr hn)⟩
  · rintro ⟨n,_,hn⟩
    exact ⟨n,hn⟩

theorem orbit_regular (C : Context) {L : Term → Prop} (h : Regular L) :
    Regular (orbit C L) := by
  classical
  obtain ⟨N,bound⟩ := uniform_bound h
  obtain ⟨Q,states,A,f,ok⟩ := h
  refine ⟨Q,states,A,(fun q => decide (∃ n < N, f ((C.act A)^[n] q) = true)),?_⟩
  intro t
  simp only [bound C t,← ok,C.run,decide_eq_true_eq]

/-- Even arbitrary computable preprocessing cannot reduce a SimpleHard
S reachability problem to passive detection on copies. -/
theorem no_wrapper {L D : Term → Prop} (h : SimpleHard L) (C : Context)
    (reg : Regular D) : ¬ (problem L ≤₀ coded (orbit C D)) :=
  fun reduction => undecidable h (ComputablePred.computable_of_manyOneReducible
    reduction (coded_pr (orbit_regular C reg)).computablePred)

/-- The same obstruction applies if the reduction need only be correct on
valid codes. Invalid inputs are sent to the empty word, which cannot parse. -/
theorem no_valid_reduction {L D : Term → Prop} (h : SimpleHard L)
    (reg : Regular D) (g : List Bool → List Bool) (hg : Computable g) :
    ¬ ∀ t, problem L (code t) ↔ coded D (g (code t)) := by
  classical
  intro valid
  have allTerms : Regular (fun _ => True) :=
    ⟨Unit,inferInstance,⟨(),fun _ _ => ()⟩,fun _ => true,fun _ => by simp⟩
  let check := coded (fun _ => True)
  have hc : PrimrecPred check := coded_pr allTerms
  have redirect := Computable.cond hc.decide.to_comp hg (Computable.const ([] : List Bool))
  apply undecidable h
  refine ComputablePred.computable_of_manyOneReducible ⟨_,redirect,?_⟩
    (coded_pr reg).computablePred
  intro w
  by_cases hw : check w
  · simp only [hw,decide_true,Bool.cond_true]
    obtain ⟨t,rfl,_⟩ := hw
    exact valid t
  · simp only [hw,decide_false,Bool.cond_false]
    constructor
    · rintro ⟨t,_,e,_⟩
      exact (hw ⟨t,e,trivial⟩).elim
    · rintro ⟨t,e,_⟩
      cases t <;> simp [code] at e

/-! Independent splitting allows each occurrence of S to be replaced by
S S, at any selected leaf. The seed can already be an arbitrary tree. -/
inductive Split : Term → Term → Prop
  | leaf : Split s (app s s)
  | left {a b} (r : Term) : Split a b → Split (app a r) (app b r)
  | right {a b} (l : Term) : Split a b → Split (app l a) (app l b)

abbrev Expands := Relation.ReflTransGen Split

theorem expand_pair {a b c d} (ab : Expands a b) (cd : Expands c d) :
    Expands (app a c) (app b d) :=
  (ab.lift (fun t => app t c) (fun _ _ p => Split.left c p)).trans
    (cd.lift (fun t => app b t) (fun _ _ p => Split.right b p))

theorem expand_leaf (t : Term) : Expands s t := by
  induction t with
  | s => exact .refl
  | app _ _ ih jh => exact (Relation.ReflTransGen.single Split.leaf).trans (expand_pair ih jh)

theorem expand_app {l r u : Term} :
    Expands (app l r) u ↔ ∃ x y, Expands l x ∧ Expands r y ∧ u = app x y := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨l,r,.refl,.refl,rfl⟩
    | tail _ step ih =>
      obtain ⟨x,y,hx,hy,rfl⟩ := ih
      cases step with
      | left _ k => exact ⟨_,y,hx.tail k,hy,rfl⟩
      | right _ k => exact ⟨x,_,hx,hy.tail k,rfl⟩
  · rintro ⟨x,y,hx,hy,rfl⟩
    exact expand_pair hx hy

section
variable {Q : Type} [FinStates Q] [DecidableEq Q] (A : Fold Q)

def combine (l r : Q → Bool) (x : Q) : Bool :=
  FinStates.enum.any fun a => l a && FinStates.enum.any fun b => r b && decide (A.fork a b = x)

theorem combine_iff (l r : Q → Bool) (x : Q) :
    combine A l r x = true ↔ ∃ a b, l a = true ∧ r b = true ∧ A.fork a b = x := by
  simp only [combine,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨a,_,ha,b,_,hb,e⟩
    exact ⟨a,b,ha,hb,e⟩
  · rintro ⟨a,b,ha,hb,e⟩
    exact ⟨a,FinStates.covers _,ha,b,FinStates.covers _,hb,e⟩

/-- All states of trees of height at most n. -/
def layer : Nat → Q → Bool
  | 0 => fun x => decide (A.leaf = x)
  | n+1 => fun x => layer n x || combine A (layer n) (layer n) x

theorem layer_sound (n : Nat) (x : Q) (hx : layer A n x = true) : ∃ t, A.run t = x := by
  induction n generalizing x with
  | zero => exact ⟨s,of_decide_eq_true hx⟩
  | succ n ih =>
    rw [layer,Bool.or_eq_true,combine_iff] at hx
    rcases hx with hx|⟨a,b,ha,hb,rfl⟩
    · exact ih x hx
    · obtain ⟨l,rfl⟩ := ih a ha
      obtain ⟨r,rfl⟩ := ih b hb
      exact ⟨app l r,rfl⟩

theorem layer_inc (n : Nat) (x : Q) (hx : layer A n x = true) : layer A (n+1) x = true := by
  rw [layer,Bool.or_eq_true]
  exact Or.inl hx

theorem layer_base (n : Nat) : layer A n A.leaf = true := by
  induction n with
  | zero => simp [layer]
  | succ n ih => exact layer_inc A n _ ih

variable [Fintype Q]

theorem layer_stable : ∃ n < Fintype.card Q, layer A n = layer A (n+1) := by
  by_contra absent
  let S (n : Nat) := Finset.univ.filter fun q => layer A n q = true
  have mem (q : Q) (n : Nat) : q ∈ S n ↔ layer A n q = true := by simp [S]
  have grows (n : Nat) (lt : n < Fintype.card Q) : S n ⊂ S (n+1) := by
    refine ⟨fun q hq => (mem q _).mpr (layer_inc A n q ((mem q _).mp hq)),?_⟩
    intro back
    apply absent
    refine ⟨n,lt,funext fun q => Bool.eq_iff_iff.mpr ⟨layer_inc A n q,?_⟩⟩
    exact fun h => (mem q _).mp (back ((mem q _).mpr h))
  have count (n : Nat) (le : n ≤ Fintype.card Q) : n < (S n).card := by
    induction n with
    | zero => exact Finset.card_pos.mpr ⟨A.leaf,(mem _ _).mpr (layer_base A _)⟩
    | succ n ih =>
      have lt := Finset.card_lt_card (grows n le)
      have := ih (by omega)
      omega
  exact Nat.not_lt_of_le (Finset.card_le_univ _) (count _ (Nat.le_refl _))

theorem layer_complete (t : Term) : layer A (Fintype.card Q) (A.run t) = true := by
  obtain ⟨n,lt,e⟩ := layer_stable A
  have hit : layer A n (A.run t) = true := by
    induction t with
    | s => exact layer_base A _
    | app l r ih jh =>
      rw [e,layer,Bool.or_eq_true,combine_iff]
      exact Or.inr ⟨_,_,ih,jh,rfl⟩
  have le : n ≤ Fintype.card Q := lt.le
  exact (show ∀ m, n ≤ m → layer A m (A.run t) = true from by
    intro m hm
    induction hm with
    | refl => exact hit
    | step _ ih => exact layer_inc A _ _ ih) _ le

/-- A powerset automaton on the original seed. -/
def subsets : Fold (Q → Bool) := ⟨layer A (Fintype.card Q),combine A⟩

theorem subsets_exact (t : Term) (q : Q) :
    (subsets A).run t q = true ↔ ∃ u, Expands t u ∧ A.run u = q := by
  induction t generalizing q with
  | s =>
    constructor
    · intro h
      obtain ⟨u,hu⟩ := layer_sound A (Fintype.card Q) q h
      exact ⟨u,expand_leaf u,hu⟩
    · rintro ⟨u,_,rfl⟩
      exact layer_complete A u
  | app l r ih jh =>
    change combine A ((subsets A).run l) ((subsets A).run r) q = true ↔ _
    rw [combine_iff]
    constructor
    · rintro ⟨a,b,ha,hb,rfl⟩
      obtain ⟨x,hx,rfl⟩ := (ih a).mp ha
      obtain ⟨y,hy,rfl⟩ := (jh b).mp hb
      exact ⟨app x y,expand_pair hx hy,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨x,y,hx,hy,rfl⟩ := expand_app.mp hu
      exact ⟨_,_,(ih _).mpr ⟨x,hx,rfl⟩,(jh _).mpr ⟨y,hy,rfl⟩,rfl⟩

end

def splitTarget (D : Term → Prop) (t : Term) := ∃ u, Expands t u ∧ D u

theorem splitting_regular {D : Term → Prop} (h : Regular D) : Regular (splitTarget D) := by
  classical
  obtain ⟨Q,states,A,f,ok⟩ := h
  let : Fintype Q := Fintype.ofList states.enum states.covers
  refine ⟨Q → Bool,inferInstance,subsets A,
    (fun s => FinStates.enum.any (fun q => s q && f q)),?_⟩
  intro t
  simp only [List.any_eq_true,Bool.and_eq_true,subsets_exact]
  constructor
  · rintro ⟨q,_,⟨u,hu,rfl⟩,flag⟩
    exact ⟨u,hu,(ok u).mp flag⟩
  · rintro ⟨u,hu,d⟩
    exact ⟨A.run u,FinStates.covers _,⟨u,hu,rfl⟩,(ok u).mpr d⟩

theorem no_splitting {L D : Term → Prop} (h : SimpleHard L)
    (reg : Regular D) : ¬ (problem L ≤₀ coded (splitTarget D)) :=
  fun reduction => undecidable h (ComputablePred.computable_of_manyOneReducible
    reduction (coded_pr (splitting_regular reg)).computablePred)

/-- One regular S target separates unrestricted S reachability from both
comparison systems, for every regular comparison target and every
computable many-one translation of the input strings. -/
theorem separation :
    ∃ L, Regular L ∧ REPred (problem L) ∧ SimpleHard L ∧
      ∀ D, Regular D →
        (∀ C, ¬ (problem L ≤₀ coded (orbit C D))) ∧
        ¬ (problem L ≤₀ coded (splitTarget D)) := by
  obtain ⟨L,h,k⟩ := one_fixed_target
  exact ⟨L,h,regular_re h,k,fun _ d => ⟨fun C => no_wrapper k C d,no_splitting k d⟩⟩


end Shield.Universal.Copier
