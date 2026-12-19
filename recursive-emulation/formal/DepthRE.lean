import DepthStages

/-! Effective enumeration. All variables of finite type are treated by
finite lookup. The words being joined or compared are unbounded. -/
namespace DepthS.Generation
open TwoScans TwoScans.Term TwoScans.Automata TwoScans.Frames
open DirectReader (normalFold normalFold_run)
open Shield.Universal (code code_inj)
open Shield.Universal.Enumeration (Entry tag join)
local infixl:70 " ⋄ " => Term.app

variable {Q : Type} {N : Nat}

open Primrec
variable [Primcodable Q] [Fintype Q] (A : Fold Q)

omit [Fintype Q] in
theorem offer_pr {X : Type} [Primcodable X] {b : X → Bool} {v : X → Edge N Q}
    (hb : Primrec b) (hv : Primrec v) : Primrec fun x => offer (b x) (v x) :=
  Primrec.ite (Primrec.eq.comp hb (const true)) (list_cons.comp hv (const [])) (const [])

theorem lift_pr (s : Bool) {X : Type} [Primcodable X] {d : X → Phase N}
    {k : X → Option (Phase N)} {b : X → Bool} (hd : Primrec d) (hk : Primrec k) (hb : Primrec b) :
    Primrec fun x => liftOK s (d x) (k x) (b x) :=
  (dom_finite (fun a : Phase N × Option (Phase N) × Bool => liftOK s a.1 a.2.1 a.2.2)).comp
    (pair hd (pair hk hb))

theorem next_pr {X : Type} [Primcodable X] {p q r : X → Edge N Q} {d : X → Phase N}
    (hp : Primrec p) (hq : Primrec q) (hr : Primrec r) (hd : Primrec d) :
    Primrec fun x => next A (d x) (p x) (q x) (r x) := by
  have x := fst.comp (snd.comp hp)
  have y := fst.comp (snd.comp hq)
  have z := fst.comp (snd.comp hr)
  have nb : Primrec (good (Q:=Q)) := snd.comp (snd.comp snd)
  have ap : Primrec₂ (combine A) := Shield.Universal.Enumeration.join_pr (fold A)
  have u := ap.comp x y
  have sd := (dom_finite (@some (Phase N))).comp hd
  have nk := const (α:=X) (none : Option (Phase N))
  have base := list_cons.comp hp (list_cons.comp (pair nk (pair u u)) (const []))
  have ok := Primrec.and.comp (Primrec.and.comp (nb.comp x) (nb.comp y)) (nb.comp z)
  have root := offer_pr ok (pair sd (pair
    (ap.comp (ap.comp (ap.comp (const (node A s)) x) y) z)
    (ap.comp (ap.comp x z) (ap.comp y z))))
  have keepL := offer_pr (lift_pr false hd (fst.comp hp) (nb.comp y))
    (pair sd (pair u (ap.comp (snd.comp (snd.comp hp)) y)))
  have keepR := offer_pr (lift_pr true hd (fst.comp hq) (nb.comp x))
    (pair sd (pair u (ap.comp x (snd.comp (snd.comp hq)))))
  have judge : Primrec₂ (atZero (N:=N)) := dom_finite _
  have ok' := Primrec.and.comp (judge.comp (fst.comp hp) (fst.comp hq))
    (Primrec.eq.comp (fst.comp (snd.comp (snd.comp hp))) (fst.comp y)).decide
  have tail := offer_pr ok' (pair nk (pair x (snd.comp (snd.comp hq))))
  exact list_append.comp (list_append.comp (list_append.comp (list_append.comp base root)
    keepL) keepR) tail

theorem grow_pr : Primrec (grow (N:=N) A) := by
  unfold grow
  apply list_flatMap Primrec.id
  unfold Primrec₂
  apply list_flatMap fst
  unfold Primrec₂
  apply list_flatMap (fst.comp fst)
  unfold Primrec₂
  apply list_flatMap (const (List.finRange (period N)))
  unfold Primrec₂
  exact next_pr A (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst))
    (snd.comp fst) snd

theorem stage_pr (N : Nat) : Primrec (stage N A) :=
  nat_rec₁ _ (to₂ ((grow_pr A).comp snd))

theorem test_pr (N : Nat) (f : Q → Bool) : PrimrecRel fun (w : Word) (n : Nat) =>
    ∃ p ∈ stage N A n, p.1=none ∧ p.2.1.1=w ∧ f p.2.2.2.1=true := by
  have h : PrimrecRel fun (p : Edge N Q) (w : Word) =>
      p.1=none ∧ p.2.1.1=w ∧ f p.2.2.2.1=true :=
    PrimrecPred.and (Primrec.eq.comp (fst.comp fst) (const none))
      (PrimrecPred.and (Primrec.eq.comp (fst.comp (fst.comp (snd.comp fst))) snd)
      (Primrec.eq.comp ((dom_finite f).comp (fst.comp (snd.comp (snd.comp (snd.comp fst))))) (const true)))
  exact h.exists_mem_list.comp ((stage_pr A N).comp snd) fst

end DepthS.Generation

namespace DepthS
open TwoScans TwoScans.Automata
open Shield.Universal (code re_exist)
open Generation

def problem (N : Nat) (L : Term → Prop) (w : Word) :=
  ∃ t, code t=w ∧ ∃ j, L (run N 0 j t)

theorem regular_re (N : Nat) {L : Term → Prop} (h : Regular L) : REPred (problem N L) := by
  classical
  obtain ⟨Q,states,A,f,ok⟩ := h
  let : Fintype Q := Fintype.ofList states.enum states.covers
  let : Primcodable Q := Primcodable.ofEquiv _ (Fintype.equivFin Q)
  refine (re_exist (test_pr A N f)).of_eq ?_
  intro w
  constructor
  · rintro ⟨n,e,he,k,eq,flag⟩
    obtain ⟨d,a,b,rfl,r⟩ := sound A n he
    change d=none at k
    subst d
    obtain ⟨j,rfl⟩ := r
    refine ⟨a,eq,j,(ok _).mp ?_⟩
    simpa [line,node,Shield.Universal.Enumeration.tag,fold,Fold.zip_run] using flag
  · rintro ⟨t,eq,j,yes⟩
    obtain ⟨n,he⟩ := complete A N t j
    refine ⟨n,_,he,rfl,eq,?_⟩
    simpa [line,node,Shield.Universal.Enumeration.tag,fold,Fold.zip_run] using (ok _).mpr yes

end DepthS
