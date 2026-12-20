import StandardCorollaries
import StandardFairSpec

/-! Any fair history makes enough progress. The proof uses only ordinary
context closure and disjointness. At the root, a contraction is already
a complete round. In its absence, project to the two child histories,
obtain one round in each and commute the disjoint child derivations. The
only reason this combined round could be illegal is an innermost root
redex. In that case both operands are frozen and fairness forces a change. -/
namespace StandardS
open Term
namespace Fair
variable {a b c d l r : Term} {g : Nat → Term}

def HasRound (a b : Term) := ∃ x y, Reach a x ∧ Round x y ∧ Reach y b

theorem decompose (h : Reach (app l r) b) :
    HasRound (app l r) b ∨ ∃ u v, b = app u v ∧ Reach l u ∧ Reach r v := by
  induction h with
  | refl => exact .inr ⟨_,_,rfl,.refl,.refl⟩
  | tail h st ih =>
    rcases ih with ⟨x,y,p,q,z⟩|⟨u,v,rfl,p,q⟩
    · exact .inl ⟨_,_,p,q,z.tail st⟩
    cases st with
    | root => exact .inl ⟨_,_,h,.contract ..,.refl⟩
    | left _ k => exact .inr ⟨_,_,rfl,p.tail k,q⟩
    | right _ k => exact .inr ⟨_,_,rfl,p,q.tail k⟩

theorem stationary (nf : normal a = true) (h : Reach a b) : b = a := by
  induction h with
  | refl => rfl
  | tail _ st ih =>
    rw [Bridge.normal_to] at nf
    exact (Shield.fixed_step nf (Dynamic.step_to (ih ▸ st))).elim

theorem along (h : ∀ i, Reach (g i) (g (i+1))) {i j} (le : i ≤ j) :
    Reach (g i) (g j) := by
  induction le with
  | refl => exact .refl
  | step _ ih => exact ih.trans (h _)

theorem one (t : Term) (z : g 0 = t) (h : ∀ i, Reach (g i) (g (i+1)))
    (fair : AddressFair g) : ∃ n, HasRound t (g n) := by
  induction t generalizing g with
  | s => exact ⟨0,_,_,.refl,.leaf,by rw [z]⟩
  | app l r ih jh =>
    by_contra! never
    have path (i) : Reach (app l r) (g i) := by rw [←z]; exact along h (Nat.zero_le _)
    choose u v eq _ _ using fun i => (decompose (path i)).resolve_left (never i)
    have inc (i) : Reach (u i) (u (i+1)) ∧ Reach (v i) (v (i+1)) := by
      have move := h i
      rw [eq i] at move
      obtain ⟨x,y,e,hx,hy⟩ := (decompose move).resolve_left (by
        rintro ⟨x,y,p,q,k⟩
        rw [←eq i] at p
        exact never _ ⟨_,_,(path i).trans p,q,k⟩)
      obtain ⟨a,b⟩ := Term.app.inj ((eq (i+1)).symm.trans e)
      exact ⟨a.symm ▸ hx,b.symm ▸ hy⟩
    have hu := fun i => (inc i).1
    have hv := fun i => (inc i).2
    have fu : AddressFair u := by
      intro i p a b e na nb red
      obtain ⟨j,le,changed⟩ := fair i (false::p) a b (by rw [eq]; exact e) na nb red
      exact ⟨j,le,by rw [eq j] at changed; exact changed⟩
    have fv : AddressFair v := by
      intro i p a b e na nb red
      obtain ⟨j,le,changed⟩ := fair i (true::p) a b (by rw [eq]; exact e) na nb red
      exact ⟨j,le,by rw [eq j] at changed; exact changed⟩
    obtain ⟨ul,vr⟩ := Term.app.inj ((eq 0).symm.trans z)
    obtain ⟨i,x,x',lx,rx,xu⟩ := ih ul hu fu
    obtain ⟨j,y,y',ry,sy,yv⟩ := jh vr hv fv
    have ux {k} (le : i+j ≤ k) := xu.trans (along hu ((Nat.le_add_right i j).trans le))
    have vy {k} (le : i+j ≤ k) := yv.trans (along hv ((Nat.le_add_left j i).trans le))
    by_cases ok : normal x = true → normal y = true → fire x y = none
    · apply never (i+j)
      rw [eq]
      exact ⟨_,_,Dynamic.pair lx ry,.both ok rx sy,Dynamic.pair (ux le_rfl) (vy le_rfl)⟩
    push Not at ok
    obtain ⟨nx,ny,red⟩ := ok
    have frozen {k} (le : i+j ≤ k) : g k = app x y := by
      rw [eq,stationary nx ((Dynamic.reachable rx).trans (ux le)),
          stationary ny ((Dynamic.reachable sy).trans (vy le))]
    obtain ⟨k,le,changed⟩ := fair (i+j) [] x y (by rw [frozen le_rfl]; rfl) nx ny red
    exact changed (by rw [frozen le]; rfl)

theorem tail {n} (p : Through n a b) (h : Reach b c) : Through n a c := by
  cases p with
  | zero r => exact .zero (r.trans h)
  | next q r s => exact .next q r (s.trans h)

theorem shift (h : AddressFair g) (k) : AddressFair (fun i => g (k+i)) := by
  intro i p x y hit nx ny red
  obtain ⟨j,le,changed⟩ := h (k+i) p x y hit nx ny red
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  exact ⟨i+d,Nat.le_add_right _ _,by simpa only [Nat.add_assoc] using changed⟩

end Fair

theorem fair_progress : FairClaim := by
  intro g h fair n
  induction n with
  | zero => exact ⟨0,fun j le => .zero (Fair.along h le)⟩
  | succ n ih =>
    obtain ⟨i,ok⟩ := ih
    obtain ⟨d,x,y,p,q,r⟩ := Fair.one _ (g:=fun k => g (i+k)) rfl (fun k => h (i+k))
      (Fair.shift fair i)
    exact ⟨i+d,fun j le => .next (Fair.tail (ok i le_rfl) p) q (r.trans (Fair.along h le))⟩

theorem address_fair {read : Term → Option Word} {t : Term} {o : Part Word}
    (rob : Robust read t o) (uni : Uniform read t o) {g : Nat → Term}
    (start : g 0 = t) (h : ∀ i, Reach (g i) (g (i+1))) (fair : AddressFair g) (y : Word) :
    (∃ i, ∀ j ≥ i, read (g j) = some y) ↔ y ∈ o := by
  constructor
  · rintro ⟨i,ok⟩
    exact (rob.1 (g i) _ (by rw [←start]; exact Fair.along h (Nat.zero_le i)) (ok i le_rfl)).1
  · intro hy
    obtain ⟨n,k⟩ := uni y hy
    obtain ⟨i,d⟩ := fair_progress g h fair n
    exact ⟨i,fun j le => k n le_rfl _ (by rw [←start]; exact d j le)⟩

end StandardS
