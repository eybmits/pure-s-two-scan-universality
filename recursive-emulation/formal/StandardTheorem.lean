import StandardConverse
import StandardReader

namespace StandardS
open Bridge

theorem Robust.graph {read : Term → Option Word} {t out} (h : Robust read t out) :
    Graph read t out := by
  intro y
  constructor
  · rintro ⟨n,k⟩
    have r : Reach t (inner^[n] t) := by
      clear k
      induction n with
      | zero => exact .refl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (legitimate (.inl inner_maximal) _)
    exact (h.1 _ _ r k).1
  · intro hy
    obtain ⟨n,ok⟩ := h.2.1 _ hy _ (.inl inner_maximal)
    exact ⟨n,ok n le_rfl⟩

namespace Bridge
variable {I Q : Type} {q i : Nat} (e : Q ≃ Fin q) (j : I ≃ Fin i)

theorem robust {m : Live.Reader.Machine I Q} {E : Word → Word → T}
    (h : Live.Reader.Solves m E) (f : Word →. Word) (hf : Partrec f) :
    ∃ p, ∀ x : Word, Robust (convert e j m).read (fromT (E p x.reverse)) (f x) := by
  obtain ⟨p,hp⟩ := h.2.2.2.2 (fun x => f x.reverse) (hf.comp Primrec.list_reverse.to_comp)
  refine ⟨p,fun x => ?_⟩
  have act := hp x.reverse
  simp only [List.reverse_reverse] at act
  let t := fromT (E p x.reverse)
  have seed : toT t = E p x.reverse := to_from _
  have fair (y) (hy : y ∈ f x) (g : Nat → Term) (z : g 0 = t)
      (step : ∀ i, Reach (g i) (g (i+1)))
      (catchup : ∀ a, ∃ b ≥ a, Reach (develop (g a)) (g b)) :
      ∃ n, ∀ k ≥ n, (convert e j m).read (g k) = some y := by
    have move : Shield.DevelopmentFair (fun a => toT (g a)) := by
      intro a
      obtain ⟨b,hb,path⟩ := catchup a
      exact ⟨b,hb,by rw [←develop_to]; exact reach_to path⟩
    obtain ⟨n,ok⟩ := ((act y).2.2.2 _ (by rw [z,seed]) (fun a => reach_to (step a)) move).mpr hy
    exact ⟨n,fun k le => (read_eq ..).trans (ok k le)⟩
  refine ⟨?_,?_,fair⟩
  · intro u y ru out
    have r : R (E p x.reverse) (toT u) := by rw [←seed]; exact reach_to ru
    rw [read_eq] at out
    exact ⟨(act y).1.mp ⟨_,r,out⟩,
      fun v rv => (read_eq ..).trans ((act y).2.1 _ _ r (reach_to rv) out)⟩
  · intro y hy r ok
    rcases ok with hm|rfl
    · obtain ⟨n,good⟩ := ((act y).2.2.1 (sweep hm)).mpr hy
      refine ⟨n,fun k le => ?_⟩
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le le
      rw [read_eq,←sweep_eq hm,to_from]
      exact good a
    refine fair _ hy (fun k => develop^[k] t) rfl ?_ ?_
    · intro k
      rw [Function.iterate_succ_apply']
      exact legitimate (.inr rfl) _
    · exact fun k => ⟨k+1,Nat.le_succ _,by rw [Function.iterate_succ_apply']⟩

end Bridge

/-- One reader and one input dictionary. Only the constant suffix depends
on the partial function. No reduction strategy takes the program as advice. -/
def Claim : Prop :=
  Maximal inner ∧ Maximal outer ∧ (∀ r, Maximal r ∨ r = develop → ∀ t, Reach t (r t)) ∧
  ∃ (q i : Nat) (m : Reader q i) (a : Word) (d : Bool → Word),
    Regular (fun t => (m.read t).isSome = true) ∧
    (∀ n (δ : Fin n → Bool → Fin n) (b : Fin n) (A : Fin n → Bool),
      Regular (fun t => ∃ y, m.read t = some y ∧ A (y.foldl δ b) = true)) ∧
    ∀ f : Word →. Word, Partrec f ↔ ∃ b : Word, ∀ x : Word,
      ∃ t, code t = a ++ x.flatMap d ++ b ∧ Graph m.read t (f x) ∧ Robust m.read t (f x)

theorem main : Claim := by
  obtain ⟨P,fp,dp,st,M,I,Q,fi,fq,m,_,ok⟩ := Live.Reader.main
  let _ := fp
  let _ := dp
  let _ := st
  obtain ⟨a,d,lay⟩ := LiveRegularTarget.layout M
  obtain ⟨q,⟨e⟩⟩ := finite fq
  obtain ⟨i,⟨j⟩⟩ := finite fi
  refine ⟨inner_maximal,outer_maximal,fun _ => legitimate,
    q,i,convert e j m,a,d,?_,?_,fun f => ⟨?_,?_⟩⟩
  · exact regular_read e j m (A:=fun u => u.isSome = true) ok.2.2.1
  · intro n δ b A
    exact regular_read e j m (A:=fun u => ∃ y, u = some y ∧ A (y.foldl δ b) = true)
      (ok.2.2.2.1 (Fin n) δ b A)
  · intro hf
    obtain ⟨p,hp⟩ := robust e j ok f hf
    obtain ⟨b,hb⟩ := lay p
    refine ⟨b,fun x => ⟨_,?_,(hp x).graph,hp x⟩⟩
    rw [← code_to,to_from,hb,List.reverse_reverse]
  · rintro ⟨b,hb⟩
    refine Executable.converse (convert e j m) (Executable.blocks a b d) (fun x => ?_)
    obtain ⟨t,c,g,_⟩ := hb x
    exact ⟨t,c,g⟩

end StandardS
