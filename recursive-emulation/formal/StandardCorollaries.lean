import StandardDynamic

/-! Compile the output reversal into the simulated function. This removes
the last reversal even on nonpalindromic output. The reader emits the
actual answer in path order, with at most one bit per edge. -/
namespace StandardS
variable {q i : Nat} (m : Reader q i)

theorem emit_iff (t : Term) (y : Word) :
    m.emit t = some y ↔ m.read t = some y.reverse := by
  rw [Reader.read,Option.map_eq_some_iff,Reader.emit]
  refine ⟨fun h => ⟨_,h,rfl⟩,?_⟩
  rintro ⟨u,h,same⟩
  rwa [←List.reverse_inj.mp same]

theorem rev_mem {y : Word} {o : Part Word} :
    y.reverse ∈ o.map List.reverse ↔ y ∈ o := by
  rw [Part.mem_map_iff]
  refine ⟨?_,fun h => ⟨_,h,rfl⟩⟩
  rintro ⟨z,h,e⟩
  rwa [←List.reverse_inj.mp e]

theorem rev_pr {f : Word →. Word} (h : Partrec f) :
    Partrec (fun x => (f x).map List.reverse) :=
  h.map (Primrec.list_reverse.comp Primrec.snd).to_comp.to₂

theorem emit_converse {f : Word →. Word} {a b d}
    (h : ∀ x : Word, ∃ t, code t = a ++ x.flatMap d ++ b ∧ Graph m.emit t (f x)) :
    Partrec f := by
  have pr : Partrec (fun x => (f x).map List.reverse) := by
    refine Executable.converse m (Executable.blocks a b d) (fun x => ?_)
    obtain ⟨t,c,g⟩ := h x
    refine ⟨t,c,fun w => ?_⟩
    obtain ⟨y,rfl⟩ : ∃ y : Word, w = y.reverse := ⟨w.reverse,(List.reverse_reverse _).symm⟩
    simp only [←emit_iff,rev_mem,g y]
  exact (rev_pr pr).of_eq (fun _ => by
    rw [Part.map_map,Function.comp_def,Part.map_id' (fun x => List.reverse_reverse x)])

theorem emit_correct {t : Term} {o : Part Word}
    (h : Robust m.read t (o.map List.reverse)) (u : Uniform m.read t (o.map List.reverse)) :
    Robust m.emit t o ∧ Uniform m.emit t o := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro u y r e
    obtain ⟨ok,k⟩ := h.1 _ _ r ((emit_iff m _ _).mp e)
    exact ⟨rev_mem.mp ok,fun v p => (emit_iff m _ _).mpr (k _ p)⟩
  · intro y hy r hr
    simpa only [←emit_iff] using h.2.1 _ (rev_mem.mpr hy) r hr
  · intro y hy g z step fair
    simpa only [←emit_iff] using h.2.2 _ (rev_mem.mpr hy) g z step fair
  · intro y hy
    simpa only [←emit_iff] using u _ (rev_mem.mpr hy)

theorem emit_regular (h : RegularTests m.read) : RegularTests m.emit := by
  intro n δ b A
  let e := Fintype.equivFin (Fin n → Fin n)
  let step := fun z (d : Bool) => e (fun x => e.symm z (δ x d))
  have scan (w : Word) (g : Fin n → Fin n) :
      e.symm (w.foldl step (e g)) b = g (w.reverse.foldl δ b) := by
    induction w generalizing g with
    | nil => simp
    | cons d w ih =>
      rw [List.foldl_cons,show step (e g) d = e (fun x => g (δ x d)) by simp [step],ih]
      simp [List.foldl_append]
  obtain ⟨k,s,accept,ok⟩ := h _ step (e id) (fun z => A (e.symm z b))
  refine ⟨k,s,accept,fun t => ?_⟩
  rw [ok]
  constructor
  · rintro ⟨w,hit,done⟩
    refine ⟨w.reverse,(emit_iff m _ _).mpr (by simpa using hit),?_⟩
    simpa only [scan,id] using done
  · rintro ⟨y,hit,done⟩
    exact ⟨y.reverse,(emit_iff m _ _).mp hit,by simpa only [scan,id,List.reverse_reverse] using done⟩

theorem streaming :
    ∃ (q i : Nat) (m : Reader q i) (a : Word) (d : Bool → Word),
      Regular (fun t => (m.emit t).isSome = true) ∧ RegularTests m.emit ∧
      ∀ f : Word →. Word, Partrec f ↔ ∃ b : Word, ∀ x : Word,
      ∃ t, code t = a ++ x.flatMap d ++ b ∧ Graph m.emit t (f x) ∧
        Robust m.emit t (f x) ∧ Uniform m.emit t (f x) := by
  obtain ⟨_,_,_,q,i,m,a,d,dom,inv,works⟩ := dynamic
  refine ⟨q,i,m,a,d,?_,emit_regular m inv,fun f => ⟨?_,?_⟩⟩
  · simpa only [Reader.read,Option.isSome_map,Reader.emit] using dom
  · intro hf
    obtain ⟨b,hb⟩ := (works _).mp (rev_pr hf)
    refine ⟨b,fun x => ?_⟩
    obtain ⟨t,c,_,rob,uni⟩ := hb x
    obtain ⟨r,u⟩ := emit_correct m rob uni
    exact ⟨t,c,r.graph,r,u⟩
  · rintro ⟨b,hb⟩
    refine emit_converse m (a:=a) (b:=b) (d:=d) (fun x => ?_)
    obtain ⟨t,c,g,_⟩ := hb x
    exact ⟨t,c,g⟩

/-- Only the deterministic parallel-innermost order, no reversal and
no soundness, liveness or robustness conditions on alternative executions. -/
theorem parallel_innermost :
    ∃ (q i : Nat) (m : Reader q i) (a : Word) (d : Bool → Word),
      Regular (fun t => (m.visit t m.start).isSome = true) ∧
      ∀ f : Word →. Word, Partrec f ↔ ∃ b : Word, ∀ x : Word,
      ∃ t, code t = a ++ x.flatMap d ++ b ∧
        ∀ y, (∃ n : Nat, m.visit (inner^[n] t) m.start = some y) ↔ y ∈ f x := by
  obtain ⟨q,i,m,a,d,dom,_,works⟩ := streaming
  refine ⟨q,i,m,a,d,dom,fun f => ⟨?_,?_⟩⟩
  · intro hf
    obtain ⟨b,hb⟩ := (works _).mp hf
    refine ⟨b,fun x => ?_⟩
    obtain ⟨t,c,g,_⟩ := hb x
    exact ⟨t,c,g⟩
  · rintro ⟨b,hb⟩
    exact emit_converse m (a:=a) (b:=b) (d:=d) hb

theorem verified : Result :=
  ⟨main.1,main.2.1,dynamic.1,dynamic.2.1,dynamic.2.2.1,streaming⟩

end StandardS
