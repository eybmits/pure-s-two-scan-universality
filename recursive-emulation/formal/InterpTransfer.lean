import InterpSelect

/-! Running a well-addressed field. A stop, a fall-through and a seek
are all implemented by the same table, starting in either field state. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)

theorem advanceNext (l r w : W) (h : dots w=0) :
    Quiet (rt .next l (w ++ .dot::r)) (rt .fetch ((l++w)++[.dot]) r) := by
  have mv (a : Sym) (ha : a ∈ w) : Goes .next a .next a true := by
    have e : a ≠ .dot := by rintro rfl; exact no_dots h ha
    exact ⟨rfl,by simp [rule,e]⟩
  exact (right _ _ _ _ mv).trans (rr _ _ ⟨rfl,rfl⟩)

theorem dispatch (pre : List Ins) (i : Ins) (post : List Ins)
    (x : Stacks) (n m : Nat) (b : Bool) (f : Target) (u w : W)
    (hu : Neat u) (hw : Neat w) (hs : ∃ t, u=Sym.dot::t) (d : dots w=0)
    (e : endsField (w ++ (script post ++ rhs x.r m)))
    (eq : u ++ f.write ++ w = script (pre++[i]))
    (ok : Valid (pre++i::post) (f.dest pre.length)) :
    ∃ t, Quiet (rt (field b) (lhs x.l n ++ u)
      (f.write ++ (w ++ (script post ++ rhs x.r m)))) t ∧
      Resume (pre++i::post) x (f.dest pre.length) t := by
  have hv := hw.append ((script_text post).2.append (right_neat x.r m))
  cases f with
  | stop =>
    have h : Goes (field b) .endMark .halt .endMark true := by cases b <;> exact ⟨rfl,rfl⟩
    refine ⟨_,rr (lhs x.l n ++ u) _ h,n,u++[.endMark],_,?_,hv.1,?_⟩
    · simp [hu.1,show clear .dollar [] from by simp [clear]]
    · rw [List.append_assoc]; rfl
  | next =>
    have h : Goes (field b) .next .next .next true := by cases b <;> exact ⟨rfl,rfl⟩
    cases post with
    | nil =>
      have bad := ok (pre.length+1) rfl
      simp at bad
    | cons j rest =>
      have a := (rr (lhs x.l n ++ u) _ h).trans
        (advanceNext _ (j.body ++ script rest ++ rhs x.r m) w d)
      change u ++ [.next] ++ w = _ at eq
      refine ⟨ready (pre++[i]) j rest x n m,?_,pre++[i],j,rest,n,m,by simp,by simp,rfl⟩
      simp only [ready,← eq,Target.write,script,List.cons_append,List.nil_append]
      rw [List.append_assoc (lhs x.l n) u, List.append_assoc (lhs x.l n)] at a
      exact a
  | atIndex k =>
    have h : Goes (field b) .bar .origin .mark false := by cases b <;> exact ⟨rfl,rfl⟩
    obtain ⟨l,j,r,p,sz⟩ := locateIns (ok k rfl)
    have total : u ++ address k ++ (w ++ (script post ++ rhs x.r m)) =
        script l ++ .dot::(j.body ++ script r ++ rhs x.r m) := by
      change u ++ address k ++ w = _ at eq
      have g := congrArg (fun t => script t ++ rhs x.r m) p
      rw [← List.append_assoc, eq, ← List.append_assoc, ← script_append]
      simpa only [List.append_assoc,List.cons_append,List.nil_append,script_append,script] using g
    have a := jumpTo x.l n k hu hv e hs _ _ total ((counts l).trans sz)
    refine ⟨_,?_,l,j,r,n,m,p,sz,rfl⟩
    exact (rl _ _ h).trans a

end DepthS.Interpreter
