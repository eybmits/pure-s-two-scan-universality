import InterpTally

/-! A transfer to an arbitrary record index. Count the remaining plus
symbols by induction. After the last tick, the program is bit-for-bit
restored and fetch sees the opcode of the target record. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)

def Neat (u : W) := clear .dollar u ∧ clear .cursor u ∧ clear .mark u

variable {u v : W}

theorem Neat.append (a : Neat u) (b : Neat v) : Neat (u++v) :=
  ⟨clear_append.mpr ⟨a.1,b.1⟩,clear_append.mpr ⟨a.2.1,b.2.1⟩,clear_append.mpr ⟨a.2.2,b.2.2⟩⟩

theorem Neat.active_word (a : Neat u) (b : Neat v) (i j) :
    clear .dollar (u++active i j++v) ∧ clear .cursor (u++active i j++v) :=
  ⟨clear_append.mpr ⟨clear_append.mpr ⟨a.1,clear_active (by decide) (by decide) (by decide) _ _⟩,b.1⟩,
   clear_append.mpr ⟨clear_append.mpr ⟨a.2.1,clear_active (by decide) (by decide) (by decide) _ _⟩,b.2.1⟩⟩

theorem jumpLoop (xs : Bits) (n i j : Nat) (a : Neat u) (b : Neat v) (e : endsField v)
    (len : i+j < dots u + dots v) :
    Quiet (rt .findMark (lhs xs n) (pin i (u ++ active i j ++ v)))
      (rt .enter (lhs xs n) (pin (i+j) (u ++ address (i+j) ++ v))) := by
  induction j generalizing i with
  | zero =>
    obtain ⟨l,r,h,t,f⟩ := field_pin i u v a.2.2 e
    have d := clear_pin (a:=.dollar) (by decide) (a.active_word b i 0).1 i
    rw [f _ (dots_active ..)] at d ⊢
    rw [Nat.add_zero,f _ (dots_address ..)]
    exact exitField _ _ _ l r h (clear_append.mp (clear_append.mp d).1).1 t
  | succ j ih =>
    obtain ⟨l,r,h,t,f⟩ := field_pin i u v a.2.2 e
    obtain ⟨d,c⟩ := a.active_word b (i+1) j
    have g := clear_pin (a:=.dollar) (by decide) d i
    rw [f _ (dots_active ..)] at g
    have q : Quiet (rt .findMark (lhs xs n) (pin i (u++active i (j+1)++v)))
        (rt .cursor (lhs xs n) (pin i (u++active (i+1) j++v))) := by
      rw [f _ (dots_active ..),f _ (dots_active ..)]
      exact cross _ _ _ _ l r h (clear_append.mp (clear_append.mp g).1).1
    have p : i+1 < dots (u++active (i+1) j++v) := by
      simp only [dots_append,dots_active]; omega
    rw [show i+j.succ=i+1+j from by omega]
    exact q.trans ((cursor_step _ _ _ _ c d p).trans (ih (i+1) (by omega)))

theorem jumpTo (xs : Bits) (n k : Nat) (a : Neat u) (b : Neat v) (e : endsField v)
    (start : ∃ t, u=Sym.dot::t) (l r : W) (target : u ++ address k ++ v=l++ .dot::r)
    (rank : dots l=k) :
    Quiet (lt .origin (lhs xs n ++ u) (.mark::(tally k ++ v)))
      (rt .fetch ((lhs xs n++l)++[.dot]) r) := by
  subst k
  have count := congrArg dots target
  simp only [dots_append,dots_cons,dots_address,↓reduceIte] at count
  have skip : clear .cursor (address (dots l)) := by simp [clear,address,tally]
  have no := clear_append.mpr ⟨clear_append.mpr ⟨a.2.1,skip⟩,b.2.1⟩
  rw [target] at no
  have s : ∃ t, u ++ active 0 (dots l) ++ v=Sym.dot::t := by
    obtain ⟨_,rfl⟩ := start
    exact ⟨_,rfl⟩
  have ready := beginCursor xs n s
  have loop := jumpLoop xs n 0 (dots l) a b e (by omega)
  rw [Nat.zero_add,target] at loop
  have first := home xs n u (.mark::(tally (dots l)++v)) origin_home a.1
  have init : u ++ .mark::(tally (dots l) ++ v) = u++active 0 (dots l)++v := by
    simp [active,marks]
  rw [init] at first
  exact first.trans (ready.trans (loop.trans (enter _ (clear_append.mp no).1 _)))

end DepthS.Interpreter
