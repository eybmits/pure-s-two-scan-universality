import InterpTransfer

/-! A whole stack instruction. Strict progress will exclude any spurious
stop on a nonterminating computation, also when the same record is revisited. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)

def Later (x y : Config) := out x=.go ∧ Quiet (step x) y

variable {a b c : Config}

theorem Later.quiet (h : Later a b) : Quiet a b := .cons h.1 h.2

theorem Later.trans (h : Later a b) (g : Later b c) : Later a c :=
  ⟨h.1,h.2.trans g.quiet⟩

theorem transfer (pre : List Ins) (i : Ins) (post : List Ins)
    (x : Stacks) (n m : Nat) (bit : Bool)
    (ok : Valid (pre++i::post) ((i.pick bit).dest pre.length)) :
    ∃ t, Quiet (after bit (script pre) (i.body++script post) x n m) t ∧
      Resume (pre++i::post) x ((i.pick bit).dest pre.length) t := by
  have starts : ∃ t, script pre ++ firstPart i bit=Sym.dot::t := by
    cases pre <;> exact ⟨_,rfl⟩
  have count : dots (lastPart i bit)=0 := by
    cases bit
    · exact i.one.noDots
    · rfl
  have endOK : endsField (lastPart i bit ++ (script post ++ rhs x.r m)) := by
    cases bit
    · exact i.one.boundary _
    · exact right_boundary post x.r m
  have words : script pre ++ firstPart i bit ++ (i.pick bit).write ++ lastPart i bit =
      script (pre++[i]) := by
    rw [script_append,← joinParts i bit]
    simp only [List.append_assoc]
  obtain ⟨t,h,g⟩ := dispatch pre i post x n m bit (i.pick bit) _ _
    ((script_text pre).2.append (first_neat i bit)) (last_neat i bit)
    starts count endOK words ok
  have p := afterSelect i bit (lhs x.l n++script pre) (script post++rhs x.r m)
  rw [List.append_assoc (lhs x.l n) (script pre) (firstPart i bit),List.append_assoc (i.pick bit).write] at p
  refine ⟨t,?_,g⟩
  unfold after
  rw [List.append_assoc i.body]
  exact p.trans h

theorem at_head (l : List Ins) (i : Ins) (r : List Ins) :
    (l++i::r)[l.length]?=some i := by
  rw [List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

theorem execute {p : List Ins} {k : Nat} {x x' : Stacks} {bit : Bool}
    {i : Ins} {d : Option Nat} {t : Config} (h : Fetch p k x t)
    (read : p[k]?=some i) (actEq : x.update i.op=(bit,x'))
    (destEq : (i.pick bit).dest k=d) (ok : Valid p d) :
    ∃ z, Later t z ∧ Resume p x' d z := by
  obtain ⟨u,j,v,n,m,rfl,rfl,rfl⟩ := h
  rw [at_head] at read
  have ji := Option.some.inj read
  subst i
  subst d
  obtain ⟨n',m',s⟩ := roundTrip j.op (script u) (j.body++script v) x n m
    (script_text u).1 (j.text.append (script_text v)).1
  rw [actEq] at s
  obtain ⟨z,k,hz⟩ := transfer u j v x' n' m' bit ok
  exact ⟨z,⟨rfl,s.trans k⟩,hz⟩

end DepthS.Interpreter
