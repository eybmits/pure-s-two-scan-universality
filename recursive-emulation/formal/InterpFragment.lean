import InterpLocation

/-! Correctness of all three kinds of fragment. Left moves have two
possible continuations, corresponding to the new head symbol. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)

variable {n : Nat} {t : Config} {l r : Bits} {k : Nat} {g : Guest n}

theorem updateL (l r : Bits) :
    (Stacks.mk l r).update (.pop false) = (top l,⟨l.tail,r⟩) := by
  cases l <;> rfl

theorem updateR (x : Stacks) :
    x.update (.pop true) = (top x.r,⟨x.l,x.r.tail⟩) := by
  cases e : x.r <;> simp [Stacks.update,act,top,e,side]

theorem leftMove (q : Option (Fin n)) (c b : Bool)
    (seg : Block (program g) k (fragment (offset g) k b (some ⟨q,c,false⟩)))
    (f : Fetch (program g) k ⟨l,r⟩ t) :
    ∃ z, Later t z ∧ Resume (program g) ⟨l.tail,top l::c::r⟩ (q.map (offset g)) z := by
  unfold fragment at seg
  obtain ⟨s,a,fs⟩ := execute (bit:=false) (x':=⟨l,c::r⟩)
    f seg.head rfl rfl seg.tail.ok
  have sub := seg.tail
  have h := updateL l (c::r)
  cases eq : top l with
  | false =>
    rw [eq] at h
    obtain ⟨v,av,fv⟩ := execute fs sub.head h rfl sub.tail.ok
    obtain ⟨z,az,fz⟩ := execute (bit:=false) (x':=⟨l.tail,false::c::r⟩)
      fv sub.tail.head rfl (encodeTo_dest _ _) (validTarget g q)
    exact ⟨z,(a.trans av).trans az,fz⟩
  | true =>
    rw [eq] at h
    obtain ⟨v,av,fv⟩ := execute fs sub.head h rfl sub.tail.tail.ok
    obtain ⟨z,az,fz⟩ := execute (bit:=false) (x':=⟨l.tail,true::c::r⟩)
      fv sub.tail.tail.head rfl (encodeTo_dest _ _) (validTarget g q)
    exact ⟨z,(a.trans av).trans az,fz⟩

theorem runFragment (b : Bool) (a : Act n)
    (seg : Block (program g) k (fragment (offset g) k b a))
    (f : Fetch (program g) k ⟨l,r⟩ t) :
    ∃ z, Later t z ∧ Resume (program g) (change l b r a).2
      ((change l b r a).1.map (offset g)) z := by
  rcases a with _|⟨q,c,d⟩
  · exact execute (bit:=false) (x':=⟨l,b::r⟩)
      f seg.head rfl rfl (validTarget g none)
  · cases d
    · exact leftMove q c b seg f
    · exact execute (bit:=false) (x':=⟨c::l,r⟩)
        f seg.head rfl (encodeTo_dest _ _) (validTarget g q)

end DepthS.Interpreter
