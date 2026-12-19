import InterpRecords

/-! Advance to the field selected by the returned bit. Neither the absolute
position of this field nor the length of the other field is bounded. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)

def field (b : Bool) : State := if b then .bars else .field

def firstPart (i : Ins) (b : Bool) : W :=
  .dot :: .op i.op :: (if b then i.zero.write else [])

def lastPart (i : Ins) (b : Bool) : W := if b then [] else i.one.write

theorem joinParts (i : Ins) (b : Bool) :
    firstPart i b ++ (i.pick b).write ++ lastPart i b = script [i] := by
  cases b <;> simp [firstPart,lastPart,Ins.pick,script,Ins.body]

theorem first_neat (i : Ins) (b : Bool) : Neat (firstPart i b) := by
  have h : Neat (if b then i.zero.write else []) := by
    split
    · exact i.zero.text.2
    · simp [Neat,clear]
  simpa [firstPart] using Neat.append
    (show Neat [.dot,.op i.op] by simp [Neat,clear]) h

theorem last_neat (i : Ins) (b : Bool) : Neat (lastPart i b) := by
  cases b
  · exact i.one.text.2
  · simp [lastPart,Neat,clear]

theorem skip (t : Target) (l r : W) :
    Quiet (rt .skip l (t.write ++ r)) (rt .bars (l ++ t.write) r) := by
  cases t with
  | stop => exact rr l r ⟨rfl,rfl⟩
  | next => exact rr l r ⟨rfl,rfl⟩
  | atIndex k =>
    have h (a) (ha : a ∈ tally k) : Goes .bars a .bars a true := by
      obtain rfl : a = .plus := (List.mem_replicate.mp ha).2
      exact ⟨rfl,rfl⟩
    have e : Goes .skip .bar .bars .bar true := ⟨rfl,rfl⟩
    simpa [Target.write,address] using (rr l _ e).trans (right _ _ r _ h)

theorem afterSelect (i : Ins) (b : Bool) (l r : W) :
    Quiet (rt (.select b) (l++[.dot]) (i.body++r))
      (rt (field b) (l++firstPart i b) ((i.pick b).write++lastPart i b++r)) := by
  cases b
  · have h : Goes (.select false) (.op i.op) .field (.op i.op) true := ⟨rfl,rfl⟩
    have e := rr (l++[.dot]) (i.zero.write++i.one.write++r) h
    rw [List.append_assoc l] at e
    simpa [Ins.body,Ins.pick,firstPart,lastPart,field] using e
  · have h : Goes (.select true) (.op i.op) .skip (.op i.op) true := ⟨rfl,rfl⟩
    have e := (rr (l++[.dot]) _ h).trans (skip i.zero _ (i.one.write++r))
    rw [List.append_assoc l, List.append_assoc l] at e
    simpa [Ins.body,Ins.pick,firstPart,lastPart,field] using e

end DepthS.Interpreter
