import ClosedTape

/-! The opposite side of the mirrored source contains the physical output
in print order. The compiler discards its first symbol and pushes all bits
up to the first stop. The outer interpreter receives the original word. -/
namespace DepthS.Interpreter.ClosedLO
open DirectMemory Macro
open Live.Stream (Token frame)

private def emitting (r w : W) : Config := ⟨⟨.emit,false⟩,r,w⟩

private theorem nextPrinted {v : Config} {h : Token} {w : List Token}
    (p : Printed v (h::w)) : Printed (step v) w :=
  fun i a e => p (i+1) a e

private theorem cell (r w : W) :
    source.render ((r.map some).head?.getD default) = out (emitting r w) := by
  cases r with
  | nil => rfl
  | cons a r => cases a <;> rfl

private theorem copyPayload (bs xs : Bits) {r w : W} {t : Config}
    (p : Printed (emitting r w) (bs.map Token.bit ++ [.stop]))
    (f : source.net.At .copy ⟨xs,store source.alpha (r.map some)⟩ t) :
    Gives t (bs.reverse ++ xs) := by
  induction bs generalizing xs r w t with
  | nil =>
    have e : out (emitting r w)=.stop := Option.some.inj (p 0 _ rfl)
    exact source.copyEnd (r:=r.map some) f ((cell r w).trans e)
  | cons b bs ih =>
    have e : out (emitting r w)=.bit b := Option.some.inj (p 0 _ rfl)
    obtain ⟨z,a,g⟩ := source.copyBit (r:=r.map some) f b ((cell r w).trans e)
    have h : Printed (emitting r.tail ((r.head?.getD .blank)::w))
        (bs.map Token.bit ++ [.stop]) := nextPrinted p
    have mapped : (r.map some).tail = r.tail.map some := by cases r <;> rfl
    rw [mapped] at g
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact a.gives (ih (b::xs) h g)

theorem copy {c t : Config} {y : Bits}
    (f : source.net.At .erase (source.trimmed (mirror c)) t)
    (h : Printed c (frame y))
    (q : c.control.state=.start) (d : c.control.rightward=true) :
    Gives t y := by
  obtain ⟨⟨a,b⟩,u,r⟩ := c
  change a=.start at q
  change b=true at d
  subst a b
  obtain ⟨z,k,g⟩ := source.clearBefore (v:=mirror ⟨⟨.start,true⟩,u,r⟩) f
  change source.net.At .copy ⟨[],store source.alpha (r.map some).tail⟩ z at g
  have mapped : (r.map some).tail = r.tail.map some := by cases r <;> rfl
  rw [mapped] at g
  have p : Printed (emitting r.tail ((r.head?.getD .blank)::(u.head?.getD .blank)::u.tail))
      (y.reverse.map Token.bit ++ [.stop]) := nextPrinted (nextPrinted h)
  have last := copyPayload y.reverse [] p g
  rw [List.reverse_reverse,List.append_nil] at last
  exact k.gives last

end DepthS.Interpreter.ClosedLO
