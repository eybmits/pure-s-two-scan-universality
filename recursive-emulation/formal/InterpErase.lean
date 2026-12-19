import InterpTrace

/-! The terminal routine discards the old left workspace and the
leading one of the source frame, then prints exactly the payload. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)
namespace Macro
variable {Q : Type}

variable {Γ : Type} [Inhabited Γ] [DecidableEq Γ]

namespace Source
variable (m : Source Q Γ) [DecidableEq Q]
variable {t : Config} {l r : List Γ} {xs : Bits}

theorem erase (f : m.net.At .erase ⟨store m.alpha l,store m.alpha r⟩ t) :
    ∃ z, Quiet t z ∧ m.net.At .copy ⟨[],store m.alpha r.tail⟩ z := by
  induction l generalizing t with
  | nil =>
    have op : Runs (m.body .erase) ⟨[],store m.alpha r⟩ (some .skip) ⟨[],store m.alpha r⟩ :=
      popEmpty (d:=false) (.go _ _)
    obtain ⟨z,a,b⟩ := m.net.proceed (q:=.erase) op f
    have read : Runs (m.body .skip) ⟨[],store m.alpha r⟩ (some .copy) ⟨[],store m.alpha r.tail⟩ :=
      readOk (a:=m.alpha) (l:=r) (d:=true) (y:=[])
        (f:=fun _ => Tree.go (Label.copy (Q:=Q))) (.go _ _)
    obtain ⟨u,c,d⟩ := m.net.proceed (q:=.skip) read b
    exact ⟨u,a.quiet.trans c.quiet,d⟩
  | cons c l ih =>
    have op : Runs (m.body .erase) ⟨store m.alpha (c::l),store m.alpha r⟩
        (some .erase) ⟨store m.alpha l,store m.alpha r⟩ :=
      popOne (d:=false) (found (m.alpha.cover c) (.go _ _))
    obtain ⟨z,a,b⟩ := m.net.proceed (q:=.erase) op f
    obtain ⟨u,p,d⟩ := ih b
    exact ⟨u,a.quiet.trans p,d⟩

theorem clearBefore {v : Tape Q Γ} (f : m.net.At .erase (m.trimmed v) t) :
    ∃ z, Quiet t z ∧
      m.net.At .copy ⟨[],store m.alpha (DirectTerminal.signalTape v).focus.tail⟩ z := by
  rcases v with ⟨⟨q,d⟩,u,r⟩
  cases d
  · exact m.erase (l:=u.tail) (r:=r) f
  · exact m.erase (l:=r) (r:=u.tail) f

theorem copyBit (f : m.net.At .copy ⟨xs,store m.alpha r⟩ t) (b : Bool)
    (e : m.render (r.head?.getD default)=.bit b) :
    ∃ z, Quiet t z ∧ m.net.At .copy ⟨b::xs,store m.alpha r.tail⟩ z := by
  have op : Runs (m.body .copy) ⟨xs,store m.alpha r⟩ (some .copy) ⟨b::xs,store m.alpha r.tail⟩ := by
    apply readOk (l:=r) (d:=true)
    rw [print,e]
    exact .zero rfl (.go _ _)
  obtain ⟨z,a,h⟩ := m.net.proceed (q:=.copy) op f
  exact ⟨z,a.quiet,h⟩

theorem copyEnd (f : m.net.At .copy ⟨xs,store m.alpha r⟩ t)
    (e : m.render (r.head?.getD default)=.stop) : Gives t xs := by
  have op : Runs (m.body .copy) ⟨xs,store m.alpha r⟩ none ⟨xs,store m.alpha r.tail⟩ := by
    apply readOk (l:=r) (d:=true)
    rw [print,e]
    exact .done _
  obtain ⟨z,a,h⟩ := m.net.proceed (q:=.copy) op f
  exact a.quiet.gives (finished h)

end Source

end Macro
end DepthS.Interpreter
