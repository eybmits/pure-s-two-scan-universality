import InterpCodec

/-! A compiler for arbitrary finite alphabets. A move consumes the
head from the current stack, then installs one symbol on the stack behind
the new head. The terminal program clears old workspace before printing. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)
namespace Macro
variable {Q : Type}

inductive Label (Q : Type)
  | live (q : Q) (right : Bool)
  | erase | skip | copy
  deriving DecidableEq

structure Source (Q Γ : Type) where
  start : Q
  states : Alphabet Q
  alpha : Alphabet Γ
  delta : Q → Γ → Option (Instruction Q Γ)
  render : Γ → Token

variable {Γ : Type} [Inhabited Γ] [DecidableEq Γ]

namespace Source
variable (m : Source Q Γ)

def labels : Alphabet (Label Q) :=
  let states := m.states.prod Alphabet.bools
  ⟨.erase :: .skip :: .copy :: states.items.map (fun v => .live v.1 v.2), by
    intro v
    cases v with
    | live q d => exact .tail _ (.tail _ (.tail _ (List.mem_map.mpr ⟨(q,d),states.cover _,rfl⟩)))
    | _ => simp⟩

def act (q : Q) (c : Γ) : Tree (Label Q) :=
  match m.delta q c with
  | none => .go .erase
  | some i => write m.alpha (!i.moveRight) i.write (.go (.live i.nextState i.moveRight))

def print (c : Γ) : Tree (Label Q) :=
  match m.render c with
  | .bit b => push false b (.go .copy)
  | _ => .done

def body : Label Q → Tree (Label Q)
  | .live q d => read m.alpha d (m.act q)
  | .erase => .node (.pop false) (.go .skip) (find false (fun _ => .go .erase) m.alpha.items)
  | .skip => read m.alpha true (fun _ => .go .copy)
  | .copy => read m.alpha true m.print

def net : Net (Label Q) :=
  ⟨.live m.start true,m.labels,m.body,by
    intro q; cases q <;> simp only [body,read,Tree.count] <;> omega⟩

def enc (v : Tape Q Γ) :=
  pair v.control.rightward (store m.alpha v.focus) (store m.alpha v.opposite)

def pos (v : Tape Q Γ) := Label.live v.control.state v.control.rightward

def trimmed (v : Tape Q Γ) :=
  pair v.control.rightward (store m.alpha v.focus.tail) (store m.alpha v.opposite)

def current (v : Tape Q Γ) := v.focus.head?.getD default

variable {v w : Tape Q Γ}

theorem advance (v : Tape Q Γ) (i : Instruction Q Γ)
    (e : m.delta v.control.state (current v)=some i) :
    Runs (m.body (pos v)) (m.enc v) (some (pos (Heap.tapeAdvance v i)))
      (m.enc (Heap.tapeAdvance v i)) := by
  apply readOk
  change Runs (m.act v.control.state (current v)) _ _ _
  rw [act,e]
  rcases v with ⟨⟨q,d⟩,f,r⟩
  rcases i with ⟨p,c,b⟩
  cases b <;> cases d <;>
    exact writeOk (l:=_) (y:=_) (.go _ _)

theorem stopped (v : Tape Q Γ) (e : m.delta v.control.state (current v)=none) :
    Runs (m.body (pos v)) (m.enc v) (some .erase) (m.trimmed v) := by
  apply readOk
  change Runs (m.act v.control.state (current v)) _ _ _
  rw [act,e]
  exact .go _ _

end Source

end Macro
end DepthS.Interpreter
