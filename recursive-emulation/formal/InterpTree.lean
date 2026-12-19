import InterpSerial

/-! Straight-line stack operations with tests at pops. A leaf either
halts or names the next finite control state. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)
namespace Macro
variable {Q : Type}

inductive Tree (Q : Type)
  | done
  | go (q : Q)
  | node (op : Op) (zero one : Tree Q)

namespace Tree

def count : Tree Q → Nat
  | .done | .go _ => 0
  | .node _ l r => 1 + l.count + r.count

def entry (loc : Q → Nat) (k : Nat) : Tree Q → Option Nat
  | .done => none
  | .go q => some (loc q)
  | .node .. => some k

def record (loc : Q → Nat) (k : Nat) (op : Op) (l r : Tree Q) : Ins :=
  ⟨op, encodeTo k (l.entry loc (k+1)), encodeTo k (r.entry loc (k+1+l.count))⟩

def assemble (loc : Q → Nat) (k : Nat) : Tree Q → List Ins
  | .done | .go _ => []
  | .node o l r => record loc k o l r ::
    (l.assemble loc (k+1) ++ r.assemble loc (k+1+l.count))

@[simp] theorem length (loc : Q → Nat) (k : Nat) (t : Tree Q) :
    (t.assemble loc k).length=t.count := by
  induction t generalizing k with
  | done | go => rfl
  | node _ _ _ a b => simp only [assemble,List.length_cons,List.length_append,a,b,count]; omega

end Tree

inductive Runs : Tree Q → Stacks → Option Q → Stacks → Prop
  | done (x) : Runs .done x none x
  | go (q x) : Runs (.go q) x (some q) x
  | zero {x y o l r q z} : x.update o=(false,y) → Runs l y q z → Runs (.node o l r) x q z
  | one {x y o l r q z} : x.update o=(true,y) → Runs r y q z → Runs (.node o l r) x q z

variable {p : List Ins} {loc : Q → Nat} {k : Nat} {u : Tree Q} {x z : Stacks}
variable {t : Config} {dest : Option Q}

theorem addressOK (all : ∀ q, Valid p (some (loc q)))
    (s : Block p k (u.assemble loc k)) : Valid p (u.entry loc k) := by
  cases u with
  | done => intro _ eq; cases eq
  | go q => exact all q
  | node => exact s.ok

theorem perform (all : ∀ q, Valid p (some (loc q)))
    (a : Runs u x dest z) (s : Block p k (u.assemble loc k))
    (h : Resume p x (u.entry loc k) t) :
    ∃ v, Quiet t v ∧ (0<u.count → Later t v) ∧ Resume p z (dest.map loc) v := by
  induction a generalizing k t with
  | done | go => exact ⟨_,.refl _,by simp [Tree.count],h⟩
  | @zero x y o l r q z op _ ih =>
    unfold Tree.assemble at s
    have left := s.tail.split.1
    obtain ⟨v,a,b⟩ := execute h s.head op (encodeTo_dest _ _) (addressOK all left)
    obtain ⟨w,c,_,d⟩ := ih left b
    have g : Later t w := ⟨a.1,a.2.trans c⟩
    exact ⟨w,g.quiet,fun _ => g,d⟩
  | @one x y o l r q z op _ ih =>
    unfold Tree.assemble at s
    have right := s.tail.split.2
    rw [Tree.length] at right
    obtain ⟨v,a,b⟩ := execute h s.head op (encodeTo_dest _ _) (addressOK all right)
    obtain ⟨w,c,_,d⟩ := ih right b
    have g : Later t w := ⟨a.1,a.2.trans c⟩
    exact ⟨w,g.quiet,fun _ => g,d⟩

end Macro
end DepthS.Interpreter
