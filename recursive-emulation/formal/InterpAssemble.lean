import InterpTree

/-! Compilation of finite control graphs. The first occurrence of each
label determines its address, even for enumerations with repetitions. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)
namespace Macro
variable {Q : Type}

structure Net (Q : Type) where
  start : Q
  states : Alphabet Q
  body : Q → Tree Q
  active : ∀ q, 0<(body q).count

namespace Net
variable (m : Net Q) [DecidableEq Q]

def labels := m.start :: m.states.items

def addr (q : Q) :=
  (((m.labels.take (m.labels.idxOf q)).map m.body).map Tree.count).sum

def expand (q : Q) := (m.body q).assemble m.addr (m.addr q)
def code := m.labels.flatMap m.expand

theorem atStart : m.addr m.start=0 := by simp [addr,labels]

theorem length (l : List Q) :
    (l.flatMap m.expand).length = ((l.map m.body).map Tree.count).sum := by
  induction l with
  | nil => rfl
  | cons q l h =>
    rw [List.flatMap_cons,List.length_append,h]
    simp [expand]

theorem segment (q : Q) : Block m.code (m.addr q) ((m.body q).assemble m.addr (m.addr q)) := by
  have b := List.idxOf_lt_length_of_mem (show q ∈ m.labels from .tail _ (m.states.cover q))
  have p := List.take_append_drop (m.labels.idxOf q) m.labels
  rw [List.drop_eq_getElem_cons b,List.getElem_idxOf b] at p
  have h := congrArg (List.flatMap m.expand) p.symm
  rw [List.flatMap_append,List.flatMap_cons] at h
  exact ⟨_,_,h,m.length _⟩

theorem ok (q : Q) : Valid m.code (some (m.addr q)) :=
  (m.segment q).fits (by rw [Tree.length]; exact m.active q)

def At (q : Q) (x : Stacks) := Fetch m.code (m.addr q) x

theorem proceed {q : Q} {x y : Stacks} {d : Option Q} {t : Config}
    (a : Runs (m.body q) x d y) (f : m.At q x t) :
    ∃ v, Later t v ∧ Resume m.code y (d.map m.addr) v := by
  have h : (m.body q).entry m.addr (m.addr q) = some (m.addr q) := by
    have e := m.active q
    cases eq : m.body q <;> simp [eq,Tree.count,Tree.entry] at e ⊢
  obtain ⟨v,_,p,b⟩ := perform m.ok a (m.segment q) (by rw [h]; exact f)
  exact ⟨v,p (m.active q),b⟩

def init (w : Bits) : Config :=
  rt .fetch [.dollar,.dot] ((script m.code).tail ++ rhs w 0)

theorem loaded (w : Bits) : m.At m.start (load w) (m.init w) := by
  have pos := m.ok m.start _ rfl
  rw [atStart] at pos
  obtain ⟨l,i,r,h,e⟩ := locateIns pos
  obtain rfl : l=[] := List.length_eq_zero_iff.mp e
  unfold At init
  rw [atStart,h]
  exact ⟨[],i,r,0,0,rfl,rfl,rfl⟩

end Net

end Macro
end DepthS.Interpreter
