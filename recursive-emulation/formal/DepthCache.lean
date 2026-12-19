import DepthAddress

/-! A reference evaluator storing one extra normality bit at each application.
Its correctness does not depend on the machine compiler. -/
open TwoScans TwoScans.Term TwoScans.Frames DepthS

namespace DepthS.Reference

inductive Tree where
  | leaf
  | node (quiet : Bool) (left right : Tree)

def clean : Tree → Bool
  | .leaf => true
  | .node q _ _ => q

def saturated : Tree → Bool
  | .node _ (.node _ .leaf _) _ => true
  | _ => false

def join (l r : Tree) := Tree.node (!saturated l && clean l && clean r) l r

def atRoot : Tree → Tree → Option Tree
  | .node _ (.node _ .leaf a) b,x => some (join (join a x) (join b x))
  | _,_ => none

def move (N d : Nat) : Tree → Option Tree
  | .leaf => none
  | .node _ l r =>
    if clean l && clean r then atRoot l r
    else if clean l || (!clean r && priority N d) then
      (move N (d+1) r).map (join l)
    else (move N (d+1) l).map (fun v => join v r)

def store : Term → Tree
  | s => .leaf
  | app a b => join (store a) (store b)

def erase : Tree → Term
  | .leaf => s
  | .node _ a b => app (erase a) (erase b)

theorem erase_store (t : Term) : erase (store t) = t := by
  induction t with
  | s => rfl
  | app l r ih jh => simp [store,join,erase,ih,jh]

theorem root_store (l r : Term) :
    atRoot (store l) (store r) = (root l r).map store ∧
    (!saturated (store l)) = (root l r).isNone := by
  rcases l with _|⟨_|⟨_|⟨u,v⟩,a⟩,b⟩ <;> exact ⟨rfl,rfl⟩

theorem clean_store (t : Term) : clean (store t) = nf t := by
  induction t with
  | s => rfl
  | app l r ih jh =>
    change (!saturated (store l) && clean (store l) && clean (store r)) = _
    rw [ih,jh,(root_store l r).2,nf]

theorem simulation (N d : Nat) (t : Term) :
    move N d (store t) = (Address.visit N d t).map store := by
  rw [Address.postorder]
  induction t generalizing d with
  | s => rfl
  | app l r ih jh =>
    rw [store,join,move,contract,clean_store,clean_store,ih,jh,(root_store l r).1]
    split
    · rfl
    · split
      · cases contract N (d+1) r <;> rfl
      · cases contract N (d+1) l <;> rfl

def many (N d : Nat) : Nat → Tree → Tree
  | 0,t => t
  | n+1,t => many N d n ((move N d t).getD t)

theorem replay (N d j : Nat) (t : Term) :
    many N d j (store t) = store (DepthS.run N d j t) := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    rw [many,DepthS.run,simulation,Address.postorder]
    cases contract N d t <;> exact ih _

def agrees : Tree → Term → Bool
  | .leaf,s => true
  | .node _ l r,app a b => agrees l a && agrees r b
  | _,_ => false

theorem agrees_iff (t : Tree) (r : Term) : agrees t r = true ↔ erase t = r := by
  induction t generalizing r with
  | leaf => cases r <;> simp [agrees,erase]
  | node q l k ih jh => cases r <;> simp [agrees,erase,ih,jh]

theorem check_iff (N d j : Nat) (t u : Term) :
    agrees (many N d j (store t)) u = true ↔ DepthS.run N d j t = u := by
  rw [agrees_iff,replay,erase_store]

end DepthS.Reference
