import LiveStore
import LiveBank
namespace Live
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
local infixl:70 " ⋄ " => Term.app
variable {a b c d t u v w l r x y : Term}

variable {α : Type} [DecidableEq α]

def Present (seg : List Bool) (l : Alphabet α) (key : α) (env : Term) :=
  ∀ {cmd}, nf cmd=true → Link (cellG cmd ⋄ env) (route (true::seg))
    (strip seg (mask l key) ⋄ pair cmd env)
def offset (l : Alphabet α) (seg : List Bool) (i : α) := hops seg (l.items.length - l.items.idxOf i)
def pad (l : Alphabet α) (seg : List Bool) (i : α) (cmd : Term) :=
  wire (offset l seg i) (cellG cmd)
def tap (n : Nat) (seg : List Bool) := seqS (route (hops seg (n+1))) jack
def port (n : Nat) (seg : List Bool) := seqS (tap n seg) (seqS R L)
def switch (l : Alphabet α) (seg : List Bool) (cmd : α → Term) := bank l (pad l seg) cmd
def switchOut (n m : Nat) (seg : List Bool) := select m (port n seg)
theorem mask_at (l : Alphabet α) (key i : α) :
    (mask l key)[l.items.idxOf i]? = some (decide (i = key)) := by
  rw [mask,List.getElem?_map,List.getElem?_idxOf (l.cover i)]; rfl

theorem alignment (l : Alphabet α) (seg : List Bool) (i : α) :
    hops seg (l.items.length+1) = offset l seg i ++ ((true::seg) ++ hops seg (l.items.idxOf i)) := by
  unfold offset
  have le : l.items.idxOf i ≤ l.items.length := List.idxOf_le_length
  rw [← show hops seg (l.items.idxOf i+1) = (true::seg) ++ hops seg (l.items.idxOf i) from rfl, ← hops_add]
  congr 1
  omega

theorem seq_assoc (a b c : Sel) : seqS (seqS a b) c = seqS a (seqS b c) := by
  funext z; simp [seqS,Option.bind_assoc]; rfl

variable {l : Alphabet α} {seg : List Bool} {key : α} {env cmd : Term}
theorem aligned (h : Present seg l key env) (ne : nf env=true) (nc : nf cmd=true) (i : α) :
    Link (pad l seg i cmd ⋄ env) (tap l.items.length seg) (gate (decide (i=key)) ⋄ pair cmd env) := by
  unfold tap
  rw [alignment l seg i,route_append,route_append,seq_assoc,seq_assoc]
  exact (send _ (by simp [nc]) (hot_cell _) ne).comp
    ((h nc).comp (strip_at (mask_at l key i) seg (by simp [nc,ne])))

theorem row_block (h : Present seg l key env) (ne : nf env=true) (nc : nf cmd=true)
    {i : α} (miss : i ≠ key) : Block (pad l seg i cmd ⋄ env) (port l.items.length seg) := by
  have k := aligned h ne nc i
  rw [decide_eq_false miss] at k
  intro t rt
  exact k.block (Block.comp (gate_off (x := pair cmd env) (by simp [nc,ne])) L) rt

theorem row_link (h : Present seg l key env) (ne : nf env=true) (nc : nf cmd=true)
    (hot : Hot cmd) :
    Link (pad l seg key cmd ⋄ env) (port l.items.length seg) (cmd ⋄ pack cmd env) := by
  have k := aligned h ne nc key
  rw [decide_eq_true rfl] at k
  exact k.comp ((gate_on (by simp [nc,ne])).comp (lft nc ne (by simp [nc,ne]) hot))

theorem pad_nf (l : Alphabet α) (seg) (i t) (h : nf t=true) : nf (pad l seg i t)=true := by
  simp [pad,h]
theorem pad_hot (l : Alphabet α) (seg) (i t) (_ : Hot t) : Hot (pad l seg i t) :=
  wire_hot _ (hot_cell _)
theorem switch_nf (l : Alphabet α) (seg) (cmd : α → Term) (hn : ∀ i, nf (cmd i)=true) :
    nf (switch l seg cmd)=true := bank_nf l _ cmd (pad_nf l seg) hn
theorem switch_hot (l : Alphabet α) (seg) (cmd : α → Term) (hh : ∀ i, Hot (cmd i)) :
    Hot (switch l seg cmd) := bank_hot l _ cmd (pad_hot l seg) hh
theorem switch_link (h : Present seg l key env) (ne : nf env=true) (cmd : α → Term)
    (hn : ∀ i, nf (cmd i)=true) (hh : ∀ i, Hot (cmd i)) :
    Link (switch l seg cmd ⋄ env) (switchOut l.items.length (width l) seg)
      (cmd key ⋄ pack (cmd key) env) :=
  bank_link l (pad l seg) cmd (pad_nf l seg) (pad_hot l seg) hn hh ne key _
    (row_link h ne (hn _) (hh _)) (fun i miss => row_block h ne (hn i) miss)
end Live
