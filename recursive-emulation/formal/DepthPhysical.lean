import DepthLineWord

/-! A receipt contains a physical configuration. The optional inspector
here needs the two finite symbol lists and their common capacity. It
has no machine transition function and never searches a directory. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Physical
variable {Q Γ : Type} {x y t a b u v : Term} {N : Nat}
local notation "Key" => Desc.Tag Q Γ

def first : Term → Term
  | app (app s a) _ => a
  | _ => s

def rest : Term → Term
  | app _ x => x
  | s => s

def leaf : Term → Bool
  | s => true
  | .app _ _ => false

def skip : Nat → Term → Term
  | 0,t => t
  | k+1,t => skip k (rest t)

def width : Term → Nat
  | app (app s s) y => width y+1
  | _ => 0

@[simp] theorem skip_pad (n : Nat) (x : Term) : skip n (pad n x)=x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem pulse_width (N b i) : width (pulse N b i)=pulseLength N b i := by
  unfold pulse
  generalize pulseLength N b i=n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

def portsAt (t : Term) := rest (first t)
def port (d : Bool) (x : Term) := if d then rest x else first x

structure KeyList (Q Γ : Type) where
  slots : Nat
  items : Bool → List (Desc.Tag Q Γ)

def KeyList.lookup (a : KeyList Q Γ) (op : Bool) (t : Term) :=
  let n := a.slots + (123-readPhase op) - width (port op (portsAt t))
  (a.items op)[n]?

def KeyList.head (a : KeyList Q Γ) (t : Term) := (a.lookup false t).bind Desc.Tag.head
def KeyList.control (a : KeyList Q Γ) (t : Term) := (a.lookup true t).bind Desc.Tag.control

def keys (e : Codebook Q Γ) : KeyList Q Γ := ⟨e.slots,fun b => (e.index b).items⟩

variable [DecidableEq Q] [DecidableEq Γ] (e : Device Q Γ)

theorem port_enc (d : Bool) (z : Desc Q Γ) :
    port d (portsAt (e.enc z))=pulse e.slots d (e.rank d z.tag) := by
  cases z <;> cases d <;> rfl

theorem lookup_enc (d : Bool) (z : Desc Q Γ) :
    (keys e.toCodebook).lookup d (e.enc z)=some ((e.index d).key z.tag) := by
  simp only [keys,KeyList.lookup,port_enc,pulse_width,pulseLength]
  have lt := e.lt d z.tag
  rw [show e.slots + (123-readPhase d) - (e.slots + (123-readPhase d) - e.rank d z.tag) =
    e.rank d z.tag by omega]
  exact List.getElem?_idxOf ((e.index d).covers z.tag)

theorem head_enc (z : Desc Q Γ) : (keys e.toCodebook).head (e.enc z)=z.top := by
  rw [KeyList.head,lookup_enc]
  exact e.readSymbol z.tag

theorem control_enc (z : Desc Q Γ) : (keys e.toCodebook).control (e.enc z)=z.mark := by
  rw [KeyList.control,lookup_enc]
  exact e.readMark z.tag

def unpack (x : Term) := skip 4 x
def leftStack (x : Term) := first (skip 2 (unpack x))
def rightStack (x : Term) := first (unpack x)

@[simp] theorem unbox_left (a b u v) : leftStack (box a b u v)=u := rfl
@[simp] theorem unbox_right (a b u v) : rightStack (box a b u v)=v := rfl

def storedFan (t : Term) := skip 20 (first (skip 2 t))

theorem stored_fan (N n x) :
    storedFan (stored N n x)=fan n (pad (N+94) x) := rfl

/-- Continuation and whether to suppress the next head.
An empty descriptor is never inspected by this operation. -/
def link (N : Nat) (t : Term) : Term × Bool :=
  let r := rest t
  if leaf (first r) then
    let f := storedFan r
    let k := skip (N+94) (first f)
    if leaf (first (rest f)) then (leftStack k,true) else (rightStack k,false)
  else (skip 2 (skip 7 (rest r)),false)

theorem link_base (m : Mark Q) (c : Γ) (z : Desc Q Γ) :
    link e.slots (e.enc (.base m c z))=(e.enc z,false) := rfl

theorem link_grown (d : Bool) (m : Mark Q) (c : Γ) (u v : Desc Q Γ) :
    link e.slots (e.enc (.grown d m c u v))=(if d then e.enc u else e.enc v,d) := by
  let k := e.saved v.tag (e.enc u) (e.enc v)
  have f : storedFan (rest (e.enc (.grown d m c u v)))=fan (copies d) (pad (e.slots+94) k) :=
    stored_fan _ _ _
  have g : leaf (first (rest (e.enc (.grown d m c u v))))=true := rfl
  simp only [link,g,f,↓reduceIte]
  cases d
  · change (rightStack (skip (e.slots+94) (pad (e.slots+94) k)),false)=(e.enc v,false)
    rw [skip_pad]; rfl
  · change (leftStack (skip (e.slots+94) (pad (e.slots+94) k)),true)=(e.enc u,true)
    rw [skip_pad]; rfl

end Physical
end DepthS
