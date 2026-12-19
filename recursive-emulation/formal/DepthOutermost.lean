import DepthHeadBound

/-! No pulse is ever decoded under the default serial leftmost-outermost
order. More generally, replacing the observer by any fixed finite tree
automaton can only yield bounded first hits on this family of seeds. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
open TwoScans.Automata
namespace Head
open Live.HeadOrder (run)
local notation "lo" => Live.HeadOrder.contract

open Shield.Universal (code)

def Slot (t : Term) := Plain t ∧ t ≠ s

def panel (e t p g : Term) :=
  pair (pair (pair s e) (pair (pair s p) (pair s g))) t

def fields (e l r p q g h : Term) : Val := fun i =>
  if i.val = 0 then e else if i.val = 1 then r else if i.val = 2 then l else
  if i.val = 3 then q else if i.val = 4 then p else if i.val = 5 then h else g

theorem fields_valid {e l r p q g h : Term} (he : Slot e) (hl : Slot l) (hr : Slot r)
    (hp : Slot p) (hq : Slot q) (hg : Slot g) (hh : Slot h) : Valid (fields e l r p q g h) := by
  intro i
  unfold fields
  change Slot _
  split_ifs <;> assumption

theorem fill (e l r p q g h : Term) :
    ev (fields e l r p q g h) start =
      pad 25 (cell (panel e l p g)) ⋄ cell (panel e r q h) := by rfl

variable {α β : Type} [DecidableEq α] [DecidableEq β] (d : Device α β)
local notation "Key" => Desc.Tag α β

theorem tailP (op : Bool) (i : Key) :
    ∃ a, Slot a ∧ pulse d.slots op (d.rank op i) = pair s a := by
  have sm := d.toCodebook.lt op i
  have ge : 2 ≤ pulseLength d.slots op (d.rank op i) := by
    unfold pulseLength readPhase
    split <;> omega
  unfold pulse
  generalize pulseLength d.slots op (d.rank op i) = n at *
  obtain ⟨n,rfl⟩ : ∃ k, n=k+1+1 := ⟨n-2,by omega⟩
  exact ⟨_,⟨(plainCell nf_s).padAll (n+1),by intro z; cases z⟩,rfl⟩

def shared := pad 18 (cell d.zero)

theorem panelForm (i : Key) {x : Term} (hx : Plain x) :
    ∃ t p g, Slot t ∧ Slot p ∧ Slot g ∧ d.base i x = panel (shared d) t p g := by
  obtain ⟨p,hp,ep⟩ := tailP d false i
  obtain ⟨g,hg,eg⟩ := tailP d true i
  let t := pair (library d.outer) (pad 7 (cell x))
  have ht : Slot t := ⟨d.pLibrary.pairing ((plainCell hx.normal).padAll 7).normal,
    by simp [t,pair]⟩
  refine ⟨t,p,g,ht,hp,hg,?_⟩
  rw [Device.base,Codebook.front,Codebook.ports,ep,eg]
  rfl

theorem initial (q : Mark α) (xs : List β) :
    ∃ t p g, Slot t ∧ Slot p ∧ Slot g ∧
      d.enc (Desc.initial q xs) = panel (shared d) t p g := by
  cases xs with
  | nil => exact panelForm d _ d.pZero
  | cons _ xs => exact panelForm d _ (d.plain (Desc.initial q xs))

theorem representation (x : Tape α β) : ∃ σ, Valid σ ∧ d.seed x = ev σ start := by
  obtain ⟨l,p,g,hl,hp,hg,el⟩ := initial d x.control x.focus
  obtain ⟨r,q,h,hr,hq,hh,er⟩ := initial d x.control x.opposite
  have he : Slot (shared d) := ⟨(plainCell d.pZero.normal).padAll _,by intro z; cases z⟩
  refine ⟨_,fields_valid he hl hr hp hq hg hh,?_⟩
  simp only [Device.seed,Heap.initial,fill,el,er]

theorem silent (x : Tape α β) (i : Nat) :
    lo (Live.HeadOrder.run (d.seed x) i) = some (Live.HeadOrder.run (d.seed x) (i+1)) ∧
    slide (code (Live.HeadOrder.run (d.seed x) i)) = [] ∧
    ¬ beacon <:+: code (Live.HeadOrder.run (d.seed x) i) := by
  obtain ⟨σ,h,e⟩ := representation d x
  rw [e]
  obtain ⟨k,s⟩ := step σ h i
  refine ⟨k,s,?_⟩
  change ¬ mark .stop <:+: _
  rw [← slide_iff,s]
  simp

/-- The bound may depend on the target, but is independent of every
machine, alphabet, input, and even the size of the two directories. -/
theorem bounded {P : Term → Prop} (hp : Regular P) :
    ∃ B, ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (d : Device α β) (x : Tape α β),
      (∃ i, P (Live.HeadOrder.run (d.seed x) i)) →
      ∃ i ≤ B, P (Live.HeadOrder.run (d.seed x) i) := by
  obtain ⟨A,a,f,acc,h⟩ := hp
  let _ := a
  obtain ⟨B,hB⟩ := deadline f acc
  refine ⟨B,?_⟩
  intro α β _ _ d x
  obtain ⟨σ,hs,e⟩ := representation d x
  rw [e]
  simpa only [h] using hB σ hs

end Head
end DepthS
