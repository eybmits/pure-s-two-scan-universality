import ShieldProgressSweep
namespace Live
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
local infixl:70 " ⋄ " => Term.app
variable {a b c d t u v w l r x y : Term}

abbrev Sel := Term → Option Term
def Block (a : Term) (pick : Sel) : Prop := ∀ {t}, Reach a t → pick t = none
def Shrink (p : Sel) : Prop := ∀ {t u}, p t = some u → size u < size t
def Stable (a : Term) (p : Sel) : Prop :=
  ∀ {t u x}, Reach a t → Reach t u → p t = some x → ∃ y, p u = some y ∧ Reach x y
structure Link (a : Term) (pick : Sel) (b : Term) : Prop where
  sound : ∀ {t u}, Reach a t → pick t = some u → Reach b u
  transfer : ∀ f : Shield.Sweep, ∃ n, ∀ k, pick (f.atTime (n+k) a) = some (f.atTime k b)

  stable : Stable a pick

def seqS (p q : Sel) : Sel := fun t => (p t).bind q
infixr:75 " ⊙ₗ " => Live.seqS
def step (side : Bool) : Sel
  | .app l r => if Dark l then some (Shield.pick side l r) else none
  | _ => none
variable {p q : Sel}
theorem Stable.seq {p q : Sel} (ha : Stable a p) (hb : Stable b q)
    (sound : ∀ {t u}, Reach a t → p t = some u → Reach b u) : Stable a (seqS p q) := by
  intro t u x rt ru e
  obtain ⟨v,hv,hx⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨w,hw,rv⟩ := ha rt ru hv
  obtain ⟨y,hy,r⟩ := hb (sound rt hv) rv hx
  exact ⟨y,Option.bind_eq_some_iff.mpr ⟨w,hw,hy⟩,r⟩

theorem Stable.agree {p q : Sel} (ha : Stable a p) (same : ∀ {t}, Reach a t → p t = q t) :
    Stable a q := by
  intro t u x rt ru e
  obtain ⟨y,hy,r⟩ := ha rt ru ((same rt).trans e)
  exact ⟨y,(same (rt.trans ru)).symm.trans hy,r⟩

theorem Link.comp (h : Link a p b) (j : Link b q c) : Link a (seqS p q) c := by
  constructor
  · intro t u rt ok
    obtain ⟨z,hz,k⟩ := Option.bind_eq_some_iff.mp ok
    exact j.sound (h.sound rt hz) k
  · intro f
    obtain ⟨i,hi⟩ := h.transfer f
    obtain ⟨j,hj⟩ := j.transfer f
    exact ⟨i+j,fun k => by rw [Nat.add_assoc,seqS,hi,Option.bind_some,hj]⟩

  · exact Stable.seq h.stable j.stable h.sound

theorem Link.block (h : Link a p b) (j : Block b q) : Block a (seqS p q) := by
  intro t rt
  unfold seqS
  cases e : p t with
  | none => rfl
  | some z => exact j (h.sound rt e)

theorem Block.comp (h : Block a p) (q : Sel) : Block a (seqS p q) := by
  intro t rt
  simp [seqS,h rt]

theorem Link.id (a) : Link a some a := by
  constructor
  · intro t u r k; cases k; exact r
  · exact fun f => ⟨0,fun k => by rw [Nat.zero_add]⟩

  · intro t u x rt ru k; cases k; exact ⟨u,rfl,ru⟩

theorem step_stable (a : Term) (side : Bool) : Stable a (step side) := by
  intro t u x _ r e
  cases t with
  | s => contradiction
  | app l k =>
    rw [step] at e
    split at e
    · rename_i d
      cases e
      obtain ⟨y,z,rfl,hy,hz⟩ := d.cone r
      refine ⟨Shield.pick side y z,?_,?_⟩
      · simp [step,d.future hy]
      · cases side
        · exact hy
        · exact hz
    · contradiction

theorem project (side : Bool) (h : Forced a (l ⋄ r)) (d : Dark l) :
    Link a (step side) (Shield.pick side l r) := by
  constructor
  · intro t u rt ok
    rcases h.cone rt with ⟨cold,_⟩ | live
    · cases t with
      | s => contradiction
      | app x y => simp [step,cold _ _ rfl] at ok
    obtain ⟨x,y,rfl,hx,hy⟩ := d.cone live
    simp only [step,d.future hx,↓reduceIte,Option.some.injEq] at ok
    subst u
    cases side
    · exact hx
    · exact hy
  · intro f
    obtain ⟨n,k⟩ := f.executes h
    refine ⟨n,fun i => ?_⟩
    rw [f.plus,k,f.on_dark _ d,step,ite_eq_left (d.future (f.later _ _))]
    cases side <;> rfl

  · exact step_stable _ _

theorem goPair (side : Bool) (ha : nf a=true) (hb : nf b=true) (hx : nf x=true) (h : Hot a) :
    Link (pair a b ⋄ x) (step side) (Shield.pick side (a ⋄ x) (b ⋄ x)) :=
  project side (force_pair ha hb hx) (h _)

end Live

