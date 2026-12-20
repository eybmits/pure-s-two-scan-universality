import DepthRawGraph

/-! Any inclusion of finite views can be interpolated by a genuine S
path adding at most one history per step, between chosen representatives.
This does not require that the original reduct itself can do so. -/
namespace Live.Branch.Raw
open TwoScans TwoScans.Term
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
open DepthS.Branch (Machine₂)
open DepthS.Branch.Machine₂ (point)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable {s₀ t u v : Term} {w : History} {d : Bool}

abbrev Front := DepthS.Branch.Cut

def front : Cut → Front
  | .empty => .empty
  | .node l r => .node (front l) (front r)

def cut : Front → Cut
  | .empty => .empty
  | .node l r => .node (cut l) (cut r)

theorem ext (c : Front) (w : History) : (cut c).seen w ↔ c.contains w=true := by
  induction c generalizing w with
  | empty => simp [cut,Cut.seen,DepthS.Branch.Cut.contains]
  | node l r ih jh =>
    cases w with
    | nil => exact iff_of_true trivial rfl
    | cons b w => cases b; exact ih w; exact jh w

theorem roundtrip (c : Cut) : cut (front c)=c := by
  induction c with
  | empty => rfl
  | node l r ih jh => simp [front,cut,ih,jh]

def atomic (a : Tags Q Γ) (t u : Term) :=
  Step t u ∧ ∀ w v, change a t u w → change a t u v → w=v

abbrev Many (a : Tags Q Γ) := Relation.ReflTransGen (atomic a)

variable (a : Tags Q Γ) (δ : Rules Q Γ) (blank : Γ) (x : Tape Q Γ)
variable {c e : Front}

theorem between {P : Term → Term → Prop}
    (r : Reach t u) (k : ∀ i j, Reach t i → Step i j → Reach j u → P i j) :
    Relation.ReflTransGen P t u := by
  induction r with
  | refl => exact .refl
  | tail h s ih =>
    exact (ih (fun _ _ g b f => k _ _ g b (f.tail s))).tail (k _ _ h s .refl)

noncomputable def target (c : Front) := realize a δ blank x (cut c)
theorem at_target (c : Front) : Reach (seed a δ blank x) (target a δ blank x c) :=
  realize_reach a δ blank x _

theorem observes (i : c.contains []=true) (w : History) :
    view a (target a δ blank x c) w ↔ c.contains w=true :=
  (realize_visible a δ blank x ((ext c []).mpr i) w).trans (ext c w)

theorem atomic_add (i : c.contains []=true) (f : DepthS.Branch.Cut.Add c w e) :
    Many a (target a δ blank x c) (target a δ blank x e) := by
  have one (v : History) : (cut e).seen v ↔ (cut c).seen v ∨ v=w := by
    rw [ext,ext,f.exact]
    rw [Bool.or_eq_true,decide_eq_true_eq,or_comm,show w=v ↔ v=w from eq_comm]
  have c₀ := (ext c []).mpr i
  obtain ⟨g,b⟩ := single a δ blank x c₀ ((one []).mpr (.inl c₀)) one
  apply between g
  intro l r k s p
  have uniq (v : History) (m : change a l r v) : v=w := by
    have old : (cut c).seen v → view a l v := by
      intro h
      rcases b l k (.head s p) with z|z
      · exact (congrFun z _).mpr h
      · exact (congrFun z _).mpr ((one _).mpr (.inl h))
    have latest : (cut e).seen v := by
      rcases b r (k.tail s) p with z|z
      · exact (one _).mpr (.inl ((congrFun z _).mp m.2))
      · exact (congrFun z _).mp m.2
    exact ((one v).mp latest).resolve_left (fun h => m.1 (old h))
  exact ⟨s,fun v q h k => (uniq v h).trans (uniq q k).symm⟩

theorem interpolate (i : c.contains []=true) (sub : DepthS.Branch.Cut.Includes c e) :
    Many a (target a δ blank x c) (target a δ blank x e) := by
  have k := DepthS.Branch.Cut.grows_iff.mpr sub
  clear sub
  induction k with
  | refl => exact .refl
  | tail h s ih =>
    obtain ⟨w,f⟩ := s
    exact ih.trans (atomic_add a δ blank x (DepthS.Branch.Cut.grows_iff.mp h [] i) f)

open DepthS.Branch.Cut (bud)

theorem initial_only (w : History) : view a (seed a δ blank x) w ↔ w=[] := by
  constructor
  · intro h
    have k := visible_mono a δ blank x .refl (at_target a δ blank x bud) w h
    have r := (observes a δ blank x (c:=bud) rfl w).mp k
    cases w with
    | nil => rfl
    | cons b w => cases b <;> simp [bud,DepthS.Branch.Cut.contains] at r
  · rintro rfl; rfl

theorem enter : Many a (seed a δ blank x) (target a δ blank x bud) := by
  apply between (at_target a δ blank x bud)
  intro l r k s p
  have off (w : History) (h : change a l r w) : False := by
    have read := visible_mono a δ blank x (k.tail s) p w h.2
    have z := (observes a δ blank x (c:=bud) rfl w).mp read
    cases w with
    | nil => exact h.1 rfl
    | cons b w => cases b <;> simp [bud,DepthS.Branch.Cut.contains] at z
  exact ⟨s,fun w _ h _ => (off w h).elim⟩

theorem start (i : c.contains []=true) : Many a (seed a δ blank x) (target a δ blank x c) :=
  (enter a δ blank x).trans (interpolate a δ blank x (c:=bud) rfl
    (DepthS.Branch.Cut.initial_le (by intro h; rw [h] at i; contradiction)))

theorem represent (t : Term) :
    ∃ c : Front, c.contains []=true ∧ ∀ w, view a t w ↔ c.contains w=true := by
  obtain ⟨c,k,f⟩ := finite_cut a.items.length (width a) t
  refine ⟨front c,(ext _ _).mp (by rwa [roundtrip]),fun w => ?_⟩
  rw [← ext,roundtrip,view,f]

end Live.Branch.Raw
