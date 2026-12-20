import BranchExact
import DepthBisim

/-! No choice of redex is prescribed here. On every ordinary S edge,
record all new child histories and their physical tape configurations.
The graph of events is unchanged if one counts only isolated additions. -/
namespace Live.Branch.Raw
open TwoScans TwoScans.Term
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
open DepthS.Branch (Machine₂)
open DepthS.Branch.Machine₂ (point)
abbrev History := List Bool
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable {s₀ t u v : Term} {w : History} {d : Bool}

theorem first_change {P : Term → Prop} (r : Reach t u) (a : ¬P t) (b : P u) :
    ∃ i j, Reach t i ∧ Step i j ∧ Reach j u ∧ ¬P i ∧ P j := by
  induction r with
  | refl => contradiction
  | @tail z y p e ih =>
    by_cases h : P z
    · obtain ⟨i,j,m,s,k,f,g⟩ := ih h
      exact ⟨i,j,m,s,k.tail e,f,g⟩
    · exact ⟨_,_,p,e,.refl,h,b⟩

def view (a : Tags Q Γ) := visible a.items.length (width a)

def change (a : Tags Q Γ) (t u : Term) (w : History) :=
  ¬view a t w ∧ view a u w

def alone (a : Tags Q Γ) (t u : Term) (w : History) :=
  ∀ v, view a u v ↔ view a t v ∨ v=w

variable (a : Tags Q Γ) (δ : Rules Q Γ) (blank : Γ) (x : Tape Q Γ)

/-- A missing word always has a first occurrence on an actual Step
edge downstream, even from a reduct obtained by arbitrary steps. -/
theorem later (rt : Reach (seed a δ blank x) t) (no : ¬view a t w) :
    ∃ i j, Reach t i ∧ Step i j ∧ change a i j w := by
  obtain ⟨u,r,k⟩ := cofinal a δ blank x rt [w]
  have y := (read_visible a δ blank x (rt.trans r) w).mpr (k w (by simp))
  obtain ⟨i,j,p,e,_,f,g⟩ := first_change (P:=fun z => view a z w) r no y
  exact ⟨i,j,p,e,f,g⟩

theorem isolated {c : Cut} (k : c.seen w) (b : Bool) (fresh : ¬c.seen (w++[b])) :
    ∃ i j, Reach (realize a δ blank x c) i ∧ Step i j ∧
      view a i=c.seen ∧ change a i j (w++[b]) ∧ alone a i j (w++[b]) := by
  obtain ⟨l,hl,add,r,_,_,between⟩ := local_extension a δ blank x k b
  have off : ¬view a (realize a δ blank x c) (w++[b]) :=
    fun h => fresh ((realize_visible a δ blank x (Cut.root k) _).mp h)
  have on_ : view a (realize a δ blank x l) (w++[b]) :=
    (realize_visible a δ blank x hl _).mpr ((add _).mpr (.inr rfl))
  obtain ⟨i,j,p,e,q,f,g⟩ :=
    first_change (P:=fun z => view a z (w++[b])) r off on_
  have h : view a i=c.seen := by
    rcases between i p (.head e q) with h|h
    · exact h
    · exact (f ((congrFun h _).mpr ((add _).mpr (.inr rfl)))).elim
  have h' : view a j=l.seen := by
    rcases between j (p.tail e) q with z|z
    · exact (fresh ((congrFun z _).mp g)).elim
    · exact z
  exact ⟨i,j,p,e,h,⟨f,g⟩,fun v => by rw [h,h',add]⟩

variable [Inhabited Γ]
local notation "Vertex" => Turing.TM0.Cfg Γ Q

def vertex (a : Tags Q Γ) (t : Term) (w : History) :=
  (inspect a w t).map point

/-- This predicate has no simulated transition function or scheduler.
For a batch, read both endpoints in the target. For an isolated event,
the parent was already present and is read from the source as well. -/
def edge (a : Tags Q Γ) (s₀ : Term) (strict : Bool) (y : Vertex) (b : Bool) (z : Vertex) :=
  ∃ t u w, Reach s₀ t ∧ Step t u ∧ change a t u (w++[b]) ∧
    vertex a u w=some y ∧ vertex a u (w++[b])=some z ∧
    (strict=true → vertex a t w=some y ∧ alone a t u (w++[b]))

variable (m : Machine₂ Q Γ) (zero : m.blank=default)
omit [DecidableEq Q] [DecidableEq Γ] [Inhabited Γ] in
theorem follow_path (w : History) : follow m.delta m.blank x w=m.path x w := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih => exact ih _

include zero in
theorem read (r : Reach (seed a m.delta m.blank x) t) (k : view a t w) :
    vertex a t w=some (m.walk (point x) w) := by
  unfold vertex
  rw [(read_visible _ _ _ _ r w).mp k,follow_path,Option.map_some,m.point_path zero]

include zero in
theorem graph (strict : Bool) (y : Vertex) (b : Bool) (z : Vertex) :
    edge a (seed a m.delta m.blank x) strict y b z ↔
      (∃ w, m.walk (point x) w=y) ∧ m.move y b=z := by
  constructor
  · rintro ⟨i,j,w,r,e,⟨_,v⟩,p,q,_⟩
    obtain ⟨s,h,hy⟩ := Option.map_eq_some_iff.mp p
    have eq := sound a m.delta m.blank x (r.tail e) h
    subst s
    subst y
    rw [follow_path,m.point_path zero] at *
    refine ⟨⟨w,rfl⟩,?_⟩
    unfold vertex at q
    rw [(read_visible _ _ _ _ (r.tail e) _).mp v,follow_snoc,Option.map_some,
      m.point_step zero,follow_path,m.point_path zero] at q
    exact Option.some.inj q
  · rintro ⟨⟨w,rfl⟩,rfl⟩
    obtain ⟨c,hc,fresh⟩ : ∃ c : Cut, c.seen w ∧ ¬c.seen (w++[b]) := by
      induction w with
      | nil =>
        refine ⟨.node .empty .empty,trivial,?_⟩
        cases b <;> exact id
      | cons d w ih =>
        obtain ⟨c,k,f⟩ := ih
        cases d
        · exact ⟨.node c .empty,k,f⟩
        · exact ⟨.node .empty c,k,f⟩
    obtain ⟨i,j,p,e,g,xtra,h⟩ := isolated a m.delta m.blank x hc b fresh
    have r := (realize_reach a m.delta m.blank x c).trans p
    have k : view a i w := (congrFun g w).mpr hc
    have q := read a x m zero r k
    refine ⟨i,j,w,r,e,xtra,read a x m zero (r.tail e) ((h w).mpr (.inl k)),?_,fun _ => ⟨q,h⟩⟩
    unfold vertex
    rw [(read_visible _ _ _ _ (r.tail e) _).mp xtra.2,follow_snoc,Option.map_some,
      m.point_step zero,follow_path,m.point_path zero]

end Live.Branch.Raw
