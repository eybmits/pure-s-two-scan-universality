import DepthRawFrame

/-! Exact graph equality for one decoder and arbitrary finite dimensions.
No predicate here restricts which S redex may be contracted. -/
namespace Live.Branch.Raw.Uniform
open TwoScans TwoScans.Term
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
open DepthS.Branch (Machine₂)
open DepthS.Branch.Machine₂ (point)
variable {q k : Nat}
variable {s₀ t u v : Term} {w : History} {d : Bool}
open DirectMemory.Compiled (markerNat)
open TwoScans.Frames (nf)
open DepthS.Branch (stem)

def input {q k : Nat} (m : Machine₂ (Letters q) (Letters k)) (x : Tape (Letters q) (Letters k)) :=
  wrap q k (seed (keys q k) m.delta m.blank x)

/-- Compare the two labelled images of an ordinary S contraction. A step
may contribute several edges. The strict variant counts singleton changes. -/
def event (t u : Term) (w : History) := ¬present t w ∧ present u w

def arc (s₀ : Term) (strict : Bool) (y : Label) (b : Bool) (z : Label) :=
  ∃ t u w, Reach s₀ t ∧ Step t u ∧ event t u (w++[b]) ∧
    readAt u w=some y ∧ readAt u (w++[b])=some z ∧
    (strict=true → readAt t w=some y ∧ ∀ v, event t u v → v=w++[b])

theorem event_iff (q k : Nat) (t u : Term) (w : History) :
    event (wrap q k t) (wrap q k u) w ↔ change (keys q k) t u w := by
  rw [event,change,location,location]

variable (m : Machine₂ (Letters q) (Letters k)) (zero : m.blank=default)
variable (x : Tape (Letters q) (Letters k))

def state (w : History) := Label.of q k (m.walk (point x) w)

theorem at_initial (t : Term) (r : Reach (input m x) t) (w : History) :
    present t w ↔ view (keys q k) (payload t) w := by
  obtain ⟨z,rfl,_⟩ := unwrap_reach r
  exact location _ _ _ _

include zero in
theorem sound_all (r : Reach (input m x) t) (v : present t w) :
    readAt t w=some (state m x w) := by
  obtain ⟨z,rfl,kz⟩ := unwrap_reach r
  rw [reads,read _ x m zero kz ((location _ _ _ _).mp v)]
  rfl

theorem ancestor (r : Reach (input m x) t) (w l : History)
    (v : present t (w++l)) : present t w := by
  obtain ⟨z,rfl,_⟩ := unwrap_reach r
  obtain ⟨c,_,e⟩ := represent (keys q k) z
  exact (location _ _ _ _).mpr ((e _).mpr (c.prefix w l ((e _).mp ((location _ _ _ _).mp v))))

include zero in
theorem graph (strict : Bool) (y : Label) (b : Bool) (z : Label) :
    arc (input m x) strict y b z ↔
      ∃ w, y=state m x w ∧ z=Label.of q k (m.move (m.walk (point x) w) b) := by
  constructor
  · rintro ⟨i,j,w,r,e,⟨_,v⟩,p,g,_⟩
    refine ⟨w,Option.some.inj (p.symm.trans (sound_all m zero x (r.tail e)
      (ancestor m x (r.tail e) w [b] v))),?_⟩
    have eq := Option.some.inj (g.symm.trans (sound_all m zero x (r.tail e) v))
    rw [eq,state,← m.point_path zero,← follow_path,follow_snoc,
      m.point_step zero,follow_path,m.point_path zero]
  · rintro ⟨w,rfl,rfl⟩
    obtain ⟨i,j,v,r,e,g,src,dst,single⟩ := (Raw.graph (keys q k) x m zero strict
      (m.walk (point x) w) b (m.move (m.walk (point x) w) b)).mpr ⟨⟨w,rfl⟩,rfl⟩
    refine ⟨wrap q k i,wrap q k j,v,wrap_reach r,wrap_move e,(event_iff ..).mpr g,
      by rw [reads,src]; rfl,by rw [reads,dst]; rfl,fun h => ?_⟩
    obtain ⟨p,o⟩ := single h
    refine ⟨by rw [reads,p]; rfl,fun u k => ?_⟩
    obtain ⟨no,yes⟩ := (event_iff ..).mp k
    exact ((o u).mp yes).resolve_left no

theorem downstream (r : Reach (input m x) t) (off : ¬present t w) :
    ∃ i j, Reach t i ∧ Step i j ∧ event i j w := by
  obtain ⟨z,rfl,kz⟩ := unwrap_reach r
  obtain ⟨i,j,p,e,g⟩ := later (keys q k) m.delta m.blank x kz
    (fun h => off ((location _ _ _ _).mpr h))
  exact ⟨_,_,wrap_reach p,wrap_move e,(event_iff ..).mpr g⟩

def only (t : Term) (w : History) := ∀ v, present t v ↔ v <+: w

include zero in
theorem lift_path (β : Nat → Bool) :
    ∃ (g : Nat → Term) (j : Nat → Nat), Path (input m x) g ∧ StrictMono j ∧
      (∀ i w v, event (g i) (g (i+1)) w → event (g i) (g (i+1)) v → w=v) ∧
      ∀ n, only (g (j n)) (stem β n) ∧ only (g (j n+1)) (stem β (n+1)) ∧
        readAt (g (j n)) (stem β n)=some (state m x (stem β n)) ∧
        readAt (g (j n+1)) (stem β (n+1))=some (state m x (stem β (n+1))) := by
  obtain ⟨g,f,p,i,u,s⟩ := config_paths (keys q k) x m zero β
  refine ⟨fun i => wrap q k (g i),f,wrapped_path p,i,fun n w v a b =>
    (u n).2 w v ((event_iff ..).mp a) ((event_iff ..).mp b),fun n => ?_⟩
  obtain ⟨l,r,a,b⟩ := s n
  exact ⟨fun v => (location ..).trans (l v),fun v => (location ..).trans (r v),
    by rw [reads,a]; rfl, by rw [reads,b]; rfl⟩

end Live.Branch.Raw.Uniform
