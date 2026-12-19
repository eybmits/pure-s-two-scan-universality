import LiveRegular
/-! Compiling the successor selector into one descending walk.
A finite tree automaton supplies lookahead. Each transition either fails
or chooses one child and a new control state, possibly stopping there.
Selectors name the states in the proof. Only a fixed finite list is used. -/
namespace Live.Downward
open TwoScans TwoScans.Term TwoScans.Automata

def Local {X : Type} (f : Term → X) : Prop :=
  ∃ (Q : Type) (_ : FinStates Q) (a : Fold Q) (o : Q → X), ∀ t, o (a.run t) = f t

theorem Local.map {X Y : Type} {f : Term → X} (h : Local f) (g : X → Y) :
    Local (fun t => g (f t)) := by
  obtain ⟨Q,i,a,o,e⟩ := h
  exact ⟨Q,i,a,g ∘ o,fun t => congrArg g (e t)⟩

theorem Local.pair {X Y : Type} {f : Term → X} {g : Term → Y}
    (h : Local f) (j : Local g) : Local (fun t => (f t,g t)) := by
  obtain ⟨Q,i,a,o,e⟩ := h
  obtain ⟨R,k,b,v,d⟩ := j
  exact ⟨Q × R,inferInstance,a.zip b,fun z => (o z.1,v z.2),
    fun t => by simp only [Fold.zip_run,e,d]⟩

theorem Local.const {X : Type} (x : X) : Local (fun _ => x) :=
  ⟨Unit,inferInstance,⟨(),fun _ _ => ()⟩,fun _ => x,fun _ => rfl⟩

theorem Local.test {p : Sel} (h : Simple p) : Local (fun t => (p t).isSome) := by
  obtain ⟨Q,i,a,o,e⟩ := h.defined
  exact ⟨Q,i,a,o,fun t => Bool.eq_iff_iff.mpr (e t)⟩

abbrev Jump := Option (Bool × Option Sel)
def land (t : Term) (j : Jump) : Option Term :=
  match t,j with
  | app l r,some (d,k) => (k.getD some) (Shield.pick d l r)
  | _,_ => none

def Within (L : List Sel) (j : Jump) : Prop :=
  ∀ d p, j = some (d,some p) → p ∈ L

def One (L : List Sel) (p : Sel) : Prop :=
  ∃ j : Term → Jump, Local j ∧ (∀ t, Within L (j t)) ∧ ∀ t, land t (j t) = p t

def Walk (p : Sel) : Prop :=
  Simple p ∧ ∃ L : List Sel, p ∈ L ∧ ∀ q ∈ L, One L q

variable {p q : Sel} {L K : List Sel}

theorem One.mono (h : One L p) (sub : L ⊆ K) : One K p := by
  obtain ⟨j,l,w,e⟩ := h
  exact ⟨j,l,fun t d r eq => sub (w t d r eq),e⟩

theorem One.cond {f : Term → Bool} (k : Local f) (h : One L p) (g : One L q) :
    One L (fun t => if f t then p t else q t) := by
  obtain ⟨j,l,w,e⟩ := h
  obtain ⟨i,m,v,r⟩ := g
  refine ⟨fun t => if f t then j t else i t,
    (k.pair (l.pair m)).map (fun z => if z.1 then z.2.1 else z.2.2),?_,?_⟩
  · intro t; dsimp only; split <;> first | apply w | apply v
  · intro t; dsimp only; split <;> first | apply e | apply r

theorem One.thenS (h : One L p) (hq : q ∈ K) (sub : L.map (fun v => v ⊙ₗ q) ⊆ K) :
    One K (p ⊙ₗ q) := by
  obtain ⟨j,l,w,e⟩ := h
  let finish (a : Option Sel) : Sel := match a with
    | none => q
    | some v => v ⊙ₗ q
  let g (z : Jump) := z.map (fun a => (a.1,some (finish a.2)))
  refine ⟨_,l.map g,?_,?_⟩
  · intro t d r eq
    cases a : j t with
    | none => simp [g,a] at eq
    | some z =>
      rcases z with ⟨b,_|v⟩
      · simp [g,a,finish] at eq; exact eq.2 ▸ hq
      · simp [g,a,finish] at eq
        exact eq.2 ▸ sub (List.mem_map.mpr ⟨v,w t b v a,rfl⟩)
  · intro t
    rw [seqS,← e]
    cases j t with
    | none => cases t <;> rfl
    | some z => rcases z with ⟨b,_|v⟩ <;> cases t <;> rfl

theorem One.fail : One L (fun _ => none) :=
  ⟨_,Local.const (none : Jump),(by intro _ _ _ e; cases e),fun t => by cases t <;> rfl⟩
theorem Walk.fail : Walk (fun _ => none) :=
  ⟨Simple.fail,[fun _ => none],List.mem_singleton_self _,by simp [One.fail]⟩

theorem Walk.step (d : Bool) : Walk (Live.step d) := by
  let : FinStates StarlingAlgebra.State := ⟨StarlingAlgebra.states,StarlingAlgebra.member⟩
  let alg : Fold StarlingAlgebra.State := ⟨0,StarlingAlgebra.mul⟩
  have e (t) : alg.run t = Shield.color t := by
    induction t with
    | s => rfl
    | app l r ih jh => rw [Fold.run,ih,jh]; rfl
  let f := alg.extend false (fun l _ => decide (l.1 = 34))
  let j (t) : Jump := if (f.run t).2 then some (d,none) else none
  refine ⟨Simple.step _,[Live.step d],List.mem_singleton_self _,?_⟩
  intro q hq
  obtain rfl := List.mem_singleton.mp hq
  refine ⟨j,⟨_,inferInstanceAs (FinStates (StarlingAlgebra.State × Bool)),f,
    fun z => if z.2 then some (d,none) else none,fun _ => rfl⟩,?_,?_⟩
  · intro t a b h; unfold j at h; split at h <;> simp at h
  · intro t
    cases t with
    | s => rfl
    | app l r =>
      have k : (f.run (app l r)).2 = decide (Shield.Dark l) := by
        change decide ((f.run l).1 = 34) = _
        rw [show (f.run l).1 = alg.run l from Fold.extend_base ..,e]
        rfl
      by_cases h : Shield.Dark l <;> simp [j,k,h,land,Live.step]

theorem Walk.seq (h : Walk p) (g : Walk q) : Walk (p ⊙ₗ q) := by
  obtain ⟨hp,A,pa,ha⟩ := h
  obtain ⟨hq,B,qb,hb⟩ := g
  let f (v : Sel) := v ⊙ₗ q
  refine ⟨hp.seq hq,A.map f ++ B,List.mem_append_left _ (List.mem_map.mpr ⟨p,pa,rfl⟩),?_⟩
  intro v hv
  rcases List.mem_append.mp hv with u|u
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp u
    exact (ha w hw).thenS (List.mem_append_right _ qb) (List.subset_append_left ..)
  · exact (hb v u).mono (List.subset_append_right ..)

private theorem combine {r : Sel} (h : Walk p) (g : Walk q) (hr : Simple r)
    (build : ∀ L, One L p → One L q → One L r) : Walk r := by
  obtain ⟨_,A,pa,ha⟩ := h
  obtain ⟨_,B,qb,hb⟩ := g
  let L := r :: (A ++ B)
  have x (v) (hv : v ∈ A) := (ha v hv).mono (K:=L)
    (fun _ m => List.mem_cons_of_mem _ (List.mem_append_left _ m))
  have y (v) (hv : v ∈ B) := (hb v hv).mono (K:=L)
    (fun _ m => List.mem_cons_of_mem _ (List.mem_append_right _ m))
  refine ⟨hr,L,List.mem_cons_self ..,?_⟩
  intro v hv
  rcases List.mem_cons.mp hv with rfl|u
  · exact build _ (x _ pa) (y _ qb)
  · exact (List.mem_append.mp u).elim (x v) (y v)

theorem Walk.guard (h : Walk p) (g : Walk q) :
    Walk (fun t => if (p t).isSome then q t else none) :=
  combine h g (h.1.guard g.1) (fun _ _ b => One.cond (Local.test h.1) b One.fail)

theorem Walk.alt (h : Walk p) (g : Walk q) : Walk (Flow.alt p q) := by
  apply combine h g (h.1.alt g.1)
  intro L a b
  have eq : Flow.alt p q = fun t => if (p t).isSome then p t else q t := by
    funext t; unfold Flow.alt; cases p t <;> rfl
  rw [eq]
  exact One.cond (Local.test h.1) a b

theorem Walk.loop (h : Walk p) (g : Walk q) (shr : Shrink q) : Walk (Live.loop p q) := by
  obtain ⟨hp,A,pa,ha⟩ := h
  obtain ⟨hq,B,qb,hb⟩ := g
  let r := Live.loop p q
  let f (v : Sel) := v ⊙ₗ r
  let L := r :: (A ++ B.map f)
  have x (v) (hv : v ∈ A) := (ha v hv).mono (K:=L)
    (fun _ m => List.mem_cons_of_mem _ (List.mem_append_left _ m))
  have y (v) (hv : v ∈ B) : One L (f v) := (hb v hv).thenS (List.mem_cons_self ..)
    (fun _ m => List.mem_cons_of_mem _ (List.mem_append_right _ m))
  have eq : r = fun t => if (p t).isSome then p t else f q t := by
    funext t
    cases i : p t with
    | some a => unfold r; rw [Live.loop,i]; rfl
    | none =>
      cases j : q t with
      | none => simp [f,r,loop_stop j,i,seqS,j]
      | some a => exact (loop_go i j shr).trans (by simp [f,r,seqS,j])
  refine ⟨hp.loop hq shr,L,List.mem_cons_self ..,?_⟩
  intro v hv
  rcases List.mem_cons.mp hv with e|u
  · rw [e,eq]; exact One.cond (Local.test hp) (x _ pa) (y _ qb)
  rcases List.mem_append.mp u with m|m
  · exact x v m
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp m
  exact y _ hw
open Flow

private theorem along (path : List Bool) (h : Walk p) : Walk (route path ⊙ₗ p) := by
  induction path with
  | nil => exact h
  | cons i path ih =>
    rw [route,seq_assoc]
    exact Walk.seq (Walk.step _) ih

theorem path_ok (i : Bool) (is : List Bool) : Walk (route (i::is)) := by
  induction is generalizing i with
  | nil =>
    have e : route [i] = step i := by
      funext t
      simp [route,seqS]
    rw [e]
    exact Walk.step _
  | cons j js ih => exact Walk.seq (Walk.step _) (ih j)

private theorem gate_ok (i : Nat) : Walk (take i) :=
  Walk.guard
    (Walk.seq (Walk.seq (Walk.step _) (Walk.seq (Walk.step _)
      (Walk.seq (Walk.step _) (Walk.step _))))
      (Walk.seq (along _ (Walk.seq (Walk.step _) (Walk.step _))) (Walk.step _)))
    (Walk.step _)

theorem bank_ok (n : Nat) (h : Walk p) : Walk (select n p) := by
  induction n with
  | zero => exact Walk.fail
  | succ _ ih => exact Walk.alt (Walk.seq (Walk.step _) h) (Walk.seq (Walk.step _) ih)

theorem router_ok (n m : Nat) (seg : List Bool) : Walk (switchOut n m seg) :=
  bank_ok m (Walk.seq
    (along _ (Walk.seq (Walk.step _) (Walk.step _)))
    (Walk.seq (Walk.step _) (Walk.step _)))

theorem walk_drive (n m : Nat) : Walk (drive n m) :=
  Walk.seq (router_ok _ _ _) (Walk.seq (router_ok _ _ _)
    (Walk.seq (Walk.step _) (Walk.seq (Walk.step _)
      (Walk.seq (Walk.step _) (Walk.step _)))))

theorem walk_unpack : Walk unpack :=
  Walk.seq (Walk.seq (Walk.step _) (Walk.step _))
    (Walk.seq (Walk.step _) (Walk.step _))
theorem walk_v : Walk toV := Walk.seq walk_unpack (Walk.step _)
theorem walk_u : Walk toU :=
  Walk.seq walk_unpack (Walk.seq (Walk.step _) (Walk.seq (Walk.step _) (Walk.step _)))
theorem walk_cell : Walk toCell :=
  Walk.seq walk_unpack (Walk.seq (Walk.step _) (Walk.seq (Walk.step _) (Walk.step _)))

theorem walk_library : Walk library :=
  Walk.loop (Walk.seq (gate_ok _) (Walk.step _))
    (Walk.seq (gate_ok _) walk_v) (Shrink.thenS (small _) shrink_v)

theorem walk_pop : Walk popS :=
  Walk.loop (Walk.alt (Walk.seq (gate_ok _) (Walk.step _))
    (Walk.seq (gate_ok _) walk_cell)) (Walk.seq (gate_ok _) walk_u)
      (Shrink.thenS (small _) shrink_u)

theorem walk_continue : Walk continueS :=
  Walk.alt (Walk.seq (gate_ok _) walk_cell)
    (Walk.alt (Walk.seq (gate_ok _) (Walk.seq walk_v
      (Walk.seq walk_library (Walk.step _))))
      (Walk.seq (gate_ok _) (Walk.seq walk_u walk_pop)))

theorem walk_seek : Walk seek :=
  Walk.seq (Walk.step _) (Walk.seq (Walk.step _) (Walk.seq (Walk.step _)
    (Walk.seq (Walk.step _) (Walk.seq walk_library (Walk.step _)))))

theorem walk_successor (n m : Nat) : Walk (successor n m) :=
  Walk.seq (Walk.step _) (Walk.seq walk_seek (Walk.seq (walk_drive n m) walk_continue))

theorem walk_bell (ports : List Nat) : Walk (bell ports) := by
  induction ports with
  | nil => exact Walk.fail
  | cons i is ih =>
    have h : Walk (route (alarmPath i)) := path_ok true
      ([true,true,true,false,false,false] ++ hops segV i ++ [false,true,true])
    exact Walk.alt h ih

end Live.Downward
