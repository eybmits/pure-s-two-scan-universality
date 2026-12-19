import DecodedGraph
import DirectPost

/-!
Arbitrary finite lists of write-and-move alternatives, with stationary
writes allowed. A source action has the label (row index, direction).
The binary code for one action is (10)^i 00 for stay, (10)^i 010 for
left, and (10)^i 011 for right. The bits provide the direction and
displacement to the observer without the transition table. At boundaries
DirectPost.view removes the previous direction and trailing blank padding.
-/

namespace Shield.FiniteBranching
open DirectMemory MultiwayFork
open MultiwayProduct (History)
open TwoScans
open MultiwayObstruction (Reach)

variable {Q Γ : Type} [Inhabited Γ] {N : Nat}


abbrev Dir := Option Bool
abbrev Act := Nat × Dir
abbrev Config (Q Γ : Type) [Inhabited Γ] := Q × Turing.Tape Γ

structure Rule (Q Γ : Type) where
  state : Q
  write : Γ
  dir : Dir

structure Table (Q Γ : Type) (N : Nat) where
  row : Q → Γ → List (Rule Q Γ)
  bound : ∀ q a, (row q a).length ≤ N+1

def motion (d : Dir) (t : Turing.Tape Γ) :=
  match d with
  | none => t
  | some b => t.move (if b then .right else .left)

def applyRow (r : List (Rule Q Γ)) (t : Turing.Tape Γ) (a : Act) : Option (Config Q Γ) := do
  let i ← r[a.1]?
  if i.dir = a.2 then some (i.state,motion i.dir (t.write i.write)) else none

def next (M : Table Q Γ N) (c : Config Q Γ) (a : Act) :=
  applyRow (M.row c.1 c.2.head) c.2 a

def path (M : Table Q Γ N) (c : Config Q Γ) : List Act → Option (Config Q Γ)
  | [] => some c
  | a::w => (next M c a).bind (fun c' => path M c' w)

inductive Phase (N : Nat)
  | pick (i : Fin (N+1))
  | back (i : Fin (N+1))
  | confirm (d : Dir)
  | finish (d : Bool)
  deriving DecidableEq

abbrev Ctrl (Q : Type) (N : Nat) := Q × Phase N

def binary (M : Table Q Γ N) : Choices (Ctrl Q N) Γ
  | b, (q,.pick i), a =>
    let r := M.row q a
    if b then
      if h : i.val+1 < r.length then
        some ⟨(q,.back ⟨i.val+1,lt_of_lt_of_le h (M.bound q a)⟩),a,true⟩
      else none
    else
      r[i.val]?.map fun z => ⟨(z.state,.confirm z.dir),z.write,true⟩
  | b, (q,.back i), a =>
    if b then none else some ⟨(q,.pick i),a,false⟩
  | b, (q,.confirm none), a =>
    if b then none else some ⟨(q,.pick 0),a,false⟩
  | b, (q,.confirm (some d)), a =>
    if b then some ⟨(q,.finish d),a,false⟩ else none
  | b, (q,.finish d), a =>
    if b = d then some ⟨(q,.pick 0),a,d⟩ else none

def choose : Nat → Dir → History
  | 0, none => [false,false]
  | 0, some d => [false,true,d]
  | n+1, d => true :: false :: choose n d

def code (a : Act) := choose a.1 a.2
def encode (w : List Act) : History := w.flatMap code

def step (δ : Choices Q Γ) (c : Config Q Γ) (b : Bool) : Option (Config Q Γ) :=
  (δ b c.1 c.2.head).map fun i =>
    (i.nextState,(c.2.write i.write).move (if i.moveRight then .right else .left))

def walk (δ : Choices Q Γ) (c : Config Q Γ) : History → Option (Config Q Γ)
  | [] => some c
  | b::w => (step δ c b).bind (fun y => walk δ y w)

def lift (t : Tape Q Γ) : Config Q Γ := (t.control.state,DirectPost.view t)

theorem one (δ : Choices Q Γ) (t : Tape Q Γ) (b : Bool) :
    step δ (lift t) b = (Heap.tapeStep (δ b) default t).map lift := by
  unfold step Heap.tapeStep
  change (δ b t.control.state (t.focus.head?.getD default)).map _ = _
  cases δ b t.control.state (t.focus.head?.getD default) with
  | none => rfl
  | some i =>
    simp only [Option.map_some,lift,DirectPost.view_advance]
    rfl

theorem walk_iff (δ : Choices Q Γ) (x : Tape Q Γ) (w : History) (y : Config Q Γ) :
    walk δ (lift x) w = some y ↔ ∃ z, Run δ default x w z ∧ lift z = y := by
  induction w generalizing x with
  | nil =>
    constructor
    · intro e; exact ⟨x,.nil x,Option.some.inj e⟩
    · rintro ⟨z,r,eq⟩; cases r; exact congrArg some eq
  | cons b w ih =>
    rw [walk,one]
    cases h : Heap.tapeStep (δ b) default x with
    | none =>
      constructor
      · intro e; contradiction
      · rintro ⟨z,r,eq⟩
        cases r with
        | cons _ e _ => rw [h] at e; contradiction
    | some v =>
      change walk δ (lift v) w = some y ↔ _
      rw [ih]
      constructor
      · rintro ⟨z,r,eq⟩; exact ⟨z,.cons b h r,eq⟩
      · rintro ⟨z,r,eq⟩
        cases r with
        | cons _ e rest => rw [h] at e; cases e; exact ⟨_,rest,eq⟩

theorem walk_append (δ : Choices Q Γ) (x : Config Q Γ) (w v : History) :
    walk δ x (w ++ v) = (walk δ x w).bind (fun c => walk δ c v) := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    rw [List.cons_append,walk,walk]
    cases step δ x b with
    | none => rfl
    | some y => exact ih y

def pick (i : Fin (N+1)) (c : Config Q Γ) : Config (Ctrl Q N) Γ :=
  ((c.1,.pick i),c.2)

def ready (c : Config Q Γ) : Config (Ctrl Q N) Γ := pick 0 c

theorem fire (M : Table Q Γ N) (i : Fin (N+1)) (c : Config Q Γ) (d : Dir) :
    walk (binary M) (pick i c) (choose 0 d) =
      (applyRow (M.row c.1 c.2.head) c.2 (i.val,d)).map (ready (N:=N)) := by
  rcases c with ⟨q,t⟩
  cases h : (M.row q t.head)[i.val]? with
  | none =>
    cases d <;> simp [walk,step,pick,binary,h,choose,applyRow]
  | some row =>
    rcases row with ⟨q',w,d'⟩
    cases d <;> cases d' <;>
      simp [walk,step,pick,binary,h,choose,applyRow,motion,ready,
        Turing.Tape.move_right_left]
    rename_i a b
    cases a <;> cases b <;> rfl


theorem skip (M : Table Q Γ N) (i : Fin (N+1)) (c : Config Q Γ) :
    walk (binary M) (pick i c) [true,false] =
      if h : i.val + 1 < (M.row c.1 c.2.head).length then
        some (pick ⟨i.val + 1,lt_of_lt_of_le h (M.bound _ _)⟩ c : Config (Ctrl Q N) Γ)
      else none := by
  rcases c with ⟨q,t⟩
  by_cases h : i.val + 1 < (M.row q t.head).length <;>
    simp [walk,step,pick,binary,h]

theorem choose_exact (M : Table Q Γ N) (i : Fin (N+1)) (c : Config Q Γ) (n : Nat) (d : Dir) :
    walk (binary M) (pick i c) (choose n d) =
      (applyRow (M.row c.1 c.2.head) c.2 (i.val+n,d)).map (ready (N:=N)) := by
  induction n generalizing i with
  | zero => exact fire M i c d
  | succ n ih =>
    rw [show choose (n+1) d = [true,false] ++ choose n d from rfl,walk_append,skip]
    split
    · simp only [Option.bind_some,ih]
      rw [show i.val + 1 + n = i.val + (n+1) by omega]
    · rename_i h
      have m : (M.row c.1 c.2.head).length ≤ i.val+(n+1) := by omega
      simp [applyRow,List.getElem?_eq_none m]

theorem code_exact (M : Table Q Γ N) (c : Config Q Γ) (a : Act) :
    walk (binary M) (ready c) (code a) = (next M c a).map (ready (N:=N)) := by
  rcases a with ⟨n,d⟩
  simpa only [ready,code,next,Fin.val_zero,Nat.zero_add] using choose_exact M 0 c n d

theorem path_exact (M : Table Q Γ N) (c : Config Q Γ) (w : List Act) :
    walk (binary M) (ready c) (encode w) = (path M c w).map (ready (N:=N)) := by
  induction w generalizing c with
  | nil => rfl
  | cons a w ih =>
    rw [show encode (a::w) = code a ++ encode w from List.flatMap_cons,walk_append,code_exact,path]
    cases next M c a with
    | none => rfl
    | some v => exact ih v

theorem code_unique {a b : Act} {u v : History} (e : code a ++ u = code b ++ v) :
    a = b ∧ u = v := by
  rcases a with ⟨n,d⟩
  rcases b with ⟨m,e'⟩
  unfold code at e
  induction n generalizing m with
  | zero =>
    cases m <;> cases d <;> cases e' <;> simp [choose] at e ⊢ <;> simp_all
  | succ n ih =>
    cases m with
    | zero => cases e' <;> simp [choose] at e
    | succ m =>
      have k := ih (m:=m) (by simpa only [choose,List.cons_append,List.cons.injEq,true_and] using e)
      simpa using k

theorem encode_unique (u v : List Act) : encode u = encode v → u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact fun _ => rfl
    | cons a v => rcases a with ⟨n,d⟩; cases n <;> cases d <;> simp [encode,code,choose]
  | cons a u ih =>
    cases v with
    | nil => rcases a with ⟨n,d⟩; cases n <;> cases d <;> simp [encode,code,choose]
    | cons b v =>
      intro e
      obtain ⟨rfl,k⟩ := code_unique (show code a ++ encode u = code b ++ encode v from e)
      exact congrArg (a :: ·) (ih v k)


/-- Construct the tag alphabet from the two input alphabets and the row cap.
The row entries do not occur in this function. -/
def alphabet (q : Alphabet Q) (g : Alphabet Γ) (N : Nat) : MultiwayFork.Tags (Ctrl Q N) Γ :=
  let ids := List.finRange (N+1)
  let ph : Alphabet (Phase N) :=
    ⟨ids.map Phase.pick ++ ids.map Phase.back ++
     Alphabet.bools.option.items.map Phase.confirm ++ Alphabet.bools.items.map Phase.finish,
     by intro z; cases z <;> simp [ids,Alphabet.bools.cover,Alphabet.bools.option.cover]⟩
  Alphabet.tags (q.prod ph) g

/-- Any finite transition table has a row cap, even with repeated transitions. -/
def cap (q : Alphabet Q) (g : Alphabet Γ) (r : Q → Γ → List (Rule Q Γ)) :=
  ((q.prod g).items.map (fun p => (r p.1 p.2).length)).sum

private theorem le_sum {n : Nat} {xs : List Nat} (h : n ∈ xs) : n ≤ xs.sum := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | m
    · omega
    · have := ih m; omega

def tabulate (q : Alphabet Q) (g : Alphabet Γ) (r : Q → Γ → List (Rule Q Γ)) :
    Table Q Γ (cap q g r) :=
  ⟨r,by
    intro s a
    have mem : (r s a).length ∈ ((q.prod g).items.map (fun p => (r p.1 p.2).length)) :=
      List.mem_map.mpr ⟨(s,a),(q.prod g).cover _,rfl⟩
    unfold cap
    exact Nat.le_succ_of_le (le_sum mem)⟩

theorem code_size (i : Nat) (d : Dir) :
    0 < (choose i d).length ∧ (choose i d).length ≤ 2*i+3 := by
  induction i with
  | zero => cases d <;> simp [choose]
  | succ n ih => simp only [choose,List.length_cons]; omega

theorem length_bound {M : Table Q Γ N} {c y : Config Q Γ} {w : List Act}
    (h : path M c w = some y) :
    w.length ≤ (encode w).length ∧ (encode w).length ≤ (2*N+3)*w.length := by
  induction w generalizing c with
  | nil => simp [encode]
  | cons a w ih =>
    rw [path] at h
    cases e : next M c a with
    | none => rw [e] at h; contradiction
    | some z =>
      rw [e] at h
      have hw := ih (c:=z) h
      have idx : a.1 ≤ N := by
        have j := M.bound c.1 c.2.head
        by_contra ng
        have u : (M.row c.1 c.2.head).length ≤ a.1 := by omega
        simp [next,applyRow,List.getElem?_eq_none u] at e
      have s : 0 < (code a).length ∧ (code a).length ≤ 2*a.1+3 := code_size a.1 a.2
      rw [show encode (a::w) = code a ++ encode w from List.flatMap_cons,
        List.length_append,List.length_cons,Nat.mul_succ]
      omega

theorem path_append (M : Table Q Γ N) (c : Config Q Γ) (w v : List Act) :
    path M c (w ++ v) = (path M c w).bind (fun c' => path M c' v) := by
  induction w generalizing c with
  | nil => rfl
  | cons a w ih =>
    rw [List.cons_append,path,path]
    cases next M c a with
    | none => rfl
    | some z => exact ih z

theorem last_step {M : Table Q Γ N} {c y z : Config Q Γ} {w : List Act} {a : Act}
    (h : path M c w = some y) :
    path M c (w ++ [a]) = some z ↔ next M y a = some z := by
  rw [path_append,h]
  change path M y [a] = some z ↔ _
  rw [path]
  cases next M y a <;> rfl

theorem ready_inj {c z : Config Q Γ} (h : ready (N:=N) c = ready z) : c = z :=
  Prod.ext (congrArg (fun t => t.1.1) h) (congrArg (fun t => t.2) h)

/-- Initial oriented lists may be arbitrary. The corresponding source is
the head-relative tape obtained by discarding orientation and blank padding. -/
def prepare (N : Nat) (x : Tape Q Γ) : Tape (Ctrl Q N) Γ :=
  ⟨⟨(x.control.state,.pick 0),x.control.rightward⟩,x.focus,x.opposite⟩

theorem prepared (N : Nat) (x : Tape Q Γ) : lift (prepare N x) = ready (lift x) := rfl

theorem source_iff (M : Table Q Γ N) (x : Tape Q Γ) (w : List Act) (y : Config Q Γ) :
    path M (lift x) w = some y ↔
      ∃ z, Run (binary M) default (prepare N x) (encode w) z ∧ lift z = ready y := by
  rw [←walk_iff,prepared,path_exact]
  constructor
  · intro h; rw [h]; rfl
  · intro h
    obtain ⟨z,hz,eq⟩ := Option.map_eq_some_iff.mp h
    exact (ready_inj eq) ▸ hz

end Shield.FiniteBranching
