import InstructionBoundaries

/-! A finite extraction function. The multisets retain duplicate discoveries
of a node via distinct histories. Membership forgets that multiplicity and
is proved equivalent to the corresponding graph predicate. -/

namespace Shield.FiniteBranching
open DirectMemory MultiwayFork
open MultiwayProduct (History)
open TwoScans
open MultiwayObstruction (Reach)

variable {Q Γ : Type} [Inhabited Γ] {N : Nat}


/-- Finite input at the conventional initial position. -/
def start (q : Q) (xs : List Γ) : Tape Q Γ := ⟨⟨q,true⟩,xs,[]⟩

theorem starting (q : Q) (xs : List Γ) :
    lift (start q xs) = (q,Turing.Tape.mk₁ xs) := by
  cases xs <;> rfl

variable [DecidableEq Q] [DecidableEq Γ] {tags : Interface Q Γ N}
variable {M : Table Q Γ N} {x : Tape Q Γ} {t : Term} {abs : Bool} {k : Nat}
variable {y z : Site Q Γ} {a : Act} {w : List Act}

def readSite (tags : Interface Q Γ N) (abs : Bool) (t : Term) (w : List Act) :
    Option (Site Q Γ) := do
  let c ← (query tags t (encode w)).map lift
  if c.1.2 = .pick 0 then some (offset abs w,c.1.1,c.2) else none

theorem readSite_iff : readSite tags abs t w = some y ↔ visible tags abs t w y := by
  unfold readSite visible
  rcases y with ⟨p,q,T⟩
  cases (query tags t (encode w)).map lift with
  | none => simp
  | some c =>
    rcases c with ⟨⟨q',f⟩,T'⟩
    by_cases h : f = .pick 0
    · simp [ready,pick,h,and_comm]
    · simp [ready,pick,h]

def nodes (tags : Interface Q Γ N) (abs : Bool) (t : Term) (k : Nat) :
    Multiset (Site Q Γ) :=
  (candidates tags t).val.filterMap fun w =>
    if w.length ≤ k then readSite tags abs t w else none

theorem mem_nodes : y ∈ nodes tags abs t k ↔ Vertex tags abs t k y := by
  unfold nodes Vertex
  rw [Multiset.mem_filterMap]
  simp only [Finset.mem_val]
  apply exists_congr
  intro v
  by_cases h : v.length ≤ k <;> simp [h,readSite_iff]

def readEdge (tags : Interface Q Γ N) (abs : Bool) (t : Term) (w : List Act) :
    Option (Site Q Γ × Act × Site Q Γ) := do
  let a ← w.getLast?
  let y ← readSite tags abs t w.dropLast
  let z ← readSite tags abs t w
  return (y,a,z)

theorem readEdge_iff :
    readEdge tags abs t w = some (y,a,z) ↔
      ∃ v, w = v ++ [a] ∧ visible tags abs t v y ∧ visible tags abs t w z := by
  unfold readEdge
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq,readSite_iff]
  constructor
  · rintro ⟨b,h,u,m,r,n,rfl,rfl,rfl⟩
    obtain ⟨v,rfl⟩ := List.getLast?_eq_some_iff.mp h
    exact ⟨v,rfl,by simpa using m,n⟩
  · rintro ⟨v,rfl,p,q⟩
    exact ⟨a,by simp,y,by simpa using p,z,q,rfl,rfl,rfl⟩

def links (tags : Interface Q Γ N) (abs : Bool) (t : Term) (k : Nat) :
    Multiset (Site Q Γ × Act × Site Q Γ) :=
  (candidates tags t).val.filterMap fun w =>
    if w.length ≤ k then readEdge tags abs t w else none

theorem mem_links (rt : Reach (origin tags M x) t) :
    (y,a,z) ∈ links tags abs t k ↔ Edge tags abs t k y a z := by
  unfold links Edge
  rw [Multiset.mem_filterMap]
  simp only [Finset.mem_val]
  constructor
  · rintro ⟨v,_,e⟩
    split at e
    · rename_i len
      obtain ⟨w,rfl,p,q⟩ := readEdge_iff.mp e
      exact ⟨w,candidate ((visible_exact rt).mp p).1,by simp at len; omega,p,q⟩
    · contradiction
  · rintro ⟨w,_,len,p,q⟩
    refine ⟨w ++ [a],candidate ((visible_exact rt).mp q).1,?_⟩
    rw [ite_eq_left (show (w ++ [a]).length ≤ k by simp; omega)]
    exact readEdge_iff.mpr ⟨w,rfl,p,q⟩


/-- For every finite rule table, a single compiled pure S seed recovers the
conventional labelled graph on every fixed finite horizon, with or without
identifying head translations. The multiset extractors depend on the
alphabet interface and the depth, and take no source rules. -/
theorem extracted_graph (states : Alphabet Q) (symbols : Alphabet Γ)
    (r : Q → Γ → List (Rule Q Γ)) (q : Q) (xs : List Γ) (k : Nat) :
    let M := tabulate states symbols r
    let tags := alphabet states symbols (cap states symbols r)
    let p := MultiwayChain.full (origin tags M (start q xs))
    ∃ n, ∀ j ≥ n, ∀ abs : Bool,
      (∀ y : Site Q Γ, y ∈ nodes tags abs (p j) k ↔
        ∃ w : List Act, w.length ≤ k ∧
          path M (q,Turing.Tape.mk₁ xs) w = some y.2 ∧ offset abs w = y.1) ∧
      (∀ y a z, (y,a,z) ∈ links tags abs (p j) k ↔
        (∃ w : List Act, w.length < k ∧
          path M (q,Turing.Tape.mk₁ xs) w = some y.2 ∧ offset abs w = y.1) ∧
          stepAt M abs y a = some z) := by
  intro M tags p
  obtain ⟨n,h⟩ := all_tables states symbols r (start q xs) k
  refine ⟨n,?_⟩
  intro j hj abs
  have rt : Reach (origin tags M (start q xs)) (p j) :=
    MultiwayChain.develops (t:=origin tags M (start q xs)) (Nat.zero_le j)
  constructor
  · intro y
    rw [mem_nodes]
    simpa only [arrives,starting] using (h j hj abs).1 y
  · intro y a z
    rw [mem_links rt]
    simpa only [arrives,starting] using (h j hj abs).2 y a z

end Shield.FiniteBranching
