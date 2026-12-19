import MultiwayExact
import MultiwayPermitOrder
import Mathlib.Data.Nat.Find

/-! By cofinality of complete developments, every finite ideal of legal
histories has a least deterministic stage where all of its native evidence
is available. Pair it with a genuinely branching, coherently openable
permission trie. Comparable ideals then have comparable canonical raw
representatives even when the chosen chain is infinite. -/
namespace MultiwayChain
open TwoScans TwoScans.Term DirectS MultiwayCuts MultiwayReport MultiwayProduct
open MultiwayObstruction (develop Parallel step_parallel parallel_steps)

def full (t : Term) : Nat → Term
  | 0 => t
  | n+1 => develop (full t n)

theorem develop_mono {a b} (h : Reach a b) : Reach (develop a) (develop b) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.trans (parallel_steps (step_parallel e).triangle.triangle)

theorem develops {t : Term} {i j : Nat} (h : i ≤ j) : Reach (full t i) (full t j) := by
  induction h with
  | refl => exact .refl
  | step _ ih => exact ih.trans (parallel_steps (Parallel.same _).triangle)

/-- Every finite arbitrary S reduction can be continued into the same fixed
sequence of complete developments. Complete development contracts residuals
at overlapping sites as well as disjoint sites. -/
theorem full_cofinal {a b : Term} (h : Reach a b) : ∃ n, Reach b (full a n) := by
  induction h with
  | refl => exact ⟨0,.refl⟩
  | tail _ edge ih =>
    obtain ⟨n,p⟩ := ih
    exact ⟨n+1,(parallel_steps (step_parallel edge).triangle).trans (develop_mono p)⟩

structure Ideal (valid : History → Prop) where
  words : SetOfWords
  closed : PrefixClosed words
  legal : ∀ w ∈ words, valid w

structure OrderedMask (g : Term) (A : Term → SetOfWords) where
  canonical : SetOfWords → Term
  exact (I : SetOfWords) (closed : PrefixClosed I) : A (canonical I) = I
  accessible (I : SetOfWords) (closed : PrefixClosed I) : Reach g (canonical I)
  order (I J : SetOfWords) (ci : PrefixClosed I) (cj : PrefixClosed J) :
    Reach (canonical I) (canonical J) ↔ I ⊆ J
  empty : canonical ∅ = g

variable {e g : Term} {D A : Term → SetOfWords} {valid : History → Prop}

theorem available (h : Guarantees e D valid) (I : Ideal valid) :
    ∃ n, I.words ⊆ D (full e n) := by
  obtain ⟨u,eu,has⟩ := h.2.2.2.2 e .refl I.words I.legal
  obtain ⟨n,r⟩ := full_cofinal eu
  exact ⟨n,has.trans (h.2.2.1 _ _ eu r)⟩

def stage (h : Guarantees e D valid) (I : Ideal valid) := Nat.find (available h I)
def point (h : Guarantees e D valid) (mask : OrderedMask g A) (I : Ideal valid) : Term :=
  pair (full e (stage h I)) (mask.canonical I.words)

theorem point_exact (h : Guarantees e D valid) (mask : OrderedMask g A) (I : Ideal valid) :
    masked D A (point h mask I) = I.words := by
  change D (full e (stage h I)) ∩ A (mask.canonical I.words) = I.words
  rw [mask.exact _ I.closed]
  exact Finset.inter_eq_right.mpr (Nat.find_spec (available h I))

theorem point_reachable (h : Guarantees e D valid) (mask : OrderedMask g A) (I : Ideal valid) :
    Reach (pair e g) (point h mask I) :=
  pair_lift (develops (t:=e) (Nat.zero_le (stage h I))) (mask.accessible _ I.closed)

/-- Order is reflected as well as preserved between *designated* raw terms:
incomparable history ideals have no path to one another, but confluence
permits their common extensions. -/
theorem ideal_order (h : Guarantees e D valid) (mask : OrderedMask g A) (I J : Ideal valid) :
    Reach (point h mask I) (point h mask J) ↔ I.words ⊆ J.words := by
  constructor
  · intro reach
    obtain ⟨a,b,heq,_,grows⟩ := pair_cone reach
    have same : mask.canonical J.words = b := (Term.app.inj heq).2
    exact (mask.order _ _ I.closed J.closed).mp (same ▸ grows)
  · intro subset
    have timeLe : stage h I ≤ stage h J :=
      Nat.find_min' (available h I) (subset.trans (Nat.find_spec (available h J)))
    exact pair_lift (develops timeLe) ((mask.order _ _ I.closed J.closed).mpr subset)

theorem point_empty (h : Guarantees e D valid) (mask : OrderedMask g A)
    (I : Ideal valid) (em : I.words = ∅) : point h mask I = pair e g := by
  have zero : stage h I = 0 := Nat.eq_zero_of_le_zero
    (Nat.find_min' (available h I) (m:=0) (em ▸ Finset.empty_subset _))
  simp [point,em,zero,mask.empty,full]

/-- Choose a finite or infinite chain without precommitting to its future.
For every successive pair of its endpoints the terms give actual standard S
contractions; every reported endpoint is exactly its prescribed ideal. -/
theorem chain (h : Guarantees e D valid) (mask : OrderedMask g A) (I : Nat → Ideal valid)
    (start : (I 0).words = ∅) (inc : ∀ i, (I i).words ⊆ (I (i+1)).words) :
    ∃ run : Nat → Term, run 0 = pair e g ∧
      (∀ i, Reach (run i) (run (i+1))) ∧
      ∀ i, masked D A (run i) = (I i).words :=
  ⟨fun i => point h mask (I i),point_empty h mask _ start,
    fun i => (ideal_order h mask _ _).mpr (inc i),fun _ => point_exact h mask _⟩

/-- With one newly requested history, observing a raw state between the
canonical endpoints gives exactly the old or the enlarged ideal. -/
theorem single_addition {t u v : Term} {out : Term → SetOfWords} {origin : Term}
    (mono : ∀ a b, Reach origin a → Reach a b → out a ⊆ out b)
    (start : Reach origin t) (left : Reach t u) (right : Reach u v)
    (w : History) (one : out v = insert w (out t)) :
    out u = out t ∨ out u = out v := by
  have keep := mono t u start left
  have upper := mono u v (start.trans left) right
  by_cases flag : w ∈ out u
  · right
    apply Finset.Subset.antisymm upper
    rw [one]
    exact Finset.insert_subset flag keep
  · left
    apply Finset.Subset.antisymm _ keep
    intro x hx
    have := upper hx
    rw [one,Finset.mem_insert] at this
    exact this.elim (fun eq => False.elim (flag (eq ▸ hx))) id

open MultiwayFork MultiwayPermissions DirectMemory
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

def permissions : OrderedMask generator opened :=
  ⟨MultiwayPermitOrder.canonical,MultiwayPermitOrder.exact,MultiwayPermitOrder.reachable,
     MultiwayPermitOrder.embeds,MultiwayPermitOrder.empty⟩

def Legal (δ : Choices Q Γ) (blank : Γ) (x : Tape Q Γ) (w : History) :=
  ∃ y, Run δ blank x w y

theorem native_ok (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (x : Tape Q Γ) :
    Guarantees (encoded tags δ blank x) (MultiwayExact.boundedNative tags δ blank) (Legal δ blank x) := by
  rw [MultiwayExact.bounded_eq]
  exact MultiwayRetrospective.history_sets tags δ blank x

def canonical (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (x : Tape Q Γ)
    (I : Ideal (Legal δ blank x)) := point (native_ok tags δ blank x) permissions I

/-- Exact canonical order embedding in the unrestricted S orbit of the
linear-size combined seed, using the identical finite-computable reader
studied in MultiwayExact. -/
theorem order_embedding (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (x : Tape Q Γ) :
    let E := MultiwayExact.start tags δ blank x
    let read := MultiwayExact.readSet tags δ blank
    let rep := canonical tags δ blank x
    (∀ I, Reach E (rep I) ∧ read (rep I) = I.words) ∧
      (∀ I J, Reach (rep I) (rep J) ↔ I.words ⊆ J.words) ∧
      ∀ I, I.words = ∅ → rep I = E := by
  let base := native_ok tags δ blank x
  exact ⟨fun i => ⟨point_reachable base permissions i,point_exact base permissions i⟩,
    ideal_order base permissions,point_empty base permissions⟩

/-- For any one-word enlargement, *every* ordinary reduct on *any* path
between its designated representatives decodes to one of its two endpoints.
There is no required agreement on arbitrary paths leaving that interval. -/
theorem exact_intermediate (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (x : Tape Q Γ)
    (I J : Ideal (Legal δ blank x)) (w : History) (one : J.words = insert w I.words)
    {t} (afterOld : Reach (canonical tags δ blank x I) t)
    (beforeNew : Reach t (canonical tags δ blank x J)) :
    MultiwayExact.readSet tags δ blank t = I.words ∨ MultiwayExact.readSet tags δ blank t = J.words := by
  obtain ⟨hit,_,_⟩ := order_embedding tags δ blank x
  let test := MultiwayExact.readSet tags δ blank
  have seenI : test (canonical tags δ blank x I) = I.words := (hit I).2
  have seenJ : test (canonical tags δ blank x J) = J.words := (hit J).2
  have bounds := (MultiwayExact.all_branches tags δ blank x).1.2.2.1
  have h := single_addition bounds (hit I).1 afterOld beforeNew w
    (show test (canonical tags δ blank x J) = insert w (test (canonical tags δ blank x I)) by rw [seenI,seenJ,one])
  exact h.imp (fun k => k.trans seenI) (fun k => k.trans seenJ)

end MultiwayChain
#print axioms MultiwayChain.ideal_order
#print axioms MultiwayChain.chain
#print axioms MultiwayChain.order_embedding
#print axioms MultiwayChain.exact_intermediate
