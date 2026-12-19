import Lane
import BranchMemory

/-! A demand-driven evaluation of a switch. Inspect the same path in
each visited row. A rejected path finishes at an actual normal form.
All subtrees off the path are kept at their birth terms. Later rows
are left together as an untouched tail after the first success. -/
namespace Live.LazyTable
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
open MultiwayCuts (pair_reach)
open Live.Branch (Lifts Socket)
local infixl:70 " ⋄ " => Term.app

variable {a b c l r t u v x z : Term} {p : List Bool} {K : Term → Term}

def sideCtx (i : Bool) (l r : Term) (K : Term → Term) (v : Term) :=
  if i then l ⋄ K v else K v ⋄ r

inductive Focus : Term → List Bool → Term → (Term → Term) → Prop
  | nil (t : Term) : Focus t [] t id
  | cons {t l r : Term} {i : Bool} {p : List Bool} {u : Term} {K : Term → Term} : Forced t (l ⋄ r) → Dark l →
      Focus (Shield.pick i l r) p u K → Focus t (i::p) u (sideCtx i l r K)

theorem focus (h : Lane a p b) : ∃ K, Focus a p b K := by
  induction h with
  | nil => exact ⟨_,.nil _⟩
  | cons f d _ ih =>
    obtain ⟨K,k⟩ := ih
    exact ⟨_,.cons f d k⟩

theorem Focus.sound (h : Focus a p b K) : Lifts K ∧ Reach a (K b) ∧
    ∀ v, Reach b v → route p (K v) = some v := by
  induction h with
  | nil => exact ⟨fun e => e,.refl,fun _ _ => rfl⟩
  | @cons t l r i p u K f d _ ih =>
    obtain ⟨lift,base,read⟩ := ih
    cases i
    · refine ⟨fun e => pair_reach (lift e) .refl,f.reach.trans (pair_reach base .refl),?_⟩
      intro v e
      have cold := d.future (base.trans (lift e))
      simp [route,seqS,step,sideCtx,cold,Shield.pick,read v e]
    · refine ⟨fun e => pair_reach .refl (lift e),f.reach.trans (pair_reach .refl base),?_⟩
      intro v e
      simp [route,seqS,step,sideCtx,d,Shield.pick,read v e]

/-- At the common tap take the unique available contraction. A rejected
row can only be passed over after this contraction gives a normal form.
In a successful row the unique head reduction continues along R,L. -/
inductive Search (p : List Bool) : Nat → Term → Term → (Term → Term) → Prop
  | hit {m : Nat} {a l r w z b : Term} {F G : Term → Term} :
      Only a (l ⋄ r) → Dark l → Focus l p w F → Only w z → ¬Normal z →
      Focus w [true,false] b G →
      Search p (m+1) a b (fun v => F (G v) ⋄ r)
  | miss {m : Nat} {a l r w z b : Term} {F K : Term → Term} :
      Only a (l ⋄ r) → Dark l → Focus l p w F → Only w z → Normal z →
      Search p m r b K →
      Search p (m+1) a b (fun v => F z ⋄ K v)

theorem normal_closed (h : Normal z) : R z = none := by
  cases z with
  | s => rfl
  | app a b =>
    by_cases d : Dark a
    · obtain ⟨_,j⟩ := d.can_step
      exact False.elim (h _ (.left b j))
    exact ite_eq_right d

def probe (p : List Bool) := route p ⊙ₗ R ⊙ₗ L

theorem Search.sound {m} (h : Search p m a b K) :
    Lifts K ∧ Reach a (K b) ∧
    ∀ v, Reach b v → select m (probe p) (K v) = some v := by
  induction h with
  | @hit m a l r w z b F G root dark left _ _ right =>
    obtain ⟨fl,fr,fs⟩ := left.sound
    obtain ⟨gl,gr,gs⟩ := right.sound
    refine ⟨fun e => pair_reach (fl (gl e)) .refl,
      (Relation.ReflTransGen.single root.1).trans (pair_reach (fr.trans (fl gr)) .refl),?_⟩
    intro v hv
    have d := dark.future (fr.trans (fl (gr.trans (gl hv))))
    have read : (R ⊙ₗ L) (G v) = some v := by
      have e : route [false] = L := by funext t; simp [route,seqS,L]
      simpa only [route,show Live.step false ⊙ₗ some = L from e] using gs v hv
    have h : probe p (F (G v)) = some v := by
      rw [probe,seqS,fs _ (gr.trans (gl hv)),Option.bind_some,read]
    simp [select,seqS,Live.step,d,Shield.pick,h]
  | @miss m a l r w z b F K root dark left last norm _ ih =>
    obtain ⟨fl,fr,fs⟩ := left.sound
    obtain ⟨kl,kr,ks⟩ := ih
    have reach : Reach w z := .single last.1
    have red := fr.trans (fl reach)
    refine ⟨fun e => pair_reach .refl (kl e),
      (Relation.ReflTransGen.single root.1).trans (pair_reach red kr),?_⟩
    intro v hv
    have stop : probe p (F z) = none := by simp [probe,seqS,fs z reach,normal_closed norm]
    have d := dark.future red
    simp [select,seqS,Live.step,d,Shield.pick,stop,ks v hv]

theorem probe_eq (n : Nat) (seg : List Bool) : probe (tapPath n seg) = port n seg := by
  have e : route [false,true] = jack := by
    have j : Live.step true ⊙ₗ some = R := by funext t; simp [seqS,R]
    simp only [route,j,jack]
  rw [probe,tapPath,route_append,e]
  rfl

variable {α : Type} [DecidableEq α] {A : Alphabet α} {key : α} {seg : List Bool}

theorem search_bank (h : PresentLane seg A key x) (ne : nf x=true) (cmd : α → Term)
    (hn : ∀ i, nf (cmd i)=true) (hh : ∀ i, Hot (cmd i)) :
    ∃ K, Search (tapPath A.items.length seg) (width A) (switch A seg cmd ⋄ x)
      (cmd key ⋄ pack (cmd key) x) K := by
  let src (i) := pad A seg i (cmd i)
  have nn (i) : nf (src i)=true := pad_nf A seg _ _ (hn i)
  have hot (i) : Hot (src i) := pad_hot A seg _ _ (hh i)
  suffices all : ∀ (is : List α), key ∈ is →
      ∃ K, Search (tapPath A.items.length seg) is.length (bankAux src is ⋄ x)
        (cmd key ⋄ pack (cmd key) x) K from all _ (List.mem_dedup.mpr (A.cover key))
  intro is mem
  induction is with
  | nil => contradiction
  | cons i is ih =>
    have root := unique_root (nn i) (bankAux_nf _ nn is) ne
    have path := align_lane h ne (hn i) i
    have valid : nf (pair (cmd i) x) = true := by simp [hn,ne]
    by_cases same : i=key
    · subst i
      rw [decide_eq_true rfl] at path
      obtain ⟨F,front⟩ := focus path
      have tail := (goCell nf_cap valid).comp (goLeft (hn key) ne
        (show nf (pair cap (pair (cmd key) x))=true by simp [valid]) (hh key))
      obtain ⟨G,rest⟩ := focus tail
      have last := unique_root (show nf (s ⋄ cap)=true by simp)
        (show nf (s ⋄ cap)=true by simp) valid
      refine ⟨_,.hit root (hot key _) front last ?_ rest⟩
      intro normal
      exact normal _ (.root ..)
    · rw [decide_eq_false same] at path
      obtain ⟨F,front⟩ := focus path
      obtain ⟨K,rest⟩ := ih (List.mem_of_ne_of_mem (Ne.symm same) mem)
      have last := unique_root nf_s (show nf (s ⋄ cap)=true by simp) valid
      refine ⟨_,.miss root (hot i _) front last ?_ rest⟩
      exact (nf_iff_normal _).mp (show nf (pair (pair (cmd i) x)
        (pair cap (pair (cmd i) x)))=true by simp [valid])

theorem Focus.lane (h : Focus a p b K) : Lane a p b := by
  induction h with
  | nil => exact .nil _
  | cons f d _ k => exact .cons f d k

/-- The selected command is determined by the unlabelled tree and the
public path and width. No supplied key or forecast of the result occurs
in Search. -/
theorem Search.unique {m J} (h : Search p m a b K) (j : Search p m a c J) : b = c := by
  induction h generalizing c J with
  | hit i _ l s nz k =>
    cases j with
    | hit i' _ l' _ _ k' =>
      cases i.2 _ i'.1
      cases l.lane.unique l'.lane
      exact k.lane.unique k'.lane
    | miss i' _ l' s' z' _ =>
      cases i.2 _ i'.1
      cases l.lane.unique l'.lane
      cases s.2 _ s'.1
      exact (nz z').elim
  | miss i _ l s z _ ih =>
    cases j with
    | hit i' _ l' s' nz _ =>
      cases i.2 _ i'.1
      cases l.lane.unique l'.lane
      cases s.2 _ s'.1
      exact (nz z).elim
    | miss i' _ _ _ _ k' =>
      cases i.2 _ i'.1
      exact ih k'

def Keeps (a : Term) (q : Sel) (b : Term) (K : Term → Term) :=
  Lifts K ∧ Reach a (K b) ∧ ∀ v, Reach b v → q (K v) = some v

theorem Keeps.comp {J : Term → Term} {q r : Sel}
    (h : Keeps a q b K) (g : Keeps b r c J) : Keeps a (q ⊙ₗ r) c (K ∘ J) := by
  refine ⟨fun e => h.1 (g.1 e),h.2.1.trans (h.1 g.2.1),?_⟩
  intro v hv
  exact Option.bind_eq_some_iff.mpr ⟨_,h.2.2 _ (g.2.1.trans (g.1 hv)),g.2.2 _ hv⟩

theorem Search.keeps {n m seg} (h : Search (tapPath n seg) m a b K) :
    Keeps a (switchOut n m seg) b K := by
  have t := h.sound
  rw [probe_eq] at t
  exact t

end Live.LazyTable
