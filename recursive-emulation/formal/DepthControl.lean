import DepthChooser

/-! Holding the site selection fixed, replace the S contraction by copying.
The trajectory of every regular observation factors through a finite set. -/
namespace DepthS.Control
open TwoScans TwoScans.Term TwoScans.Frames TwoScans.Automata
open DirectReader (normalFold normalFold_run)
open Generation (Phase pos prio next_pos)
local infixl:70 " ⋄ " => Term.app

variable {N d : Nat} {t u l r : Term}

open Shield.Universal.Copier (coded coded_pr first_visit)
open Shield.Universal (code)
variable {Q : Type} (A : Fold Q)

def evaluate (p : View N Q) := p.2.2 p.2.1

theorem read (N d : Nat) (t : Term) : evaluate (view A N d t) = A.run t := by
  induction t generalizing d with
  | s => rfl
  | app l r ih jh =>
    rw [at_node]
    split
    · rfl
    · split
      · change A.fork (A.run l) (evaluate (view A N (d+1) r)) = _
        rw [jh]; rfl
      · change A.fork (evaluate (view A N (d+1) l)) (A.run r) = _
        rw [ih]; rfl

theorem change_tip (off : nf t=false) (N d : Nat) :
    view A N d (engine copy N d t) = next A (view A N d t) := by
  induction t generalizing d with
  | s => contradiction
  | app l r ih jh =>
    rw [engine,at_node]
    split
    · rename_i h
      rw [off]
      change view A N d ((l ⋄ r) ⋄ (l ⋄ r)) = _
      rw [at_node,off,at_node]
      simp only [h,↓reduceIte,Bool.false_and,Bool.false_eq_true,choose,Bool.not_false,
        Bool.true_and,Bool.false_or,next,prio,next_pos]
      cases priority N d <;> rfl
    · rename_i h
      split
      · rename_i dir
        rw [at_node,copy_normal,ite_eq_right_iff.mpr (fun z => (h z).elim)]
        rw [ite_eq_left dir,jh (pick_right h dir),through]
      · rename_i dir
        rw [at_node,copy_normal,ite_eq_right_iff.mpr (fun z => (h z).elim)]
        rw [ite_eq_right_iff.mpr (fun z => (dir z).elim),ih (pick_left h dir),through]

abbrev Record (N : Nat) (Q : Type) := Bool × View N Q

def record (N : Nat) (t : Term) : Record N Q := (nf t,view A N 0 t)
def update (z : Record N Q) : Record N Q := (z.1,if z.1 then z.2 else next A z.2)

theorem evolve (N : Nat) (t : Term) :
    record A N (engine copy N 0 t) = update A (record A N t) := by
  unfold record update
  dsimp only
  rw [copy_normal]
  cases h : nf t with
  | true => rw [normal_unchanged h]; rfl
  | false => rw [change_tip A h]; rfl

theorem orbit (N : Nat) (t : Term) (n : Nat) :
    evaluate (((update A)^[n] (record A N t)).2) = A.run ((engine copy N 0)^[n] t) := by
  have p : (update A)^[n] (record A N t) = record A N ((engine copy N 0)^[n] t) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,evolve]
  rw [p]; exact read ..

def eventual (N : Nat) (L : Term → Prop) (t : Term) :=
  ∃ n : Nat, L ((engine copy N 0)^[n] t)

theorem bounded (N : Nat) {L : Term → Prop} (h : Regular L) :
    ∃ B, ∀ t, eventual N L t ↔ ∃ n < B, L ((engine copy N 0)^[n] t) := by
  classical
  obtain ⟨Q,sq,A,f,ok⟩ := h
  let : Fintype Q := Fintype.ofList sq.enum sq.covers
  refine ⟨Fintype.card (Record N Q), fun t => ⟨?_,?_⟩⟩
  · rintro ⟨n,hn⟩
    obtain ⟨k,lt,eq⟩ := first_visit (update A) (record A N t) n
    exact ⟨k,lt,(ok _).mp (by rw [←orbit,eq,orbit]; exact (ok _).mpr hn)⟩
  · rintro ⟨n,_,hn⟩
    exact ⟨n,hn⟩

def initial (D : Data N Q) : Record N Q := (D.1.2.2,D.2 (pos N 0))

theorem regular (N : Nat) {L : Term → Prop} (h : Regular L) : Regular (eventual N L) := by
  classical
  obtain ⟨Q,sq,A,f,ok⟩ := h
  let : Inhabited (Phase N) := ⟨pos N 0⟩
  let : Inhabited Q := ⟨A.leaf⟩
  let : FinStates Q := sq
  refine ⟨_,inferInstance,machine N A,
    (fun z => decide (∃ n : Nat, f (evaluate (((update A)^[n] (initial z)).2))=true)),?_⟩
  intro t
  have h0 : initial ((machine N A).run t) = record A N t := by
    simp [initial,record,view,info,normalFold_run]
  rw [decide_eq_true_iff,h0]
  exact exists_congr fun n => by rw [orbit,ok]

def event (edit : Term → Term) (N : Nat) (L : Term → Prop) :=
  coded (fun t => ∃ j : Nat, L ((engine edit N 0)^[j] t))

theorem native_eq (N : Nat) : event native N alarm = Hit N := by
  funext w
  apply propext
  simp only [event,coded,same_run,Hit,bits,literal]

theorem separation :
    ∃ N, REPred (event native N alarm) ∧ ¬ComputablePred (event native N alarm) ∧
      ∀ L : Term → Prop, Regular L → PrimrecPred (event copy N L) ∧
        ¬ (event native N alarm ≤₀ event copy N L) := by
  obtain ⟨N,d,h⟩ := one_dictionary
  refine ⟨N,?_⟩
  rw [native_eq]
  refine ⟨hit_re N,h.undecidable,fun L reg => ?_⟩
  have c : PrimrecPred (event copy N L) := coded_pr (regular N reg)
  exact ⟨c,fun red => h.undecidable (ComputablePred.computable_of_manyOneReducible
    red c.computablePred)⟩

end DepthS.Control
