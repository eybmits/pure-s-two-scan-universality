import BranchPorts
import DepthOneWay
import LiveRegularTarget

/-!
One fixed branching compiler with identical instructions in its two arms.
The one-way writer reads the two strings in forward order. The finite
tree reader marks once and walks a single downward path. Its answer,
once defined, survives every unrestricted continuation. Progress holds
on every development-fair continuation of every reduct, including the
specified complete developments, and on every sweep from the input.
-/
namespace Live.Branch.OneRoute
open TwoScans TwoScans.Automata DirectMemory DirectTerminal DirectOutput
open MultiwayObstruction (Reach)
open DirectPost (instruction start)
open Shield.Universal (TM code cf code_cell)
open Live.Reader (Word)
open Live.Stream (origin)
open Raw.Uniform.Deterministic (Rounds repeated)
open MultiwayChain (full)
open DepthS (Dictionary)
open DepthS.SerialIO (writer write_all)
open BinaryInput (col digit)
open LiveRegularTarget (front encoded encoded_prefix encoded_cons)

variable {P : Type} [Inhabited P] [FinStates P] [DecidableEq P]
variable (M : TM P)

def encode (p x : Word) :=
  root (extend (instruction M)) (origin P p.reverse x.reverse)

omit [FinStates P] in
theorem blocks (e : Store (Physical P) UniversalPost.Cell) :
    ∃ d : Dictionary, ∀ p x, code (e.call (Heap.initial (origin P p x)))=d.write p x := by
  let m := (liftTape (start (P:=P) ([] : List UniversalPost.Cell))).control
  let hdr := [col true .cons,col false .bit1]
  let bit := fun b => col false (digit b)
  let d := fun b => front e m (bit b)
  let extra := code (Shield.cellG (e.enc (.baseEmpty m)))
  let finish := fun o : Option Bool => encoded e m [o.elim (col false .cons) bit] ++ extra
  let a := true :: (cf ++ hdr.flatMap (front e m))
  let tab : Dictionary := ⟨a,d,front e m (col false .cons),finish⟩
  have layout (p x : Word) : code (e.call (Heap.initial (origin P p x)))=tab.write p x := by
    let mid := x.reverse.map bit
    let suffix := col false .cons :: p.reverse.map bit
    have tail_eq : encoded e m suffix ++ extra = tab.close p := by
      cases p with
      | nil => rfl
      | cons b p =>
        simp only [suffix,List.reverse_cons,List.map_append,List.map_singleton]
        rw [encoded_cons _ _ _ _ (by simp),encoded_prefix _ _ _ _ (by simp)]
        simp only [List.flatMap_map,Dictionary.close,tab,d,finish,List.append_assoc]
        rfl
    change true :: (code (Shield.cellG (e.enc (Desc.initial m (hdr ++ (mid ++ suffix))))) ++ extra) = _
    rw [code_cell,← List.append_assoc hdr mid suffix]
    change true :: (cf ++ encoded e m ((hdr ++ mid) ++ suffix) ++ extra) = _
    rw [encoded_prefix _ _ _ _ (by simp [suffix]),List.flatMap_append]
    simp only [Dictionary.write,mid,List.flatMap_map,List.append_assoc,tail_eq]
    rfl
  exact ⟨tab,layout⟩

/-- The transducer has one data state, three program states and an error state. -/
theorem layout : ∃ d : Dictionary, ∀ p x, (writer d).run (DepthS.SerialIO.wire p x)=some (code (encode M p x)) := by
  obtain ⟨tab,h⟩ := blocks (book (extend (instruction M)))
  refine ⟨tab,fun p x => ?_⟩
  rw [write_all]
  exact congrArg some (h p.reverse x.reverse).symm

def Robust (D : Term → Option Word) (s₀ : Term) (out : Part Word) : Prop :=
  (∀ t y, Reach s₀ t → D t=some y → y ∈ out ∧ ∀ u, Reach t u → D u=some y) ∧
  ∀ y ∈ out,
    (∀ a : Shield.Sweep, ∃ n, ∀ k, D (a.atTime (n+k) s₀)=some y) ∧
    (∀ t, Reach s₀ t → ∀ g, g 0=t → (∀ i, Reach (g i) (g (i+1))) →
      Shield.DevelopmentFair g → ∃ n, ∀ j≥n, D (g j)=some y) ∧
    (∀ t, Reach s₀ t → ∃ n, ∀ j≥n, D (full t j)=some y)

variable {I Q : Type} (m : Reader.Machine I Q)
variable (read : ∀ t y, (m.run t).1=some y ↔ reports P t y)

include read in
theorem of_source (p x : Word) (out : Part Word)
    (correct : ∀ y, Stream.complete y (Stream.source M (origin P p.reverse x.reverse)) ↔ y ∈ out) :
    Robust (fun t => (m.run t).1) (encode M p x) out := by
  let δ := extend (instruction M)
  let a := origin P p.reverse x.reverse
  constructor
  · intro t y rt h
    obtain ⟨e,k⟩ := safe δ a rt ((read t y).mp h)
    exact ⟨(correct y).mp e,fun u ru => (read u y).mpr (k u ru)⟩
  · intro y hy
    have h := (correct y).mpr hy
    have progress (t) (r : Reach (encode M p x) t) (g) (p : Rounds t g)
        (f : Shield.DevelopmentFair g) : ∃ n, ∀ j≥n, (m.run (g j)).1=some y := by
      obtain ⟨n,k⟩ := fair δ a r p f h
      exact ⟨n,fun j l => (read _ y).mpr (k j l)⟩
    refine ⟨fun s => ?_,fun t r g z a => progress t r g ⟨z,a⟩,
      fun t r => progress t r _ (repeated t).1 (repeated t).2⟩
    obtain ⟨n,k⟩ := sweeps δ a s h
    exact ⟨n,fun j => (read _ y).mpr (k j)⟩

/-- All tables, both input strings' coding conventions, and the reader
are fixed before quantification over partial recursive functions. -/
theorem universal :
    ∃ (E : Word → Word → Term) (d : Dictionary)
      (I Q : Type) (_ : FinStates I) (_ : FinStates Q) (m : Reader.Machine I Q),
      (∀ p x, (writer d).run (DepthS.SerialIO.wire p x)=some (code (E p x))) ∧
      (∀ t, (m.run t).2 + 2 ≤ 4 * size t) ∧
      Regular (fun t => (m.run t).1.isSome=true) ∧
      (∀ (B : Type) [FinStates B] (δ : B → Bool → B) (b : B) (a : B → Bool),
        Regular (fun t => ∃ w, (m.run t).1=some w ∧ a (w.foldl δ b)=true)) ∧
      ∀ f : Word →. Word, Partrec f → ∃ p, ∀ x, Robust (fun t => (m.run t).1) (E p x) (f x) := by
  obtain ⟨P,fp,dp,q,M,dom,out⟩ := FiniteUniversalPost.finite_universal
  let _ := fp
  let _ := dp
  let _ : Inhabited P := ⟨q⟩
  obtain ⟨d,writes⟩ := layout M
  obtain ⟨I,Q,fi,fq,m,read⟩ := read_by_machine P
  refine ⟨encode M,d,I,Q,fi,fq,m,writes,Reader.linear m,Reader.regular_domain m,
    fun _ _ δ b a => Reader.regular_inverse m δ b a,?_⟩
  intro f hf
  let g (x : Word) := f x.reverse
  have hg : Partrec g := hf.comp Primrec.list_reverse.to_comp
  obtain ⟨c,pg⟩ := StringCoding.program hg
  refine ⟨(BinaryInput.program c).reverse,fun x => of_source M m read (BinaryInput.program c).reverse x (f x) (fun y => ?_)⟩
  simpa only [List.reverse_reverse,g] using Stream.source_exact M x.reverse y dom out c pg

end Live.Branch.OneRoute
