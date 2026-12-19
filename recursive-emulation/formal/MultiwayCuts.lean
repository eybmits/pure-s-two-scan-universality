import MultiwayFork
import SerialReadout
import Mathlib.Logic.Relation

/-! Native, independently expandable frontiers inside one physical S term.
Addresses are witnesses. No global soundness claim is made for unmarked,
arbitrary reducts. -/
namespace MultiwayCuts
open TwoScans TwoScans.Term TwoScans.Frames DirectS
open MultiwayFork DirectMemory DirectMemory.Encoding
abbrev Reach := Relation.ReflTransGen TwoScans.Step

inductive Context where
  | hole
  | left (c : Context) (r : Term)
  | right (l : Term) (c : Context)

def Context.fill : Context → Term → Term
  | .hole, t => t
  | .left c r, t => app (c.fill t) r
  | .right l c, t => app l (c.fill t)

theorem Context.lift (c : Context) {x y : Term} (r : Reach x y) : Reach (c.fill x) (c.fill y) := by
  induction c with
  | hole => exact r
  | left c t ih => exact ih.lift (fun u => app u t) (fun _ _ s => Step.left t s)
  | right t c ih => exact ih.lift (fun u => app t u) (fun _ _ s => Step.right t s)

theorem pair_reach {l r l' r' : Term} (h : Reach l l') (k : Reach r r') :
    Reach (app l r) (app l' r') :=
  ((Context.left .hole r).lift h).trans ((Context.right l' .hole).lift k)

private theorem get_context {t u : Term} {p : List Bool} (atP : atPath t p = some u) :
    ∃ c : Context, t = c.fill u := by
  induction p generalizing t with
  | nil =>
    have h : t=u := by simpa [DirectMemory.Decode.at_nil] using atP
    exact ⟨.hole,h⟩
  | cons b ps ih =>
    cases t with
    | s => simp [atPath] at atP
    | app l r =>
      cases b with
      | false =>
        obtain ⟨c,h⟩ := ih (t:=l) atP
        exact ⟨.left c r,congrArg (fun u => app u r) h⟩
      | true =>
        obtain ⟨c,h⟩ := ih (t:=r) atP
        exact ⟨.right l c,congrArg (app l) h⟩

private theorem path_reach {t z : Term} {xs} (p : SerialTableau.Path t xs z) : Reach t z := by
  induction p with
  | nil => exact .refl
  | cons s _ ih => exact (Relation.ReflTransGen.single (SerialReadout.one_is_step s)).trans ih

theorem realize {x y : Term} (route : Native x y) : ∃ c : Context, Reach x (c.fill y) := by
  obtain ⟨n,p,track⟩ := route
  obtain ⟨c,h⟩ := get_context track.located
  exact ⟨c,h ▸ path_reach (SerialReadout.prefix_path x n)⟩

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
abbrev Tape' (Q Γ : Type) := DirectMemory.Tape Q Γ

/-- An ordered finite cut of the history tree. A unary node retains the chosen
slot even when its sibling is disabled or has been omitted from this cut. -/
inductive Cut (α : Type) where
  | tip (x : α)
  | one (b : Bool) (t : Cut α)
  | both (left right : Cut α)

/-- The tip source configurations appear at designated occurrences. A binary
branch explicitly exhibits separate children of one physical application. -/
inductive Shows (e : Encoding Q Γ) : Cut (Tape' Q Γ) → Term → Prop where
  | tip {h : Heap Q Γ} {x} : h.Represents x → Shows e (.tip x) (e.checkpoint h)
  | wrap (c : Context) {cut t} : Shows e cut t → Shows e cut (c.fill t)
  | one (b : Bool) (other : Term) {cut t} : Shows e cut t →
      Shows e (.one b cut) (if b then app other t else app t other)
  | both {l r t u} : Shows e l t → Shows e r u → Shows e (.both l r) (app t u)

abbrev Enabled (δ : Choices Q Γ) (blank : Γ) (b : Bool) (c d : Tape' Q Γ) :=
  Heap.tapeStep (δ b) blank c = some d

/-- Grow one chosen tip. A sibling at any earlier split is left intact. -/
inductive Grow (δ : Choices Q Γ) (blank : Γ) : Cut (Tape' Q Γ) → Cut (Tape' Q Γ) → Prop where
  | one {x y b} : Enabled δ blank b x y → Grow δ blank (.tip x) (.one b (.tip y))
  | both {x y z} : Enabled δ blank false x y → Enabled δ blank true x z →
      Grow δ blank (.tip x) (.both (.tip y) (.tip z))
  | underOne (b) {a a'} : Grow δ blank a a' → Grow δ blank (.one b a) (.one b a')
  | underLeft (r) {l l'} : Grow δ blank l l' → Grow δ blank (.both l r) (.both l' r)
  | underRight (l) {r r'} : Grow δ blank r r' → Grow δ blank (.both l r) (.both l r')

private theorem branch_reach (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ)
    {h : Heap Q Γ} {x y : Tape' Q Γ} (rep : h.Represents x) (b : Bool)
    (move : Enabled δ blank b x y) :
    let e := compiled tags δ blank
    let g := (Compiled.encoding tags (δ b) blank).table
    ∃ u, Reach (app g (contextArg e h)) u ∧ Shows e (.tip y) u := by
  let e := compiled tags δ blank
  have rel := Heap.machine_step_correct (δ b) blank rep
  rw [show Heap.tapeStep (δ b) blank x = some y from move] at rel
  cases live : Heap.machineStep (δ b) blank h with
  | none => simp [live,Heap.Related] at rel
  | some h' =>
    have rep' : h'.Represents y := by simpa [live,Heap.Related] using rel
    obtain ⟨ctx,path⟩ := realize (child tags δ blank b h h' rep.2.1 live)
    exact ⟨_,path,.wrap ctx (.tip rep')⟩

private theorem expanded (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ)
    {h : Heap Q Γ} {x : Tape' Q Γ} (rep : h.Represents x) :
    let e := compiled tags δ blank
    let run := fun b => app (Compiled.encoding tags (δ b) blank).table (contextArg e h)
    ∃ c : Context, Reach (e.checkpoint h) (c.fill (app (run false) (run true))) := by
  let e := compiled tags δ blank
  obtain ⟨n,p,_,track⟩ := fork_call e h rep.2.1
  obtain ⟨ctx,r⟩ := realize (show Native _ _ from ⟨n,p,track⟩)
  exact ⟨ctx,r.trans (ctx.lift (Relation.ReflTransGen.single (Step.root ..)))⟩

/-- Online forward lifting from a term already realizing the current cut.
This is stronger than restarting the seed for each desired depth. -/
theorem update (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) {cut cut' t}
    (shown : Shows (compiled tags δ blank) cut t) (growth : Grow δ blank cut cut') :
    ∃ u, Reach t u ∧ Shows (compiled tags δ blank) cut' u := by
  induction shown generalizing cut' with
  | @tip h x rep =>
    obtain ⟨ctx,r⟩ := expanded tags δ blank rep
    cases growth with
    | @one _ y b move =>
      obtain ⟨u,p,image⟩ := branch_reach tags δ blank rep b move
      cases b with
      | false => exact ⟨_,r.trans (ctx.lift (pair_reach p .refl)),.wrap ctx (.one false _ image)⟩
      | true => exact ⟨_,r.trans (ctx.lift (pair_reach .refl p)),.wrap ctx (.one true _ image)⟩
    | both a b =>
      obtain ⟨u,p,image⟩ := branch_reach tags δ blank rep false a
      obtain ⟨v,q,other⟩ := branch_reach tags δ blank rep true b
      exact ⟨_,r.trans (ctx.lift (pair_reach p q)),.wrap ctx (.both image other)⟩
  | wrap ctx _ ih =>
    obtain ⟨u,h,show'⟩ := ih growth
    exact ⟨_,ctx.lift h,.wrap ctx show'⟩
  | @one b other cut t img ih =>
    cases growth with
    | underOne _ move =>
      obtain ⟨u,h,show'⟩ := ih move
      cases b with
      | false => exact ⟨_,pair_reach h .refl,.one false other show'⟩
      | true => exact ⟨_,pair_reach .refl h,.one true other show'⟩
  | @both l r t u a b il ir =>
    cases growth with
    | underLeft _ move =>
      obtain ⟨v,h,show'⟩ := il move
      exact ⟨_,pair_reach h .refl,.both show' b⟩
    | underRight _ move =>
      obtain ⟨v,h,show'⟩ := ir move
      exact ⟨_,pair_reach .refl h,.both a show'⟩

theorem frontier (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ)
    (x : Tape' Q Γ) (cut : Cut (Tape' Q Γ))
    (history : Relation.ReflTransGen (Grow δ blank) (.tip x) cut) :
    let e := compiled tags δ blank
    ∃ u, Reach (e.checkpoint (Heap.initial x)) u ∧ Shows e cut u := by
  induction history with
  | refl => exact ⟨_,.refl,.tip (Heap.represents_initial x)⟩
  | tail init more ih =>
    obtain ⟨u,r,img⟩ := ih
    obtain ⟨v,s,next⟩ := update tags δ blank img more
    exact ⟨v,r.trans s,next⟩

end MultiwayCuts
#print axioms MultiwayCuts.frontier
#print axioms MultiwayCuts.update
