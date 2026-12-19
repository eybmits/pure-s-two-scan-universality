import DepthOutermost

/-! Any property of the entire trace of a fixed finite bottom-up observer
has a regular extension from this family of seeds. The extension is
nonuniform in the property of traces. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
open TwoScans.Automata
namespace Head
open Live.HeadOrder (run)
local notation "lo" => Live.HeadOrder.contract
open Expr
local infixl:70 " ◇ " => Expr.ap

variable {A : Type} (f : Fold A) (k : Fin 7 → A)

def pattern : Expr → Term → Prop
  | atomS,t => t=s
  | var i,t => f.run t=k i
  | ap a b,t => ∃ l r, t=app l r ∧ pattern a l ∧ pattern b r

theorem regular_pattern [FinStates A] (e : Expr) : Regular (pattern f k e) := by
  classical
  induction e with
  | atomS => exact regular_leaf
  | var i =>
    exact ⟨_,inferInstance,f,fun x => decide (x=k i),fun _ => decide_eq_true_iff⟩
  | ap _ _ ih jh => exact regular_app ih jh

def holes : Expr → List (Fin 7)
  | atomS => []
  | var i => [i]
  | ap a b => holes a ++ holes b

theorem filled (e : Expr) (σ : Val) :
    pattern f k e (ev σ e) ↔ ∀ i ∈ holes e, summary f σ i = k i := by
  induction e with
  | atomS => simp [pattern,ev,holes]
  | var => simp [pattern,ev,holes,summary]
  | ap l r ih jh =>
    simp only [pattern,ev,app.injEq,holes,List.mem_append]
    constructor
    · rintro ⟨_,_,⟨rfl,rfl⟩,a,b⟩ i (h|h)
      · exact ih.mp a i h
      · exact jh.mp b i h
    · exact fun a => ⟨_,_,⟨rfl,rfl⟩,ih.mpr (fun i h => a i (.inl h)),
        jh.mpr (fun i h => a i (.inr h))⟩

theorem all_fields : ∀ i : Fin 7, i ∈ holes start := by decide

theorem at_start (σ : Val) : pattern f k start (ev σ start) ↔ summary f σ = k := by
  rw [filled]
  exact ⟨fun h => funext (fun i => h i (all_fields i)),fun h i _ => congrFun h i⟩

private theorem disjoin {P R : Term → Prop} (hp : Regular P) (hr : Regular R) :
    Regular (fun t => P t ∨ R t) := by
  obtain ⟨A,a,f,x,i⟩ := hp
  obtain ⟨B,b,g,y,j⟩ := hr
  let _ := a
  let _ := b
  refine ⟨_,inferInstance,f.zip g,fun p => x p.1 || y p.2,?_⟩
  intro t
  rw [Fold.zip_run]; simp [i,j]

private theorem emptyReg : Regular (fun _ => False) :=
  ⟨Bool,inferInstance,⟨false,fun _ _ => false⟩,fun _ => false,by simp⟩

private theorem anyReg {I : Type} (xs : List I) (Y : I → Prop)
    (L : I → Term → Prop) (h : ∀ i, Regular (L i)) :
    Regular (fun t => ∃ i ∈ xs, Y i ∧ L i t) := by
  classical
  induction xs with
  | nil => simpa using emptyReg
  | cons i xs ih =>
    have e : (fun t => ∃ j ∈ i::xs, Y j ∧ L j t) =
        (fun t => (Y i ∧ L i t) ∨ ∃ j ∈ xs, Y j ∧ L j t) := by
      funext t
      simp only [List.mem_cons]
      apply propext
      constructor
      · rintro ⟨j,rfl|h,p⟩
        · exact .inl p
        · exact .inr ⟨_,h,p⟩
      · rintro (p|⟨j,h,p⟩)
        · exact ⟨_,.inl rfl,p⟩
        · exact ⟨_,.inr h,p⟩
    rw [e]
    apply disjoin _ ih
    by_cases q : Y i
    · simpa only [q,true_and] using h i
    · simp only [q,false_and]
      exact emptyReg

def trace (t : Term) (i : Nat) := f.run (Live.HeadOrder.run t i)

/-- The observer is arbitrary, as is the property of its entire trace.
A single tree language works for every machine and every encoded tape. -/
theorem trace_regular [FinStates A] (P : (Nat → A) → Prop) :
    ∃ L, Regular L ∧ ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
      (d : Device α β) (x : Tape α β), L (d.seed x) ↔ P (trace f (d.seed x)) := by
  classical
  let _ : Inhabited A := ⟨f.leaf⟩
  let Y (q : Fin 7 → A) := ∃ τ, Valid τ ∧ summary f τ=q ∧ P (trace f (ev τ start))
  refine ⟨_,anyReg FinStates.enum Y (fun q => pattern f q start) (fun q =>
    regular_pattern f q start),?_⟩
  intro α β _ _ d x
  obtain ⟨σ,hs,e⟩ := representation d x
  rw [e]
  constructor
  · rintro ⟨q,_,⟨τ,ht,c,p⟩,a⟩
    have eq : trace f (ev τ start)=trace f (ev σ start) :=
      funext (same_trace f ht hs (c.trans ((at_start f q σ).mp a).symm))
    exact eq ▸ p
  · exact fun h => ⟨summary f σ,FinStates.covers _,⟨σ,hs,rfl,h⟩,(at_start f _ σ).mpr rfl⟩

theorem eventual_regular {P : Term → Prop} (hp : Regular P) :
    ∃ L, Regular L ∧ ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
      (d : Device α β) (x : Tape α β),
        L (d.seed x) ↔ ∃ i, P (Live.HeadOrder.run (d.seed x) i) := by
  obtain ⟨A,a,f,acc,h⟩ := hp
  let _ := a
  obtain ⟨L,u,v⟩ := trace_regular f (fun w => ∃ i, acc (w i)=true)
  exact ⟨L,u,fun d x => by simpa only [trace,h] using v d x⟩

end Head
end DepthS
