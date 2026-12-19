import MultiwayProduct
import MultiwayPermissions
import MultiwayFuel

/-! A concrete all-reducts observer of finite ideals of binary-machine
histories, with exact finite range and native checkpoint provenance. -/
namespace MultiwayExact
open TwoScans TwoScans.Term TwoScans.Frames DirectMemory DirectS
open MultiwayFork MultiwayCuts MultiwayHistories MultiwayFinitePast MultiwayReport MultiwayProduct
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

def boundedNative (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) : Term → SetOfWords
  | .app (.app .s header) body =>
    ((thaw header).bind (Decode.read tags)).elim ∅ (fun x =>
      collect (MultiwayFuel.witnessAtMost (size body) tags δ blank x) body)
  | _ => ∅

theorem bounded_eq (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) :
    boundedNative tags δ blank = MultiwayRetrospective.observe tags δ blank := by
  funext t
  cases t with
  | s => rfl
  | app l body =>
    cases l with
    | s => rfl
    | app k header =>
     cases k with
     | app _ _ => rfl
     | s =>
      simp only [boundedNative,MultiwayRetrospective.observe,MultiwayReport.read]
      cases hx : (thaw header).bind (Decode.read tags) with
      | none => rfl
      | some x =>
       change collect _ body = collect _ body
       have bound (w u) (h : MultiwayFuel.witnessAtMost (size body) tags δ blank x w = some u) : w.length ≤ size u :=
        MultiwayExhibit.witness_size tags δ blank x ((MultiwayFuel.witnessAtMost_spec ..).mp h).1
       ext w
       rw [collects bound,collects (fun _ _ => MultiwayExhibit.witness_size tags δ blank x)]
       constructor
       · rintro ⟨u,h,p⟩
         exact ⟨u,((MultiwayFuel.witnessAtMost_spec ..).mp h).1,p⟩
       · rintro ⟨u,h,p⟩
         exact ⟨u,(MultiwayFuel.witnessAtMost_spec ..).mpr ⟨h,size_reachable p⟩,p⟩

def start (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (x : Tape Q Γ) : Term :=
  pair (encoded tags δ blank x) MultiwayPermissions.generator

def readSet (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) : Term → SetOfWords :=
  masked (boundedNative tags δ blank) MultiwayPermissions.opened

theorem all_branches (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (x : Tape Q Γ) :
    let E := start tags δ blank x
    let D := readSet tags δ blank
    let valid := fun w => ∃ y, Run δ blank x w y
    Guarantees E D valid ∧ Exact E D valid := by
  unfold start readSet
  rw [bounded_eq]
  apply product (MultiwayRetrospective.history_sets tags δ blank x)
    ⟨MultiwayPermissions.monotone,MultiwayPermissions.prefix,MultiwayPermissions.exact_range⟩
  rintro a b ⟨y,run⟩
  exact prefix_run δ blank a b run

theorem native_ancestor (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (x y : Tape Q Γ)
    (w : History) (t : Term) (rt : Reach (start tags δ blank x) t)
    (run : Run δ blank x w y) (obs : w ∈ readSet tags δ blank t) :
    let e := compiled tags δ blank
    ∃ (v : Term) (c : Context) (h : Heap Q Γ),
      Reach (start tags δ blank x) v ∧ Reach v t ∧
      v = c.fill (e.checkpoint h) ∧ Decode.read tags (e.checkpoint h) = some y := by
  obtain ⟨l,r,rfl,rl,rr⟩ := pair_cone rt
  have hm := (Finset.mem_inter.mp obs).1
  change w ∈ boundedNative tags δ blank l at hm
  rw [bounded_eq] at hm
  obtain ⟨u,h,ctx,ru,ul,eq,read⟩ := MultiwayRetrospective.native_ancestor tags δ blank x y w l rl run hm
  let hctx := Context.left (.right .s (.right (app .s (freeze (seed tags δ blank x))) ctx)) r
  refine ⟨_,hctx,h,pair_lift ru rr,pair_lift ul .refl,?_,read⟩
  rw [eq]
  rfl

theorem linear (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) :
    ∃ a b, ∀ x, size (start tags δ blank x) ≤ a + b*(x.focus.length+x.opposite.length) := by
  obtain ⟨a,b,h⟩ := input_linear tags δ blank
  refine ⟨1+a+size MultiwayPermissions.generator,b,fun x => ?_⟩
  have := h x
  simp only [start,pair,size]; omega

end MultiwayExact
#print axioms MultiwayExact.all_branches
#print axioms MultiwayExact.native_ancestor
#print axioms MultiwayExact.linear
