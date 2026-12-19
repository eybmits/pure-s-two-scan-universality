import DepthFinite

/-! Any fixed history word and output test give a regular predicate on
raw S terms. The automata have no transition table of the source. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
variable {X : Type} {N p q n : Nat} {t u v l r a b : Term}
open TwoScans.Automata
open DirectReader (normalFold normalFold_run)
open Generation (Phase pos next_pos)
variable {I Q : Type} {P : Term → Prop}

def DFA.prefix (A : DFA I) (i : I) (b : Bool) : DFA (Option (Option I)) where
  read
    | none,_ => none
    | some none,d => if d=b then some (some i) else none
    | some (some j),d => some (some (A.read j d))
  accept
    | some (some j) => A.accept j
    | _ => false

theorem DFA.singleton (w : List Bool) :
    ∃ (I : Type) (_ : FinStates I) (A : DFA I) (i : I),
      ∀ v, A.accept (v.foldl A.read i)=true ↔ v=w := by
  induction w with
  | nil =>
    let A : DFA Bool := ⟨fun _ _ => false,id⟩
    refine ⟨Bool,inferInstance,A,true,?_⟩
    have off (v) : List.foldl A.read false v=false := by
      induction v with
      | nil => rfl
      | cons x v ih => exact ih
    rintro (_|⟨d,v⟩)
    · exact iff_of_true rfl rfl
    · change v.foldl A.read false=true ↔ _
      simp [off]
  | cons b w ih =>
    obtain ⟨I,si,A,i,h⟩ := ih
    have := si
    let B := A.prefix i b
    have off (v) : List.foldl B.read none v=none := by
      induction v with
      | nil => rfl
      | cons d v ih => exact ih
    have live (v j) :
        List.foldl B.read (some (some j)) v = some (some (List.foldl A.read j v)) := by
      induction v generalizing j with
      | nil => rfl
      | cons d v ih => exact ih _
    refine ⟨_,inferInstance,B,some none,?_⟩
    rintro (_|⟨d,v⟩)
    · simp [B,DFA.prefix]
    · change B.accept (v.foldl B.read (if d=b then some (some i) else none)) =true ↔ _
      by_cases q : d=b
      · rw [ite_eq_left q,live,q,List.cons.injEq]
        exact (h v).trans ⟨fun z => ⟨rfl,z⟩,And.right⟩
      · rw [ite_eq_right q,off]
        simp [B,DFA.prefix,q]

theorem regular_history (N p : Nat) (w : List Bool) (reg : Regular P) :
    Regular (fun t => ∃ e ∈ collect N p t w, P e.1) := by
  obtain ⟨I,si,A,i,h⟩ := DFA.singleton w
  have := si
  obtain ⟨Q,sq,B,f,z⟩ := regular_query A reg N p i
  exact ⟨Q,sq,B,f,fun t => by simp [z,query,h]⟩

theorem regular_visible (N : Nat) (w : List Bool) :
    Regular (fun t => visible N t w=true) := by
  have any : Regular (fun _ => True) :=
    ⟨Unit,inferInstance,⟨(),fun _ _ => ()⟩,fun _ => true,fun _ => iff_of_true rfl trivial⟩
  cases w with
  | nil => exact ⟨Unit,inferInstance,⟨(),fun _ _ => ()⟩,fun _ => true,fun _ => iff_of_true rfl rfl⟩
  | cons b w =>
    obtain ⟨Q,sq,B,f,z⟩ := regular_history N 0 (b::w) any
    refine ⟨Q,sq,B,f,fun t => ?_⟩
    simp only [z,visible]
    cases collect N 0 t (b::w) <;> simp

theorem regular_token (N : Nat) (w : List Bool) (a : Live.Stream.Token) :
    Regular (fun t => glyph a ∈ (collect N 0 t w).map Prod.fst) := by
  obtain ⟨Q,sq,B,f,z⟩ := regular_history N 0 w (regular_exact (glyph a))
  exact ⟨Q,sq,B,f,fun t => by simp [z,List.mem_map]⟩

end Branch
end DepthS
