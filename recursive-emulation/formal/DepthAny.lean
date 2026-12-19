import DepthLanguage

/-! No false outputs off a selected path. Every literal token anywhere
in a snapshot belongs to a visible source action. Every specified
history can be exposed from every reachable snapshot. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
variable {X : Type} {N p q n : Nat} {t u v l r a b : Term}
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
local notation "Key" => Desc.Tag Q Γ
open DirectMemory.Compiled (resultTag)
open Live.Stream (Token)
open Shield.Universal (code)

theorem all_locations (N p : Nat) (t : Term) (e : Event) :
    e ∈ receipts t ↔ ∃ w, e ∈ collect N p t w := by
  induction t generalizing p with
  | s => simp [receipts,collect]
  | app l r ih jh =>
    change e ∈ receipts l ++ entryAt l r ++ receipts r ↔ _
    rw [List.mem_append,List.mem_append,ih (p+1),jh (p+1)]
    cases j : junction N p l r
    · have a (w) : collect N p (l ⋄ r) w = collect N (p+1) l w ++
          takeHere w (entryAt l r) ++ collect N (p+1) r w := by
        rw [collect.eq_def]; dsimp only; rw [j]; rfl
      simp only [a,List.mem_append,exists_or]
      have k : (∃ w, e ∈ takeHere w (entryAt l r)) ↔ e ∈ entryAt l r := by
        constructor
        · rintro ⟨(_|⟨b,w⟩),g⟩
          · exact g
          · contradiction
        · exact fun g => ⟨[],g⟩
      rw [k]
    · simp [junction] at j
      have z : entryAt l r=[] := by simp [entryAt,event,eye_off j.1.2]
      simp only [z,List.not_mem_nil,or_false,show ∀ w, collect N p (l ⋄ r) w =
          match w with
          | [] => []
          | false::v => collect N (p+1) l v
          | true::v => collect N (p+1) r v from fun w => by
            rw [collect.eq_def]; dsimp only
            have yes : junction N p l r=true := by simp [junction,j]
            rw [yes]; rfl]
      constructor
      · rintro (⟨w,h⟩|⟨w,h⟩)
        · exact ⟨false::w,h⟩
        · exact ⟨true::w,h⟩
      · rintro ⟨(_|⟨d,w⟩),h⟩
        · contradiction
        cases d
        · exact .inl ⟨w,h⟩
        · exact .inr ⟨w,h⟩

theorem any_token (N : Nat) (t : Term) (a : Token) :
    mark a <:+: code t ↔ ∃ w, glyph a ∈ (collect N 0 t w).map Prod.fst := by
  rw [←slide_iff,slide_code,text_eq,List.mem_filterMap]
  constructor
  · rintro ⟨e,g,h⟩
    obtain ⟨w,j⟩ := (all_locations N 0 t e).mp g
    exact ⟨w,List.mem_map.mpr ⟨e,j,symbol_iff.mp h⟩⟩
  · rintro ⟨w,g⟩
    obtain ⟨e,j,h⟩ := List.mem_map.mp g
    exact ⟨e,(all_locations N 0 t e).mpr ⟨_,j⟩,symbol_iff.mpr h⟩

theorem snoc (w : List Bool) (ne : w ≠ []) : ∃ v d, w=v++[d] := by
  induction w with
  | nil => contradiction
  | cons b w ih =>
    by_cases q : w=[]
    · subst w; exact ⟨[],b,rfl⟩
    obtain ⟨v,d,e⟩ := ih q
    exact ⟨b::v,d,by rw [e]; rfl⟩

namespace Machine₂
variable (m : Machine₂ Q Γ) (x : Tape Q Γ)
variable (path₀ : Reach m.slots 0 (m.seed x) t)

include path₀

theorem raw (a : Token) :
    mark a <:+: code t ↔
      ∃ w d, visible m.slots t (w++[d])=true ∧ m.token x w d=a := by
  rw [any_token m.slots]
  constructor
  · rintro ⟨w,k⟩
    have ne : w ≠ [] := by
      intro eq
      obtain ⟨_,g⟩ := m.at_state x path₀
      rw [eq,g.read] at k
      simp [Protocol.expected] at k
    obtain ⟨v,d,rfl⟩ := snoc w ne
    rw [m.observes x path₀] at k
    split at k
    · rename_i h
      have a0 := List.mem_singleton.mp k
      have eq := congrArg symbol a0
      simp only [symbol_glyph,Option.some.injEq] at eq
      exact ⟨v,d,h,eq.symm⟩
    · contradiction
  · rintro ⟨w,d,h,rfl⟩
    exact ⟨_,by rw [m.observes x path₀ w d,h]; simp⟩

theorem expose (w : List Bool) :
    ∃ u, Reach m.slots 0 t u ∧ visible m.slots u w=true := by
  suffices ∀ n w, List.length w ≤ n → ∃ u, Reach m.slots 0 t u ∧ visible m.slots u w=true
    from this w.length w le_rfl
  intro n
  induction n with
  | zero =>
    intro v z
    have := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero z)
    subst v; exact ⟨_,.refl,rfl⟩
  | succ n ih =>
    intro v z
    by_cases ne : v=[]
    · subst v; exact ⟨_,.refl,rfl⟩
    obtain ⟨a,d,rfl⟩ := snoc v ne
    obtain ⟨u,k,h⟩ := ih a (by simpa using z)
    cases e : visible m.slots u (a++[d])
    · obtain ⟨_,_,_,_,one,_⟩ := m.multiway x (path₀.trans k)
      obtain ⟨_,path,r,_⟩ := one a d h e
      exact ⟨_,k.trans path.reach,by rw [r]; simp⟩
    · exact ⟨_,k,e⟩

theorem reach_token (a : Token) :
    (∃ u, Reach m.slots 0 t u ∧ mark a <:+: code u) ↔ ∃ w d, m.token x w d=a := by
  constructor
  · rintro ⟨u,k,j⟩
    obtain ⟨w,d,_,eq⟩ := (m.raw x (path₀.trans k) a).mp j
    exact ⟨w,d,eq⟩
  · rintro ⟨w,d,eq⟩
    obtain ⟨u,k,h⟩ := m.expose x path₀ (w++[d])
    exact ⟨u,k,(m.raw x (path₀.trans k) a).mpr ⟨w,d,h,eq⟩⟩

end Machine₂
end Branch
end DepthS
