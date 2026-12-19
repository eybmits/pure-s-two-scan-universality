import DepthEnumerate

namespace DepthS.Generation
open TwoScans TwoScans.Term TwoScans.Automata TwoScans.Frames
open DirectReader (normalFold normalFold_run)
open Shield.Universal (code code_inj)
open Shield.Universal.Enumeration (Entry tag join)
local infixl:70 " ⋄ " => Term.app

variable {Q : Type} {N : Nat}

def grow (A : Fold Q) (xs : List (Edge N Q)) :=
  xs.flatMap fun p => xs.flatMap fun q => xs.flatMap fun r =>
    (List.finRange (period N)).flatMap fun d => next A d p q r

def stage (N : Nat) (A : Fold Q) (n : Nat) : List (Edge N Q) :=
  Nat.rec [line A none s s] (fun _ xs => grow A xs) n

variable (A : Fold Q)

theorem sound (n : Nat) {e : Edge N Q} (h : e ∈ stage N A n) : Valid A e := by
  induction n generalizing e with
  | zero => exact ⟨none,s,s,List.mem_singleton.mp h,0,rfl⟩
  | succ n ih =>
    change e ∈ grow A (stage N A n) at h
    simp only [grow,List.mem_flatMap] at h
    obtain ⟨_,i,_,j,_,k,d,_,he⟩ := h
    exact advance A d (ih i) (ih j) (ih k) he

theorem emit {n : Nat} {d : Phase N} {p q r e : Edge N Q} (hp : p ∈ stage N A n)
    (hq : q ∈ stage N A n) (hr : r ∈ stage N A n) (he : e ∈ next A d p q r) :
    e ∈ stage N A (n+1) :=
  List.mem_flatMap.mpr ⟨p,hp,List.mem_flatMap.mpr ⟨q,hq,List.mem_flatMap.mpr
    ⟨r,hr,List.mem_flatMap.mpr ⟨d,List.mem_finRange d,he⟩⟩⟩⟩

theorem later {n m : Nat} {p : Edge N Q} (h : p ∈ stage N A n) (le : n ≤ m) :
    p ∈ stage N A m := by
  induction le with
  | refl => exact h
  | step _ ih => exact emit A (d:=pos N 0) ih ih ih (by simp [next])

def Seen (e : Edge N Q) := ∃ n, e ∈ stage N A n

theorem close (d : Phase N) {p q r e : Edge N Q}
    (hp : Seen A p) (hq : Seen A q) (hr : Seen A r) (he : e ∈ next A d p q r) :
    Seen A e := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hq
  obtain ⟨k,hk⟩ := hr
  exact ⟨i+j+k+1,emit A (later A hi (by omega)) (later A hj (by omega))
    (later A hk (by omega)) he⟩

theorem diagonal (N : Nat) (t : Term) : Seen A (line (N:=N) A none t t) := by
  induction t with
  | s => exact ⟨0,List.mem_singleton_self _⟩
  | app _ _ ih jh =>
    apply close A (pos N 0) ih jh ih
    simp only [next,List.mem_append,List.mem_cons]
    exact .inl (.inl (.inl (.inl (.inr (.inl rfl)))))

theorem single {a b : Term} {d : Nat} (h : contract N d a=some b) :
    Seen A (line A (some (pos N d)) a b) := by
  induction a generalizing d b with
  | s => contradiction
  | app l r ih jh =>
    rw [contract] at h
    split at h
    · rename_i both
      unfold root at h
      split at h
      · next x y =>
          cases h
          have ha : nf x=true ∧ nf y=true ∧ nf r=true := by
            simpa [nf,root,Bool.and_assoc] using both
          apply close A (pos N d) (diagonal A N x) (diagonal A N y) (diagonal A N r)
          simp only [next,line,List.mem_append,mem_offer,normal]
          exact .inl (.inl (.inl (.inr ⟨by simp [ha.1,ha.2.1,ha.2.2],rfl⟩)))
      · contradiction
    · split at h
      · rename_i dir
        obtain ⟨u,eu,rfl⟩ := Option.map_eq_some_iff.mp h
        have z : priority N d=true ∨ nf l=true := by
          simp only [Bool.or_eq_true,Bool.and_eq_true] at dir
          exact dir.elim Or.inr (fun q => .inl q.2)
        apply close A (pos N d) (diagonal A N l) (jh eu) (diagonal A N l)
        simp only [next,line,List.mem_append,mem_offer,normal,lift_iff,next_pos,prio]
        exact .inl (.inr ⟨⟨trivial,z⟩,rfl⟩)
      · rename_i dir
        obtain ⟨u,eu,rfl⟩ := Option.map_eq_some_iff.mp h
        have z : priority N d=false ∨ nf r=true := by
          cases a : priority N d <;> cases b : nf r <;> simp_all only [Bool.not_false,
            Bool.true_and,Bool.or_true,not_true_eq_false,or_true,true_or,eq_self]
        apply close A (pos N d) (ih eu) (diagonal A N r) (diagonal A N r)
        simp only [next,line,List.mem_append,mem_offer,normal,lift_iff,next_pos,prio]
        exact .inl (.inl (.inr ⟨⟨trivial,z⟩,rfl⟩))

theorem complete (N : Nat) (a : Term) (n : Nat) :
    Seen A (line (N:=N) A none a (run N 0 n a)) := by
  induction n with
  | zero => exact diagonal A N a
  | succ n ih =>
    rw [run_succ]
    cases h : contract N 0 (run N 0 n a) with
    | none => exact ih
    | some u =>
      apply close A (pos N 0) ih (single A h) ih
      simp only [next,line,List.mem_append,mem_offer]
      exact .inr ⟨Bool.and_eq_true_iff.mpr ⟨zero_iff.mpr ⟨rfl,rfl⟩,decide_eq_true trivial⟩,rfl⟩

end DepthS.Generation
