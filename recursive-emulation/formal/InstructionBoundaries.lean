import ActionFutures

/-!
Binary paths return to the ready state exactly at source instruction
boundaries. Every legal partial code extends to such a boundary. This
rules out dead paths caused solely by the binary conversion.
-/
namespace Shield.FiniteBranching
open DirectMemory MultiwayFork
open MultiwayProduct (History)
open TwoScans
open MultiwayObstruction (Reach)

variable {Q Γ : Type} [Inhabited Γ] {N : Nat}


private theorem peel (M : Table Q Γ N) (i : Fin (N+1)) (c y : Config Q Γ) (w : History)
    (h : walk (binary M) (pick i c) w = some (ready y)) :
    (w = [] ∧ i.val = 0) ∨ ∃ n d v, w = choose n d ++ v := by
  cases w with
  | nil =>
    have e : pick i c = (ready y : Config (Ctrl Q N) Γ) := Option.some.inj h
    have eq : i = 0 := Phase.pick.inj (congrArg (fun x => x.1.2) e)
    exact .inl ⟨rfl,by rw [eq]; rfl⟩
  | cons b w =>
    cases b with
    | false =>
      cases w with
      | nil =>
        cases e : (M.row c.1 c.2.head)[i.val]? <;> simp [walk,step,pick,binary,ready,e] at h
      | cons a w =>
        cases a with
        | false => exact .inr ⟨0,none,w,rfl⟩
        | true =>
          cases w with
          | cons d w => exact .inr ⟨0,some d,w,rfl⟩
          | nil =>
            cases e : (M.row c.1 c.2.head)[i.val]? with
            | none => simp [walk,step,pick,binary,ready,e] at h
            | some z => cases hd : z.dir <;> simp [walk,step,pick,binary,ready,e,hd] at h
    | true =>
      cases w with
      | nil =>
        by_cases e : i.val + 1 < (M.row c.1 c.2.head).length <;>
          simp [walk,step,pick,binary,ready,e] at h
      | cons b w =>
        cases b with
        | true =>
          by_cases e : i.val + 1 < (M.row c.1 c.2.head).length <;>
            simp [walk,step,pick,binary,ready,e] at h
        | false =>
          rw [show true::false::w = [true,false] ++ w from rfl,walk_append,skip] at h
          split at h
          · rename_i e
            let j : Fin (N+1) := ⟨i.val + 1,lt_of_lt_of_le e (M.bound _ _)⟩
            rcases peel M j c y w h with ⟨_,bad⟩ | ⟨n,d,v,rfl⟩
            · simp [j] at bad
            · exact .inr ⟨n+1,d,v,rfl⟩
          · contradiction
termination_by w.length

theorem boundary (M : Table Q Γ N) (c y : Config Q Γ) (w : History) :
    walk (binary M) (ready c) w = some (ready y) ↔
      ∃ v, w = encode v ∧ path M c v = some y := by
  constructor
  · intro h
    rcases peel M 0 c y w h with ⟨rfl,_⟩ | ⟨n,d,u,rfl⟩
    · exact ⟨[],rfl,congrArg some (ready_inj (N:=N) (Option.some.inj h))⟩
    · rw [walk_append,show choose n d = code (n,d) from rfl,code_exact] at h
      cases e : next M c (n,d) with
      | none => rw [e] at h; contradiction
      | some z =>
        rw [e] at h
        obtain ⟨v,rfl,p⟩ := (boundary M z y u).mp h
        exact ⟨(n,d)::v,rfl,by rw [path,e]; exact p⟩
  · rintro ⟨v,rfl,p⟩; rw [path_exact,p]; rfl
termination_by w.length
decreasing_by
  have e₁ : w = choose n d ++ u := by assumption
  rw [e₁,List.length_append]
  have := (code_size n d).1
  omega

def valid (M : Table Q Γ N) (z : Config (Ctrl Q N) Γ) : Prop :=
  match z.1.2 with
  | .pick i => i.val = 0 ∨ i.val < (M.row z.1.1 z.2.head).length
  | .back i => i.val < (M.row z.1.1 (z.2.move .left).head).length
  | _ => True

theorem keeps_valid {M : Table Q Γ N} {x y : Config (Ctrl Q N) Γ} {b : Bool}
    (v : valid M x) (h : step (binary M) x b = some y) : valid M y := by
  rcases x with ⟨⟨q,f⟩,t⟩
  cases f with
  | pick i =>
    cases b with
    | false =>
      cases e : (M.row q t.head)[i.val]? <;> simp [step,binary,e] at h
      rw [←h]
      trivial
    | true =>
      by_cases e : i.val + 1 < (M.row q t.head).length <;> simp [step,binary,e] at h
      rw [←h]; simp [valid,e]
  | back i =>
    cases b <;> simp [step,binary] at h
    rw [←h]
    exact .inr v
  | confirm d =>
    cases d <;> cases b <;> simp [step,binary] at h <;> rw [←h] <;> simp [valid]
  | finish d =>
    by_cases e : b = d <;> simp [step,binary,e] at h
    rw [←h]; simp [valid]

theorem valid_completion {M : Table Q Γ N} (x : Config (Ctrl Q N) Γ) (v : valid M x) :
    ∃ bits y, walk (binary M) x bits = some (ready y) := by
  have pick_done (q : Q) (t : Turing.Tape Γ) (i : Fin (N+1))
      (h : i.val < (M.row q t.head).length) :
      ∃ bits y, walk (binary M) (pick i (q,t)) bits = some (ready y) := by
    let r := (M.row q t.head)[i.val]
    have eq : (M.row q t.head)[i.val]? = some r := List.getElem?_eq_getElem h
    refine ⟨choose 0 r.dir,(r.state,motion r.dir (t.write r.write)),?_⟩
    rw [fire]; simp [applyRow,eq]
  rcases x with ⟨⟨q,f⟩,t⟩
  cases f with
  | pick i =>
    rcases v with zero | row
    · have h : i = 0 := Fin.ext zero
      subst i
      exact ⟨[],(q,t),rfl⟩
    · exact pick_done q t i row
  | back i =>
    obtain ⟨bs,y,h⟩ := pick_done q (t.move .left) i v
    exact ⟨false::bs,y,by simpa [walk,step,binary,pick] using h⟩
  | confirm d =>
    cases d with
    | none => exact ⟨[false],(q,t.move .left),by simp [walk,step,binary,ready,pick]⟩
    | some b =>
      exact ⟨[true,b],(q,(t.move .left).move (if b then .right else .left)),
        by simp [walk,step,binary,ready,pick]⟩
  | finish b =>
    exact ⟨[b],(q,t.move (if b then .right else .left)),by simp [walk,step,binary,ready,pick]⟩

theorem walk_valid {M : Table Q Γ N} {x y : Config (Ctrl Q N) Γ} {w : History}
    (v : valid M x) (h : walk (binary M) x w = some y) : valid M y := by
  induction w generalizing x with
  | nil => cases Option.some.inj (show some x = some y from h); exact v
  | cons b w ih =>
    rw [walk] at h
    obtain ⟨z,e,r⟩ := Option.bind_eq_some_iff.mp h
    exact ih (keeps_valid v e) r

theorem binary_prefix (M : Table Q Γ N) (x : Tape Q Γ) (w : History)
    (h : Legal (binary M) default (prepare N x) w) :
    ∃ v : List Act, w <+: encode v ∧ ∃ y, path M (lift x) v = some y := by
  obtain ⟨z,r⟩ := h
  have e := (walk_iff _ _ _ _).mpr ⟨z,r,rfl⟩
  rw [prepared] at e
  have ini : valid M (ready (lift x)) := by simp [valid,ready,pick]
  obtain ⟨bits,y,q⟩ := valid_completion _ (walk_valid ini e)
  have stop : walk (binary M) (ready (lift x)) (w ++ bits) = some (ready y) := by
    rw [walk_append,e]; exact q
  obtain ⟨v,eq,p⟩ := (boundary _ _ _ _).mp stop
  exact ⟨v,⟨bits,eq⟩,y,p⟩

theorem exits (M : Table Q Γ N) (c : Config Q Γ) :
    (∀ b, step (binary M) (ready c) b = none) ↔ M.row c.1 c.2.head = [] := by
  cases h : M.row c.1 c.2.head with
  | nil =>
    simp [step,binary,ready,pick,h]
  | cons r rs =>
    constructor
    · intro p
      specialize p false
      simp [step,binary,ready,pick,h] at p
    · simp

end Shield.FiniteBranching
