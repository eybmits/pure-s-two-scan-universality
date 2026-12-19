import GraphReader

/-! Every decoded history ending at a node can enable every legal outgoing
edge of that node by pure S reachability from the term now in hand. -/

namespace Shield.FiniteBranching
open DirectMemory MultiwayFork
open MultiwayProduct (History)
open TwoScans
open MultiwayObstruction (Reach)

variable {Q Γ : Type} [Inhabited Γ] {N : Nat}

variable [DecidableEq Q] [DecidableEq Γ] {tags : Interface Q Γ N}
variable {M : Table Q Γ N} {x : Tape Q Γ} {t : Term} {abs : Bool} {k : Nat}
variable {y z : Site Q Γ} {a : Act} {w : List Act}

omit [DecidableEq Q] [DecidableEq Γ] in
private theorem append_good {J : Words} {c : Config Q Γ} (ok : Good M x J) (m : w ∈ J)
    (s : path M (lift x) (w ++ [a]) = some c) :
    Good M x (insert (w ++ [a]) J) := by
  constructor
  · intro l v pre mem
    rcases Finset.mem_insert.mp mem with rfl | old
    · by_cases eq : l = w ++ [a]
      · exact Finset.mem_insert.mpr (.inl eq)
      · have le : l.length ≤ w.length := by
          have lt := lt_of_le_of_ne pre.length_le (fun e => eq (pre.eq_of_length e))
          simp at lt; omega
        have shorter := List.prefix_iff_eq_take.mp pre
        rw [List.take_append_of_le_length le] at shorter
        exact Finset.mem_insert.mpr (.inr (ok.1 l w (List.prefix_iff_eq_take.mpr shorter) m))
    · exact Finset.mem_insert.mpr (.inr (ok.1 _ _ pre old))
  · intro v mem
    rcases Finset.mem_insert.mp mem with rfl | old
    · exact ⟨_,s⟩
    · exact ok.2 _ old

/-- This holds even after arbitrary earlier reductions, including reductions
inside partially observed instructions. It is reachability with stuttering.
The visible history may already have the requested successor. -/
theorem local_step (rt : Reach (origin tags M x) t) (v : visible tags abs t w y) :
    stepAt M abs y a = some z ↔
      ∃ u, Reach t u ∧ visible tags abs u (w ++ [a]) z ∧
        actions tags u = insert (w ++ [a]) (actions tags t) ∧
        ∀ r, Reach t r → Reach r u →
          actions tags r = actions tags t ∨ actions tags r = actions tags u := by
  obtain ⟨m,p⟩ := (action_exact rt _ _ _).mp v
  rw [←arrives_snoc p]
  constructor
  · intro s
    obtain ⟨u,tu,e,b⟩ := one_action rt (w ++ [a]) (append_good (good_actions rt) m s.1)
    exact ⟨u,tu,(action_exact (rt.trans tu) _ _ _).mpr ⟨by rw [e]; simp,s⟩,e,b⟩
  · rintro ⟨u,tu,q,_⟩
    exact ((action_exact (rt.trans tu) _ _ _).mp q).2

/-- No spurious continuation on identifying equal configurations. Each node
already observed through depth k can reveal exactly its legal successors
through k+1, in further reductions of this very term. -/
theorem continuation (rt : Reach (origin tags M x) t) (v : y ∈ nodes tags abs t k) :
    stepAt M abs y a = some z ↔
      ∃ u, Reach t u ∧ (y,a,z) ∈ links tags abs u (k+1) := by
  constructor
  · intro s
    obtain ⟨w,_,l,h⟩ := mem_nodes.mp v
    obtain ⟨u,tu,q,_,_⟩ := (local_step rt h).mp s
    obtain ⟨m,p⟩ := (action_exact rt _ _ _).mp h
    have old := (action_exact (rt.trans tu) _ _ _).mpr ⟨actions_persist rt tu m,p⟩
    exact ⟨u,tu,(mem_links (rt.trans tu)).mpr
      ⟨w,candidate ((visible_exact (rt.trans tu)).mp old).1,Nat.lt_succ_of_le l,old,q⟩⟩
  · rintro ⟨u,tu,h⟩
    exact (edge_sound (rt.trans tu) (k+1) ((mem_links (rt.trans tu)).mp h)).2

end Shield.FiniteBranching
