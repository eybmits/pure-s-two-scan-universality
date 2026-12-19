import LiveNext

/-! An information bound on the successor locator. Every tree without
a protected fork at its root collapses to a single leaf. Equality of these
pruned trees forces the same successful path or the same failure, even
on malformed inputs. Returned subtrees are physically present. -/
namespace Live
open TwoScans TwoScans.Term Shield

def prune : Term → Term
  | s => s
  | app a b => if Dark a then app (prune a) (prune b) else s

namespace Flow

/-- The selected address, including failure, factors through prune.
A successful address follows protected forks in both input trees. -/
def Tracks (p : Sel) : Prop := ∀ {t u}, prune t = prune u →
  (p t = none ∧ p u = none) ∨
  ∃ (path : List Bool) (x y : Term), p t = some x ∧ p u = some y ∧
    route path t = some x ∧ route path u = some y ∧ prune x = prune y

variable {p q : Sel} {t u : Term}

theorem Tracks.id : Tracks some :=
  fun {t u} eq => .inr ⟨[],t,u,rfl,rfl,rfl,rfl,eq⟩

theorem Tracks.fail : Tracks (fun _ => none) := fun _ => .inl ⟨rfl,rfl⟩

theorem Tracks.next (side : Bool) : Tracks (step side) := by
  intro t u eq
  cases t with
  | s =>
    cases u with
    | s => exact .inl ⟨rfl,rfl⟩
    | app a b =>
      by_cases h : Dark a
      · simp [prune,h] at eq
      · exact .inl ⟨rfl,by simp [step,h]⟩
  | app a b =>
    cases u with
    | s =>
      by_cases h : Dark a
      · simp [prune,h] at eq
      · exact .inl ⟨by simp [step,h],rfl⟩
    | app c d =>
      by_cases h : Dark a <;> by_cases k : Dark c <;> simp [prune,h,k] at eq
      · refine .inr ⟨[side],Shield.pick side a b,Shield.pick side c d,
          by simp [step,h],by simp [step,k],by simp [route,seqS,step,h],
          by simp [route,seqS,step,k],?_⟩
        cases side
        · exact eq.1
        · exact eq.2
      · exact .inl ⟨by simp [step,h],by simp [step,k]⟩

theorem Tracks.seq (h : Tracks p) (g : Tracks q) : Tracks (p ⊙ₗ q) := by
  intro t u eq
  rcases h eq with ⟨x,y⟩|⟨w,a,b,x,y,rx,ry,ab⟩
  · exact .inl ⟨by simp [seqS,x],by simp [seqS,y]⟩
  rcases g ab with ⟨i,j⟩|⟨v,c,d,i,j,ri,rj,cd⟩
  · exact .inl ⟨by simp [seqS,x,i],by simp [seqS,y,j]⟩
  exact .inr ⟨w++v,c,d,by simp [seqS,x,i],by simp [seqS,y,j],
    by simp [route_append,seqS,rx,ri],by simp [route_append,seqS,ry,rj],cd⟩

theorem Tracks.path (w : List Bool) : Tracks (route w) := by
  induction w with
  | nil => exact Tracks.id
  | cons i _ ih => exact Tracks.seq (Tracks.next i) ih

theorem Tracks.or (h : Tracks p) (g : Tracks q) : Tracks (alt p q) := by
  intro t u eq
  rcases h eq with ⟨x,y⟩|⟨w,a,b,x,y,rx,ry,ab⟩
  · simpa [alt,x,y] using g eq
  exact .inr ⟨w,a,b,by simp [alt,x],by simp [alt,y],rx,ry,ab⟩

theorem Tracks.repeat (h : Tracks p) (g : Tracks q) (shr : Shrink q) : Tracks (loop p q) := by
  intro t
  induction t using WellFounded.induction (measure size).wf with
  | h t ih =>
    intro u eq
    rcases h eq with ⟨x,y⟩|⟨w,a,b,x,y,rx,ry,ab⟩
    · rcases g eq with ⟨i,j⟩|⟨v,c,d,i,j,ri,rj,cd⟩
      · exact .inl ⟨(loop_stop i).trans x,(loop_stop j).trans y⟩
      have l := loop_go x i shr
      have r := loop_go y j shr
      rcases ih c (shr i) cd with ⟨a,b⟩|⟨w,a,b,fa,fb,wa,wb,e⟩
      · exact .inl ⟨l.trans a,r.trans b⟩
      exact .inr ⟨v++w,a,b,l.trans fa,r.trans fb,
        by simp [route_append,seqS,ri,wa],by simp [route_append,seqS,rj,wb],e⟩
    · exact .inr ⟨w,a,b,by rw [loop,x],by rw [loop,y],rx,ry,ab⟩

theorem Tracks.gate (i : Nat) : Tracks (take i) := by
  have p : Tracks (probe i) :=
    Tracks.seq (Tracks.seq (Tracks.next _) (Tracks.seq (Tracks.next _)
      (Tracks.seq (Tracks.next _) (Tracks.next _))))
      (Tracks.seq (Tracks.seq (Tracks.path _) (Tracks.seq (Tracks.next _) (Tracks.next _)))
        (Tracks.next _))
  intro t u eq
  rcases p eq with ⟨x,y⟩|⟨w,a,b,x,y,_⟩
  · exact .inl ⟨by simp [take,x],by simp [take,y]⟩
  simpa only [take,x,y,Option.isSome_some,↓reduceIte] using Tracks.next true eq

theorem Tracks.iterate (h : Tracks p) (n : Nat) : Tracks (iter p n) := by
  induction n with
  | zero => exact Tracks.id
  | succ _ ih => exact Tracks.seq ih h

theorem Tracks.bank (n : Nat) (h : Tracks p) : Tracks (select n p) := by
  induction n with
  | zero => exact Tracks.fail
  | succ _ ih => exact Tracks.or (Tracks.seq (Tracks.next _) h) (Tracks.seq (Tracks.next _) ih)

theorem Tracks.router (n m : Nat) (seg : List Bool) : Tracks (switchOut n m seg) :=
  Tracks.bank m (Tracks.seq
    (Tracks.seq (Tracks.path _) (Tracks.seq (Tracks.next _) (Tracks.next _)))
    (Tracks.seq (Tracks.next _) (Tracks.next _)))

theorem tracks_drive (n m : Nat) : Tracks (drive n m) :=
  Tracks.seq (Tracks.router _ _ _) (Tracks.seq (Tracks.router _ _ _)
    (Tracks.seq (Tracks.next _) (Tracks.seq (Tracks.next _)
      (Tracks.seq (Tracks.next _) (Tracks.next _)))))

theorem tracks_unpack : Tracks unpack :=
  Tracks.seq (Tracks.seq (Tracks.next _) (Tracks.next _))
    (Tracks.seq (Tracks.next _) (Tracks.next _))
theorem tracks_v : Tracks toV := Tracks.seq tracks_unpack (Tracks.next _)
theorem tracks_u : Tracks toU :=
  Tracks.seq tracks_unpack (Tracks.seq (Tracks.next _) (Tracks.seq (Tracks.next _) (Tracks.next _)))
theorem tracks_cell : Tracks toCell :=
  Tracks.seq tracks_unpack (Tracks.seq (Tracks.next _) (Tracks.seq (Tracks.next _) (Tracks.next _)))

theorem tracks_library : Tracks library :=
  Tracks.repeat (Tracks.seq (Tracks.gate _) (Tracks.next _))
    (Tracks.seq (Tracks.gate _) tracks_v) (Shrink.thenS (small _) shrink_v)

theorem tracks_pop : Tracks popS :=
  Tracks.repeat (Tracks.or (Tracks.seq (Tracks.gate _) (Tracks.next _))
    (Tracks.seq (Tracks.gate _) tracks_cell)) (Tracks.seq (Tracks.gate _) tracks_u)
      (Shrink.thenS (small _) shrink_u)

theorem tracks_continue : Tracks continueS :=
  Tracks.or (Tracks.seq (Tracks.gate _) tracks_cell)
    (Tracks.or (Tracks.seq (Tracks.gate _) (Tracks.seq tracks_v
      (Tracks.seq tracks_library (Tracks.next _))))
      (Tracks.seq (Tracks.gate _) (Tracks.seq tracks_u tracks_pop)))

theorem tracks_seek : Tracks seek :=
  Tracks.seq (Tracks.next _) (Tracks.seq (Tracks.next _) (Tracks.seq (Tracks.next _)
    (Tracks.seq (Tracks.next _) (Tracks.seq tracks_library (Tracks.next _)))))

theorem tracks_successor (n m : Nat) : Tracks (successor n m) :=
  Tracks.seq (Tracks.next _) (Tracks.seq tracks_seek (Tracks.seq (tracks_drive n m) tracks_continue))

theorem route_at {w : List Bool} (ok : route w t = some u) :
    DirectS.atPath t w = some u ∧ Occ u t := by
  induction w generalizing t with
  | nil => cases ok; exact ⟨DirectMemory.Decode.at_nil _,.here⟩
  | cons i w ih =>
    obtain ⟨v,hv,vu⟩ := Option.bind_eq_some_iff.mp ok
    cases t with
    | s => contradiction
    | app a b =>
      simp only [step] at hv
      split at hv
      · cases hv
        cases i
        · exact ⟨(ih vu).1,.left (ih vu).2⟩
        · exact ⟨(ih vu).1,.right (ih vu).2⟩
      · contradiction

theorem Tracks.occ (h : Tracks p) (ok : p t = some u) : Occ u t := by
  rcases h (t:=t) rfl with ⟨e,_⟩|⟨_,_,_,x,_,e,_⟩
  · rw [e] at ok; contradiction
  · exact (route_at (e.trans (x.symm.trans ok))).2

theorem Tracks.respects (h : Tracks p) (e : prune t = prune u) :
    (p t).map prune = (p u).map prune := by
  rcases h e with ⟨x,y⟩|⟨_,_,_,x,y,_,_,eq⟩
  · simp [x,y]
  · simp [x,y,eq]

end Flow

variable {t u : Term}

theorem successor_prune (n m : Nat) (e : prune t = prune u) :
    (successor n m t).map prune = (successor n m u).map prune :=
  Flow.Tracks.respects (Flow.tracks_successor n m) e

theorem iter_prune (n m i : Nat) (e : prune t = prune u) :
    (iter (successor n m) i t).map prune = (iter (successor n m) i u).map prune :=
  Flow.Tracks.respects (Flow.Tracks.iterate (Flow.tracks_successor n m) i) e

theorem iter_occ (n m i : Nat) (ok : iter (successor n m) i t = some u) : Occ u t :=
  Flow.Tracks.occ (Flow.Tracks.iterate (Flow.tracks_successor n m) i) ok

theorem same_address (n m i : Nat) (e : prune t = prune u) {x : Term}
    (ok : iter (successor n m) i t = some x) :
    ∃ path y, DirectS.atPath t path = some x ∧ DirectS.atPath u path = some y ∧
      iter (successor n m) i u = some y ∧ prune x = prune y := by
  rcases Flow.Tracks.iterate (Flow.tracks_successor n m) i e with
    ⟨h,_⟩|⟨path,v,y,h,k,r,q,eq⟩
  · rw [h] at ok; contradiction
  · cases h.symm.trans ok
    exact ⟨path,y,(Flow.route_at r).1,(Flow.route_at q).1,k,eq⟩

theorem prune_normal (h : TwoScans.Frames.nf t = true) : prune t = s := by
  cases t with
  | s => rfl
  | app a b =>
    simp only [TwoScans.Frames.nf,Bool.and_eq_true] at h
    exact ite_eq_right (cool h.1.2)

namespace Flow
open TwoScans.Frames DirectS
open Shield.Blind (At Trace)

/-- Markers under a normal hot strip can be replaced independently.
The last case records what remains after the strip is applied. -/
inductive Twin : Term → Term → Prop
  | atom : Twin s s
  | join {l r u v} : Twin l u → Twin r v → Twin (app l r) (app u v)
  | tag {p x y} : nf p = true → color p = 23 → nf x = true → nf y = true →
      Twin (pair p (app s x)) (pair p (app s y))
  | guard {a b l r x y} : nf a = true → nf b = true → Dark l → Dark r →
      Twin l r → Twin x y → Twin (app l (pair a x)) (app r (pair b y))

variable {a b c d l r x y : Term}

theorem Twin.same (t : Term) : Twin t t := by
  induction t with
  | s => exact .atom
  | app _ _ ih jh => exact .join ih jh

theorem Twin.symm (h : Twin t u) : Twin u t := by
  induction h with
  | atom => exact .atom
  | join _ _ i j => exact .join i j
  | tag n c x y => exact .tag n c y x
  | guard a b l r _ _ i j => exact .guard b a r l i j

theorem Twin.color_eq (h : Twin t u) : color t = color u := by
  induction h with
  | atom => rfl
  | join _ _ ih jh => simp only [color,ih,jh]
  | tag _ eq =>
    simp only [pair,color,eq,StarlingAlgebra.code_state]
  | guard _ _ dl dr => exact (dl.push _).trans (dr.push _).symm

theorem pair_hidden (x y : Term) : prune (pair x y) = s := by
  rw [pair,prune]
  exact ite_eq_right (StarlingAlgebra.one_short (color x))

theorem Twin.pruned (h : Twin t u) : prune t = prune u := by
  induction h with
  | atom => rfl
  | join l _ ih jh =>
    simp only [prune,Dark,l.color_eq,ih,jh]
    split <;> simp_all
  | tag => rw [pair_hidden,pair_hidden]
  | guard _ _ dl dr _ _ ih _ =>
    rw [prune,ite_eq_left dl,prune,ite_eq_left dr,ih,pair_hidden,pair_hidden]

theorem Twin.fire (h : Twin (pair x y) l) (q : Twin t u) :
    ∃ z, At [] (app l u) z ∧ Twin (app (app x t) (app y t)) z := by
  cases h with
  | tag hp cp nx ny =>
    have hot : Hot x := by
      intro v
      rw [Dark,color,cp,StarlingAlgebra.blocks]
    exact ⟨_,.root ..,.guard nx ny (hot _) (hot _) (.join (.same _) q) q⟩
  | guard _ _ dl => exact (StarlingAlgebra.one_short _ dl).elim
  | join lf ry =>
    cases lf with
    | join k lx =>
      cases k
      exact ⟨_,.root ..,.join (.join lx q) (.join ry q)⟩
    | guard _ _ dl =>
      have bad : (0 : StarlingAlgebra.State) ≠ 34 := by decide
      exact (bad dl).elim

theorem Twin.mimic {path} (h : Twin t u) (e : At path t a) :
    ∃ z, At path u z ∧ Twin a z := by
  induction h generalizing path a with
  | atom => cases e
  | tag hp _ nx => exact (fixed_step (by simp [hp,nx]) e.step).elim
  | join i j ih jh =>
    cases e with
    | root => exact i.fire j
    | left _ el =>
      obtain ⟨_,k,p⟩ := ih el
      exact ⟨_,.left _ k,.join p j⟩
    | right _ er =>
      obtain ⟨_,k,p⟩ := jh er
      exact ⟨_,.right _ k,.join i p⟩
  | guard na nb dl dr i j ih jh =>
    cases e with
    | root => exact (pair_cold _ _ dl).elim
    | left _ f =>
      obtain ⟨_,k,p⟩ := ih f
      exact ⟨_,.left _ k,.guard na nb (dl.after f.step) (dr.after k.step) p j⟩
    | right _ f =>
      cases f with
      | left _ h => exact (fixed_step (by simp [na]) h.step).elim
      | right _ h =>
        obtain ⟨_,k,p⟩ := jh h
        exact ⟨_,.right _ (.right _ k),.guard na nb dl dr i p⟩

theorem Twin.replay {ps} (h : Twin t u) (e : Trace t ps a) :
    ∃ b, Trace u ps b ∧ Twin a b := by
  induction e generalizing u with
  | start => exact ⟨_,.start _,h⟩
  | more f _ i =>
    obtain ⟨_,k,r⟩ := h.mimic f
    obtain ⟨_,s,m⟩ := i r
    exact ⟨_,.more k s,m⟩

theorem strip_color (seg bs : List Bool) : color (strip seg bs) = 23 := by
  have capColor : color cap = 23 := by rfl
  cases bs with
  | nil => exact capColor
  | cons b bs =>
    have socketColor : color (socket b) = 23 := by
      rw [socket,pair,color,color,color,capColor,StarlingAlgebra.code_state]
    rw [strip,pair,color,color,color,socketColor,StarlingAlgebra.code_state]

theorem replace_marker (seg bs : List Bool) (ha : nf a = true) (hb : nf b = true) :
    Twin (pair (strip seg bs) (app s a)) (pair (strip seg bs) (app s b)) :=
  .tag (strip_nf _ _) (strip_color _ _) ha hb

open DirectMemory MultiwayFork

/-- In a compiled head the stored decoder marker can be replaced by any
normal term. The control strips themselves are unchanged. -/
theorem replace_head_marker {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (tags : Tags Q Γ) (k : Desc.Tag Q Γ) (z : Bool) (ha : nf a = true) :
    Twin (Live.head tags k z)
      (pair (strip segV (mask tags k)) (pair (strip segU (mask tags k))
        (pair (strip [] (lamps k z)) (app s a)))) :=
  .join (.same _) (.join (.same _) (replace_marker _ _ (by simp [Compiled.marker]) ha))

/-- A trace can be repeated after replacing any number of guarded
markers. Even after arbitrary contractions all successor read depths
give identical pruned answers. -/
theorem marker_independence {ps} (h : Twin t u) (e : Trace t ps a) :
    ∃ b, Trace u ps b ∧ ∀ n m i,
      (iter (successor n m) i a).map prune = (iter (successor n m) i b).map prune := by
  obtain ⟨b,r,k⟩ := h.replay e
  exact ⟨b,r,fun n m i => iter_prune n m i k.pruned⟩

end Flow
end Live
