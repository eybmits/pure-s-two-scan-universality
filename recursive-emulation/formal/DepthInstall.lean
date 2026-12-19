import DepthBank

/-! Construction of a new descriptor inside the selected command. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app

def stored (N n : Nat) (x : Term) :=
  pad 2 (fan 4 (pad 20 (fan n (pad (N+94) x))))

def record (N n : Nat) (hdr x : Term) := pair hdr (stored N n x)

def finish (n m : Nat) (hdr : Term) :=
  feed (pad n A) (loads 20 (feed (pad 4 A) (loads 2
    (feed (s ⋄ hdr) (feed s (pad (8+m) builder))))))

def assemble (N n m : Nat) (hdr : Term) :=
  pad 61 (loads 64 (pad (N+64) (loads (N+30) (finish n m hdr))))

variable {a b k l r t u x y z g f : Term} {d N n m : Nat}

theorem Plain.stored (h : Plain x) (N n) : Plain (DepthS.stored N n x) :=
  (((h.padAll (N+94)).fanAll n).padAll 20 |>.fanAll 4).padAll 2

theorem plainRecord (ph : Plain t) (px : Plain x) (N n) : Plain (record N n t x) :=
  ph.pairing (px.stored N n).normal

theorem plainFinish (ht : nf t=true) (n m : Nat) : Plain (finish n m t) := by
  have k := plainFeed (by simp [ht] : nf (s ⋄ t)=true) (plainFeed nf_s (plainBuilder.padAll (8+m)))
  have j := plainFeed (by simp : nf (pad 4 A)=true) (k.loadsAll 2)
  exact plainFeed (by simp) (j.loadsAll 20)

theorem plainAssemble (ht : nf t=true) (N n m : Nat) : Plain (assemble N n m t) :=
  ((((plainFinish ht n m).loadsAll (N+30)).padAll (N+64)).loadsAll 64).padAll 61

theorem loadFirst (N : Nat) (pk : Plain k) (px : Plain x) :
    Via N 3 (pad 61 (loads 64 (pad (N+64) (loads (N+30) k))) ⋄ x)
      (N+94) (k ⋄ pad (N+94) x) (3*N+313) := by
  have a := pk.loadsAll (N+30)
  have b := a.padAll (N+64)
  have h₀ := delay N 3 61 (b.loadsAll 64).normal px.normal
  have h₁ := loadRun (N:=N) (d:=64) 64 (by decide) (by unfold period; omega) b px
  have h₂ := delay N 128 (N+64) a.normal (px.padAll 64).normal
  have h₃ := h₂.rebase (b:=64) (by unfold period; omega)
  have h₄ := loadRun (N:=N) (d:=64) (N+30) (by decide) (by unfold period; omega) pk (px.padAll 64)
  have e (i j : Nat) : pad i (pad j x) = pad (i+j) x := by
    induction i with
    | zero => simp [pad]
    | succ i ih => rw [Nat.succ_add,pad,pad,ih]
  rw [e,show 64+(N+30)=N+94 by omega,show N+30+64=N+94 by omega] at h₄
  exact (h₀.comp (h₁.comp (h₃.comp h₄))).cost (by omega)

theorem install (ph : Plain t) (px : Plain x) (n : Nat)
    (pm : priority N m=true) (pl : strictL N (m+1)) :
    let a := record N n t x
    Via N 3 (assemble N n m t ⋄ x) (m+2) (a ⋄ cell a) (3*N+382+n+m) := by
  have a := plainBuilder.padAll (8+m)
  have b := plainFeed nf_s a
  have c := plainFeed (by simp [ph.normal] : nf (s ⋄ t)=true) b
  have d0 := plainFeed (by simp : nf (pad 4 A)=true) (c.loadsAll 2)
  have last : ∀ i, 94 ≤ i → i ≤ 119 → strictL N (N+i) := by
    intro i le hi
    exact sl_big (by omega) (by unfold period; omega)
  have s0 := loadFirst N (plainFinish ph.normal n m) px
  have p := px.padAll (N+94)
  have s1 := addFan (last 94 (by decide) (by decide)) n (d0.loadsAll 20) p
  have s2 := loadRun (N:=N) (d:=N+95) 20 (by omega) (by unfold period; omega) d0 (p.fanAll n)
  have q := (p.fanAll n).padAll 20
  have s3 := addFan (last 115 (by decide) (by decide)) 4 (c.loadsAll 2) q
  have s4 := loadRun (N:=N) (d:=N+116) 2 (by omega) (by unfold period; omega) c (q.fanAll 4)
  have s5 := prepend (last 118 (by decide) (by decide)) ph.normal b (px.stored N n)
  have r := plainRecord ph px N n
  have s6 := unary (last 119 (by decide) (by decide)) a r
  have s7 := delay N (N+120) (8+m) nf_builder (nf_s1 _ |>.trans r.normal)
  have s8 := s7.rebase (b:=m) (by unfold period; omega)
  have s9 := makeCell pm pl r
  exact (s0.comp (s1.comp (s2.comp (s3.comp (s4.comp (s5.comp
    (s6.comp (s8.comp s9)))))))).cost (by omega)

end DepthS
