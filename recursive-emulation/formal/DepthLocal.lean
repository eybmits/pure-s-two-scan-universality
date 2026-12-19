import DepthOneWay

/-! Read the first twenty-three bits of the redex selected for contraction.
No access to the surrounding context, the next tree or a machine is needed. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
open TwoScans.Automata
open Live.Stream (Token)
open Shield.Universal (code)
namespace Local
open SerialIO
variable {N d : Nat} {t u z : Term}

/-- The subtree already chosen by the reduction order. The value on normal
terms will never be used in a running computation. -/
def selected (N d : Nat) : Term → Term
  | s => s
  | app l r =>
    if nf l && nf r then l ⋄ r
    else if nf l || (!nf r && priority N d) then selected N (d+1) r
    else selected N (d+1) l

theorem selects (h : Strikes N d z t u) : selected N d t=z := by
  induction h with
  | root a b => rw [selected,a,b]; rfl
  | @left d x l l' r a h ih =>
    rw [selected,active h.sound.2]
    rcases a with a|a <;> simp [a,ih]
  | @right d x l r r' a h ih =>
    rw [selected,active h.sound.2]
    rcases a with a|a <;> simp [a,ih]

theorem strikes (h : contract N d t=some u) :
    Strikes N d (selected N d t) t u := by
  induction t generalizing d u with
  | s => contradiction
  | app l r ih jh =>
    rw [contract] at h
    rw [selected]
    split at h
    · rename_i nn
      rw [ite_eq_left nn]
      unfold root at h
      split at h
      · cases h
        exact .root (Bool.and_eq_true_iff.mp nn).1 (Bool.and_eq_true_iff.mp nn).2
      · contradiction
    · rename_i nn
      rw [ite_eq_right nn]
      split at h
      · rename_i where_
        rw [ite_eq_left where_]
        obtain ⟨_,e,rfl⟩ := Option.map_eq_some_iff.mp h
        refine .right ?_ (jh e)
        simp only [Bool.or_eq_true,Bool.and_eq_true] at where_
        exact where_.elim Or.inr (fun q => .inl q.2)
      · rename_i where_
        rw [ite_eq_right where_]
        obtain ⟨_,e,rfl⟩ := Option.map_eq_some_iff.mp h
        refine .left ?_ (ih e)
        cases np : priority N d <;> cases nr : nf r <;> simp_all only [Bool.and_true,
          Bool.false_and,Bool.not_false,Bool.not_true,Bool.or_true,Bool.true_eq_false,
          true_or,or_true,not_true_eq_false]

def sample (z : Term) := (code z).take 23
def token (v : Word) := window (true :: v.drop 4)

theorem cropped (w : Word) : window (w.take 20) = window w := by
  by_cases h : w.length ≤ 20
  · rw [List.take_of_length_le h]
  · have a := sufficient (w.take 20) (w.drop 20) (by simp; omega)
    rw [List.take_append_drop] at a
    exact a.symm

theorem inspect (a b x : Term) : token (sample (pair a b ⋄ x))=pick a := by
  unfold sample token
  change window ((true :: ((code a ++ code b) ++ code x)).take 20)=_
  rw [cropped,List.append_assoc,read_left]

theorem redex (h : Strikes N d z t u) :
    ∃ a b x, z=pair a b ⋄ x ∧ nf (pair a b)=true := by
  induction h with
  | root g _ => exact ⟨_,_,_,rfl,g⟩
  | left _ _ ih | right _ _ ih => exact ih

theorem silent (h : contract N d t=some u) (p : pending t=[]) :
    token (sample (selected N d t))=none := by
  have g := strikes h
  obtain ⟨a,b,x,r,n⟩ := redex g
  rw [r,inspect]
  cases k : pick a with
  | none => rfl
  | some v =>
    have e := pick_iff.mp k
    subst a
    have occ := g.sound.1
    rw [r] at occ
    have mem := pending_member (normal_glyph v) (Bool.and_eq_true_iff.mp ((nf_pair ..).symm ▸ n)).2 occ
    rw [p] at mem
    contradiction

theorem report (h : contract N d t=some u) (a : Honest N d t u) :
    text u=text t ++ (token (sample (selected N d t))).toList := by
  rw [text_eq,text_eq,a.1]
  rcases a.2.2 with ⟨off,eq⟩|⟨z,k,x,_,r,e⟩
  · rw [silent h off,eq]
    simp
  · rw [selects r,e,List.filterMap_append]
    change _ = _ ++ (token (sample (pair (badge z) k ⋄ x))).toList
    rw [inspect]
    cases m : symbol z <;> simp [pick,show badgeOf (badge z)=some z from rfl,m]

/-- The redex starts with three applications and the leaf S. -/
def flag : Word := [true,true,true,false,true,true,false,true,false,true,false,false,false]

theorem stop_iff (h : Strikes N d z t u) :
    token (sample z)=some .stop ↔ flag <+: code z := by
  obtain ⟨a,b,x,rfl,_⟩ := redex h
  have g : code (pair a b ⋄ x) = [true,true,true,false] ++ (code a ++ (code b ++ code x)) := by
    simp [pair,code]
  rw [inspect,g]
  change pick a=some .stop ↔
    ([true,true,true,false] ++ code (badge (glyph .stop))) <+: _
  rw [List.prefix_append_right_inj]
  rw [← read_left a (code b ++ code x),window_iff]
  simp [mark]

/-- The chronological list of short samples, one per individual contraction. -/
def log (N : Nat) (t : Term) (j : Nat) : List Word :=
  (List.range j).map (fun i => sample (selected N 0 (run N 0 i t)))

theorem short_log (N : Nat) (t : Term) (j : Nat) :
    (log N t j).length=j ∧ ∀ w ∈ log N t j, w.length ≤ 23 := by
  constructor
  · simp [log]
  · intro w hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    simp [sample]

def monitor : Transducer Word Mode where
  start := []
  init := .wait
  step m w := issue m (token w)
  finish m := suffix m []

theorem listen (m : Mode) (vs : List Word) :
    monitor.fromState m vs = suffix m (vs.filterMap token) := by
  induction vs generalizing m with
  | nil => rfl
  | cons v vs ih =>
    have e : (v::vs).filterMap token=(token v).toList ++ vs.filterMap token := by
      cases h : token v <;> simp [h]
    rw [e,suffix_cons,Transducer.fromState,ih]
    rfl

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable (e : Codebook Q Γ) (v : Tape Q Γ)

theorem transcript (j : Nat) :
    (log e.slots (e.seed v) j).filterMap token = slide (bits e.slots (e.seed v) j) := by
  unfold bits
  rw [slide_code]
  induction j with
  | zero =>
    have h := (e.start v).emptyReceipts (clean (e.noEvents _)).1 (e.advancing _)
    change [] = text (e.seed v)
    rw [text_eq,h.2]; rfl
  | succ j ih =>
    have h := report (e.all_steps v j).1 (e.all_steps v j).2
    unfold Codebook.snapshot at h
    rw [h,← ih]
    simp only [log,List.range_succ,List.map_append,List.map_singleton,List.filterMap_append]
    cases a : token (sample (selected e.slots 0 (run e.slots 0 j (e.seed v)))) <;> simp [a]

theorem agreement (j : Nat) :
    monitor.run (log e.slots (e.seed v) j) = output e.slots (e.seed v) j := by
  unfold Transducer.run
  rw [listen,transcript,output,SerialIO.read_all]
  simp [monitor,suffix,decode,Function.comp_def]

theorem literal_log (j : Nat) :
    beacon <:+: bits e.slots (e.seed v) j ↔
      ∃ i < j, flag <+: code (selected e.slots 0 (e.snapshot v i)) := by
  have k := slide_iff .stop (bits e.slots (e.seed v) j)
  change _ ↔ beacon <:+: _ at k
  rw [← k,← transcript,List.mem_filterMap]
  constructor
  · rintro ⟨w,hw,g⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    exact ⟨i,List.mem_range.mp hi,(stop_iff (strikes (e.all_steps v i).1)).mp g⟩
  · rintro ⟨i,hi,g⟩
    exact ⟨_,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,
      (stop_iff (strikes (e.all_steps v i).1)).mpr g⟩

end Local
end DepthS
