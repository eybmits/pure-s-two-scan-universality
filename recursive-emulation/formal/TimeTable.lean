import TimeBase
import LiveAlarm

/-! Sweeps to activate the two consecutive table banks and the current alarm.
An unsuccessful row never supplies a value at its common port. Scanning
past it costs one protected projection, independently of its other work. -/

namespace Live.Timing
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS Shield
local infixl:70 " ⋄ " => Term.app

variable {α : Type} {x b : Term} {n : Nat}

private theorem bank_time (leaf : α → Term) (hn : ∀ i, nf (leaf i) = true)
    (hh : ∀ i, Hot (leaf i)) (hx : nf x = true) (key : α) (test : Sel)
    (hit : Bound (leaf key ⋄ x) test b n)
    (miss : ∀ i, i ≠ key → Block (leaf i ⋄ x) test)
    (is : List α) (mem : key ∈ is) :
    Bound (bankAux leaf is ⋄ x) (select is.length test) b (is.length+n) := by
  induction is with
  | nil => contradiction
  | cons i is ih =>
    have tail := bankAux_nf leaf hn is
    simp only [List.length_cons,select,bankAux]
    by_cases same : i = key
    · subst i
      have h := (Timing.lft (hn key) tail hx (hh key)).comp hit
      intro f
      obtain ⟨d,hd,j,ok⟩ := h f
      exact ⟨d,by omega,j,fun k => by simp [ok k]⟩
    · have blocked : Block (pair (leaf i) (bankAux leaf is) ⋄ x) (seqS (step false) test) :=
        (Live.lft (hn i) tail hx (hh i)).block (miss i same)
      have h := (Timing.rgt (hn i) tail hx (hh i)).comp
        (ih (List.mem_of_ne_of_mem (Ne.symm same) mem))
      intro f
      obtain ⟨d,hd,j,ok⟩ := h f
      exact ⟨d,by omega,j,fun k => by simp [blocked (f.later _ _),ok k]⟩

private theorem length_hops (seg : List Bool) (i : Nat) :
    (hops seg i).length = (seg.length+1)*i := by
  induction i with
  | zero => simp [hops]
  | succ i ih => simp only [hops,List.length_append,List.length_cons,ih,Nat.mul_succ]; omega

variable [DecidableEq α]

private def TimedPresent (seg : List Bool) (l : Alphabet α) (key : α) (env : Term) :=
  ∀ {cmd}, nf cmd=true → Bound (cellG cmd ⋄ env) (route (true::seg))
    (strip seg (mask l key) ⋄ pair cmd env) (seg.length+2)

variable {l : Alphabet α} {seg : List Bool} {key : α} {env cmd : Term}

private theorem row_time (h : TimedPresent seg l key env)
    (ne : nf env=true) (nc : nf cmd=true) (hot : Hot cmd) :
    Bound (pad l seg key cmd ⋄ env) (port l.items.length seg) (cmd ⋄ pack cmd env)
      ((seg.length+1)*(l.items.length+1)+6) := by
  have g := Timing.strip_at (mask_at l key key) seg (show nf (pair cmd env)=true by simp [nc,ne])
  rw [decide_eq_true rfl] at g
  have u := Timing.send (offset l seg key) (show nf (cellG cmd)=true by simp [nc]) (hot_cell _) ne
  have a := u.comp ((h nc).comp g)
  have b := Timing.gate_on (show nf (pair cmd env)=true by simp [nc,ne])
  have c := a.comp (b.comp (Timing.lft nc ne (by simp [nc,ne]) hot))
  unfold port tap
  rw [alignment l seg key,route_append,route_append,seq_assoc _ _ jack,seq_assoc _ _ jack]
  apply c.weaken
  rw [offset,length_hops,Nat.mul_succ]
  have sum : (seg.length+1)*(l.items.length-l.items.idxOf key) +
      (seg.length+1)*(l.items.idxOf key) = (seg.length+1)*l.items.length := by
    rw [← Nat.mul_add,Nat.sub_add_cancel List.idxOf_le_length]
  omega

private theorem switch_time (h : Present seg l key env) (ht : TimedPresent seg l key env)
    (ne : nf env=true) (cmd : α → Term)
    (hn : ∀ i, nf (cmd i)=true) (hh : ∀ i, Hot (cmd i)) :
    Bound (switch l seg cmd ⋄ env) (switchOut l.items.length (width l) seg)
      (cmd key ⋄ pack (cmd key) env) (width l + ((seg.length+1)*(l.items.length+1)+6)) :=
  bank_time (fun i => pad l seg i (cmd i)) (fun i => pad_nf l seg i _ (hn i))
    (fun i => pad_hot l seg i _ (hh i)) ne key (port l.items.length seg)
    (row_time ht ne (hn _) (hh _)) (fun i miss => row_block h ne (hn i) miss) _
    (List.mem_dedup.mpr (l.cover key))

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable (e : Store Q Γ)

open DirectMemory.Compiled (marker resultTag)

private theorem toStripV (i : Desc Q Γ) (hx : nf x=true) :
    Bound (e.enc i ⋄ x) (route [false,false]) (strip segV (mask e.tags i.tag) ⋄ x) 2 := by
  obtain ⟨z,t,ht,j⟩ := e.enc_parts i
  rw [j]
  have h := head_nf e.tags i.tag z
  have n : nf (pair (strip segU (mask e.tags i.tag))
      (pair (strip [] (lamps i.tag z)) (s ⋄ marker e.tags i.tag)))=true := by
    simp [Compiled.marker]
  exact (lft h ht hx (head_hot _ _ _)).comp
    ((lft (strip_nf _ _) n hx (strip_hot _ _)).comp (Bound.id _))

private theorem toStripU (i : Desc Q Γ) (hx : nf x=true) :
    Bound (e.enc i ⋄ x) (route [false,true,false]) (strip segU (mask e.tags i.tag) ⋄ x) 3 := by
  obtain ⟨z,t,ht,j⟩ := e.enc_parts i
  rw [j]
  have h := head_nf e.tags i.tag z
  have n : nf (pair (strip [] (lamps i.tag z)) (s ⋄ marker e.tags i.tag))=true := by
    simp [Compiled.marker]
  exact (lft h ht hx (head_hot _ _ _)).comp
    ((rgt (strip_nf _ _) (by simp [n]) hx (strip_hot _ _)).comp
      ((lft (strip_nf _ _) n hx (strip_hot _ _)).comp (Bound.id _)))

private theorem presentV (u v : Desc Q Γ) : TimedPresent segV e.tags v.tag (envG (e.enc u) (e.enc v)) := by
  intro cmd nc
  have ne : nf (envG (e.enc u) (e.enc v))=true := by simp
  have hx : nf (pair cmd (envG (e.enc u) (e.enc v)))=true := by simp [nc]
  exact (cell nc ne).comp ((lft (e.ne v) (by simp) hx (e.he v)).comp (toStripV e v hx))

private theorem presentU (u v : Desc Q Γ) :
    TimedPresent segU e.tags u.tag (pack (e.second v.tag) (envG (e.enc u) (e.enc v))) := by
  intro cmd nc
  let a := envG (e.enc u) (e.enc v)
  let b := pack (e.second v.tag) a
  have na : nf a=true := by simp [a]
  have nb : nf b=true := by simp [b,na]
  have hx : nf (pair cmd b)=true := by simp [nc,nb]
  have f1 := rgt nf_cap (show nf (pair (e.second v.tag) a)=true by simp [na]) hx hot_cap
  have f2 := rgt (e.ns v.tag) na hx (e.hs _)
  have f3 := rgt (e.ne v) (show nf (pair (e.enc v) (pair (e.enc u) (cellG (e.enc v))))=true by simp) hx (e.he _)
  have f4 := rgt (e.ne v) (show nf (pair (e.enc u) (cellG (e.enc v)))=true by simp) hx (e.he _)
  have f5 := lft (e.ne u) (show nf (cellG (e.enc v))=true by simp) hx (e.he _)
  exact (cell nc nb).comp (f1.comp (f2.comp (f3.comp (f4.comp (f5.comp (toStripU e u hx))))))

variable (tags : Tags Q Γ) (δ : Q → Γ → Instruction Q Γ) (blank : Γ)

theorem dispatch (h : Heap Q Γ) :
    let e := store tags δ blank
    let k := resultTag (delta δ) blank (h.focus.tag,h.opposite.tag)
    let d := pair (head tags k h.focus.tailEmpty) (e.box h.focus h.opposite)
    Bound (e.tab ⋄ e.arg h) (drive tags.items.length (width tags)) (d ⋄ cellG d)
      (13*tags.items.length + 2*width tags + 34) := by
  let e := store tags δ blank
  let i := h.focus
  let j := h.opposite
  have v := switch_time (e.presentV i j) (presentV e i j) (e.na h) e.second e.ns e.hs
  have nk : nf (pack (e.second j.tag) (e.arg h))=true := by simp
  have u := switch_time (e.presentU i j) (presentU e i j) nk (fun a => e.leaf a j.tag)
    (fun a => e.nl a j.tag) (fun a => e.hl a j.tag)
  have last := install (head_nf tags (resultTag (delta δ) blank (i.tag,j.tag)) i.tailEmpty)
    (head_hot _ _ _) (e.nb i j)
  apply (v.comp (u.comp last)).weaken
  simp only [e,store,segU,segV,List.length_cons,List.length_nil]
  omega

private theorem alarm_strip (e : Store Q Γ) (h : Heap Q Γ) :
    Bound (e.call h) (route [true,true,true,true,false,false,false])
      (strip segV (mask e.tags h.opposite.tag) ⋄ e.arg h) 10 := by
  let m := cellG (e.enc h.opposite)
  let j := pair (e.enc h.opposite) (e.ctx h)
  have hm : nf m = true := by simp [m]
  have hj : nf j = true := by simp [j]
  have start : Bound (e.call h) R (e.next h) 2 :=
    Timing.cell (e.ne h.focus) (by simp)
  have r1 := cell (e.ne h.opposite) (e.nc h)
  have r2 := rgt (e.ne h.focus) hm hj (e.he _)
  have r3 := cell (e.ne h.opposite) hj
  have r4 := lft (e.ne h.opposite) (e.nc h) (e.na h) (e.he _)
  exact start.comp (r1.comp (r2.comp (r3.comp (r4.comp (toStripV e h.opposite (e.na h))))))

private theorem alarm_route (j : Nat) :
    route (alarmPath j) =
      route [true,true,true,true,false,false,false] ⊙ₗ
        (route (hops segV j) ⊙ₗ jack) ⊙ₗ (R ⊙ₗ some) := by
  rw [alarmPath,List.append_assoc,route_append,route_append,seq_assoc _ jack,jack,seq_assoc L R]
  rfl

theorem alarm_on (e : Store Q Γ) (h : Heap Q Γ) :
    Bound (e.call h) (route (alarmPath (e.tags.items.idxOf h.opposite.tag)))
      (e.arg h ⋄ pair cap (e.arg h)) (4*e.tags.items.length+10) := by
  rw [alarm_route]
  have k := strip_at (mask_at e.tags h.opposite.tag h.opposite.tag) segV (e.na h)
  rw [decide_eq_true rfl] at k
  apply ((alarm_strip e h).comp (k.comp ((gate_on (e.na h)).comp (Bound.id _)))).weaken
  have lt := List.idxOf_lt_length_of_mem (e.tags.cover h.opposite.tag)
  simp only [segV,List.length_cons,List.length_nil]
  omega

end Live.Timing
