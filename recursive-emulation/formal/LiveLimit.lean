import LiveDomain

/-! A diagnostic for interpreting the interface. Outside its fixed ports,
every table entry can reach installation. This does not assert that every
installation goes on to give a well-formed successor. -/
namespace Live
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
local infixl:70 " ⋄ " => Term.app
variable {a b c d t u v w l r x y : Term}
open DirectMemory.Compiled (marker)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

namespace Store
variable (e : Store Q Γ)
theorem presentUAny (j : Desc.Tag Q Γ) (u v : Desc Q Γ) :
    Present segU e.tags u.tag (pack (e.second j) (envG (e.enc u) (e.enc v))) := by
  intro cmd nc
  let a := envG (e.enc u) (e.enc v)
  let b := pack (e.second j) a
  have na : nf a=true := by simp [a]
  have nb : nf b=true := by simp [b,na]
  have hx : nf (pair cmd b)=true := by simp [nc,nb]
  have f1 := rgt nf_cap (show nf (pair (e.second j) a)=true by simp [na]) hx hot_cap
  have f2 := rgt (e.ns j) na hx (e.hs _)
  have f3 := rgt (e.ne v) (show nf (pair (e.enc v) (pair (e.enc u) (cellG (e.enc v))))=true by simp) hx (e.he _)
  have f4 := rgt (e.ne v) (show nf (pair (e.enc u) (cellG (e.enc v)))=true by simp) hx (e.he _)
  have f5 := lft (e.ne u) (show nf (cellG (e.enc v))=true by simp) hx (e.he _)
  exact (cell nc nb).comp (f1.comp (f2.comp (f3.comp (f4.comp (f5.comp (e.toStripU u hx))))))

end Store

namespace Limits
variable {α : Type} [DecidableEq α]

def PathLink (a b : Term) := ∃ p, Link a (route p) b
theorem PathLink.comp (h : PathLink a b) (j : PathLink b c) : PathLink a c := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,j⟩ := j
  exact ⟨p++q,by rw [route_append]; exact h.comp j⟩
theorem PathLink.physical (h : PathLink a b) (f : Sweep) :
    ∃ p n, DirectS.atPath (f.atTime n a) p = some b := by
  obtain ⟨p,l⟩ := h
  obtain ⟨n,k⟩ := l.transfer f
  exact ⟨p,n+0,(Flow.route_at (k 0)).1⟩

omit [DecidableEq α] in
theorem any_row (leaf : α → Term) (hn : ∀ i, nf (leaf i)=true) (hh : ∀ i, Hot (leaf i))
    (hx : nf x=true) {i : α} {is : List α} (mem : i ∈ is) :
    PathLink (bankAux leaf is ⋄ x) (leaf i ⋄ x) := by
  induction is with
  | nil => contradiction
  | cons j js ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨[false],(lft (hn _) (bankAux_nf _ hn _) hx (hh _)).comp (Link.id _)⟩
    · have h : PathLink (bankAux leaf (j::js) ⋄ x) (bankAux leaf js ⋄ x) :=
        ⟨[true],(rgt (hn _) (bankAux_nf _ hn _) hx (hh _)).comp (Link.id _)⟩
      exact h.comp (ih m)

theorem any_command {seg : List Bool} {l : Alphabet α} {key : α} {env : Term}
    (h : Present seg l key env) (ne : nf env=true) (cmd : α → Term)
    (hn : ∀ i, nf (cmd i)=true) (hh : ∀ i, Hot (cmd i)) (i : α) :
    PathLink (switch l seg cmd ⋄ env) (cmd i ⋄ pack (cmd i) env) := by
  have pick : PathLink (switch l seg cmd ⋄ env) (pad l seg i (cmd i) ⋄ env) :=
    any_row (fun j => pad l seg j (cmd j)) (fun j => pad_nf l seg j _ (hn _))
      (fun j => pad_hot l seg j _ (hh _)) ne (List.mem_dedup.mpr (l.cover i))
  have p : PathLink (pad l seg i (cmd i) ⋄ env) (cellG (cmd i) ⋄ env) :=
    ⟨offset l seg i,send _ (by simp [hn]) (hot_cell _) ne⟩
  have q : PathLink (cellG (cmd i) ⋄ env) (strip seg (mask l key) ⋄ pair (cmd i) env) :=
    ⟨true::seg,h (hn _)⟩
  have nc := hn i
  have n : nf (pair (cmd i) env)=true := by simp [nc,ne]
  have atKey := strip_at (mask_at l key key) seg n
  rw [decide_eq_true rfl] at atKey
  apply ((pick.comp p).comp q).comp
  refine ⟨hops seg (l.items.idxOf key) ++ [false,true,true,false],?_⟩
  rw [route_append]
  have k := atKey.comp ((gate_on n).comp ((lft nc ne (by simp [n]) (hh i)).comp (Link.id _)))
  rw [seq_assoc, jack,seq_assoc] at k
  exact k

variable (tags : Tags Q Γ) (δ : Q → Γ → Instruction Q Γ) (blank : Γ)
def installed (h : Heap Q Γ) (i j : Desc.Tag Q Γ) :=
  let e := store tags δ blank
  let d := pair (writeHead tags δ blank i j) (pack (e.leaf i j) (pack (e.second j) (e.arg h)))
  d ⋄ cellG d

theorem every_entry (h : Heap Q Γ) (i j : Desc.Tag Q Γ) :
    let e := store tags δ blank
    PathLink (e.tab ⋄ e.arg h) (installed tags δ blank h i j) := by
  let e := store tags δ blank
  have first := any_command (e.presentV h.focus h.opposite) (e.na h) e.second e.ns e.hs j
  have na : nf (pack (e.second j) (e.arg h))=true := by simp
  have next := any_command (e.presentUAny j h.focus h.opposite) na (fun k => e.leaf k j)
    (fun k => e.nl k j) (fun k => e.hl k j) i
  have last := install (head_nf tags (Compiled.resultTag (delta δ) blank (i,j)) i.endAfter)
    (head_hot _ _ _) (show nf (pack (e.leaf i j) (pack (e.second j) (e.arg h)))=true by simp)
  have path : PathLink (e.leaf i j ⋄ pack (e.leaf i j) (pack (e.second j) (e.arg h)))
      (installed tags δ blank h i j) := by
    refine ⟨[false,false,true,false],?_⟩
    have eq : route [false,false,true,false] = installPath := by
      have rid (p : Sel) : seqS p some = p := by
        funext x
        simp [seqS]
      simp only [route,installPath,rid]
    rw [eq]
    exact last
  exact (first.comp next).comp path

theorem every_entry_physical (h : Heap Q Γ) (i j : Desc.Tag Q Γ) (f : Sweep) :
    let e := store tags δ blank
    ∃ p n, DirectS.atPath (f.atTime n (e.tab ⋄ e.arg h)) p =
      some (installed tags δ blank h i j) :=
  (every_entry tags δ blank h i j).physical f
end Limits
end Live
