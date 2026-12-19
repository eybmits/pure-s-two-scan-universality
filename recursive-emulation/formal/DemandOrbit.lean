import DemandSwitch
import LiveLimit
namespace Live.LazyTable
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
open Live.Branch (Lifts Socket seek_socket cont_socket Free)
open DirectMemory.Compiled (resultTag)
local infixl:70 " ⋄ " => Term.app

/-- Only the two dispatches are constrained by Search. The interface
before and after them has the usual fresh-payload contract. -/
def Round (n m : Nat) (a b : Term) (K : Term → Term) :=
  ∃ x y z F G H J,
    Keeps a (R ⊙ₗ seek) x F ∧ Search (tapPath n segV) m x y G ∧
    Search (tapPath n segU) m y z H ∧ Keeps z (installPath ⊙ₗ continueS) b J ∧
    K = F ∘ G ∘ H ∘ J

theorem Round.keeps {n m a b K} (h : Round n m a b K) :
    Keeps a (successor n m) b K := by
  obtain ⟨_,_,_,_,_,_,_,i,j,k,l,rfl⟩ := h
  have v := i.comp (j.keeps.comp (k.keeps.comp l))
  rw [seq_assoc] at v
  unfold successor drive
  simp only [seq_assoc]
  exact v

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable (tags : Tags Q Γ) (δ : Q → Γ → Instruction Q Γ) (blank : Γ)

theorem table_access (h : Heap Q Γ) (lib : h.opposite.hasLibrary=true) :
    let e := store tags δ blank
    Socket (e.call h) (R ⊙ₗ seek) (e.tab ⋄ e.arg h) := by
  let e := store tags δ blank
  have openCall : Link (e.call h) R (e.next h) :=
    Live.project true (e.launch h) (hot_cap _)
  exact (Socket.step openCall).comp (seek_socket e h lib)

theorem one {h h' : Heap Q Γ} (lib : h.opposite.hasLibrary=true)
    (mv : Heap.machineStep (delta δ) blank h = some h') :
    ∃ K, Round tags.items.length (width tags) (node tags δ blank h) (node tags δ blank h') K := by
  let e := store tags δ blank
  have s₁ := table_access tags δ blank h lib
  obtain ⟨F,fr,fl,fs⟩ := s₁
  obtain ⟨G,sg⟩ := search_bank (presentV e h.focus h.opposite) (e.na h) e.second e.ns e.hs
  have nk : nf (pack (e.second h.opposite.tag) (e.arg h))=true := by simp
  obtain ⟨H,sh⟩ := search_bank (presentU e h.focus h.opposite) nk
    (fun a => e.leaf a h.opposite.tag) (fun a => e.nl a _) (fun a => e.hl a _)
  obtain ⟨m,hm⟩ : ∃ m, h.opposite.mark = some m := by
    cases hm : h.opposite.mark with
    | none => simp [Heap.machineStep,hm] at mv
    | some m => exact ⟨m,rfl⟩
  let i := δ m.state (h.focus.top.getD blank)
  let turn := i.moveRight != m.rightward
  let st : Mark Q := ⟨i.nextState,i.moveRight⟩
  let new := Desc.grown turn st i.write h.focus h.opposite
  have eq : Heap.advance h turn st i.write = h' := by
    simpa [Heap.machineStep,hm,delta,i,turn,st] using mv
  subst h'
  have key : resultTag (delta δ) blank (h.focus.tag,h.opposite.tag) = new.tag := by
    rw [show new.tag = Desc.newTag turn st i.write h.focus.tag h.opposite.tag from Desc.tag_grown ..]
    simp [resultTag,Desc.tag,hm,delta,turn,st,i]
  have first := install (head_nf tags (resultTag (delta δ) blank
    (h.focus.tag,h.opposite.tag)) h.focus.tailEmpty) (head_hot _ _ _) (e.nb h.focus h.opposite)
  have out := cont_socket e h.focus h.opposite turn st i.write
    (x:=cellG (e.enc new)) (by simp) lib
  have start := Free.socket first Free.install
  have last : Socket (e.leaf h.focus.tag h.opposite.tag ⋄ e.box h.focus h.opposite)
      (installPath ⊙ₗ continueS) (e.call (Heap.advance h turn st i.write)) := by
    apply start.comp
    rw [key]
    exact out
  obtain ⟨J,jl,jr,js⟩ := last
  exact ⟨_,_,_,_,F,G,H,J,⟨fr,fl,fun _ r => fs r⟩,sg,sh,⟨jl,jr,fun _ r => js r⟩,rfl⟩

variable (x₀ : Tape Q Γ)

def chain (K : Nat → Term → Term) : Nat → Term → Term
  | 0 => id
  | i+1 => chain K i ∘ K i

/-- An orbit with a common sequence of contexts for all prefix lengths.
At each checkpoint the next call is completely fresh, and its two lookups
are performed by Search. The frozen siblings of earlier lookups survive
unchanged as the computation continues inside the selected command. -/
theorem orbit :
    let C := fun i => node tags δ blank (flow δ blank x₀ i)
    ∃ K : Nat → Term → Term,
      (∀ i, Round tags.items.length (width tags) (C i) (C (i+1)) (K i)) ∧
      (∀ i, Keeps (input tags δ blank x₀) (iter (locate tags) i) (C i) (chain K i)) ∧
      ∀ i, Reach (chain K i (C i)) (chain K (i+1) (C (i+1))) := by
  let C := fun i => node tags δ blank (flow δ blank x₀ i)
  choose K k using fun i => one tags δ blank (flow_lib δ blank x₀ i) (flow_step δ blank x₀ i)
  have keep (i) : Keeps (input tags δ blank x₀) (iter (locate tags) i) (C i) (chain K i) := by
    induction i with
    | zero => exact ⟨fun h => h,.refl,fun _ _ => rfl⟩
    | succ i ih => exact ih.comp (k i).keeps
  exact ⟨K,k,keep,fun i => (keep i).1 (k i).keeps.2.1⟩

/-- In contrast, if all contractions are allowed we can expose the
literal installed term of any row, at any tick, from the original seed. -/
theorem unrestricted (i : Nat) (u v : Desc.Tag Q Γ) :
    ∃ t, Reach (input tags δ blank x₀) t ∧
      Occ (Limits.installed tags δ blank (flow δ blank x₀ i) u v) t := by
  let h := flow δ blank x₀ i
  let e := store tags δ blank
  obtain ⟨K,_,ks,_⟩ := orbit tags δ blank x₀
  obtain ⟨F,fl,fr,fs⟩ := table_access tags δ blank h (flow_lib δ blank x₀ i)
  obtain ⟨p,hp⟩ := Limits.every_entry tags δ blank h u v
  obtain ⟨n,hit⟩ := hp.transfer inner
  let t := inner.atTime n (e.tab ⋄ e.arg h)
  have rt : Reach (e.tab ⋄ e.arg h) t := inner.later _ _
  have ru := fr.trans (fl rt)
  have opening : (R ⊙ₗ seek) (F t) = some t := fs rt
  have inside := Flow.Tracks.occ (Flow.Tracks.seq (Flow.Tracks.next true) Flow.tracks_seek) opening
  have bigger : iter (locate tags) i (chain K i (F t)) = some (F t) := (ks i).2.2 _ ru
  refine ⟨_,(ks i).2.1.trans ((ks i).1 ru),?_⟩
  have occ : Occ (Limits.installed tags δ blank h u v) t := by
    exact (Flow.route_at (hit 0)).2
  exact occ.trans (inside.trans (iter_occ _ _ _ bigger))

end Live.LazyTable
