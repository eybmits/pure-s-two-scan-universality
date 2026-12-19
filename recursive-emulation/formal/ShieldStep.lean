import ShieldMemory
namespace Shield
open TwoScans TwoScans.Term TwoScans.Frames DirectS
open MultiwayObstruction (Reach)
open DirectMemory MultiwayFork
local infixl:70 " ⋄ " => Term.app
open MultiwayProduct (SetOfWords History)
open DirectMemory.Compiled (Key marker resultTag directory address)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]


theorem lookupRoute (tags : Tags Q Γ) (f : Key Q Γ → Term)
    (hf : ∀ a, nf (f a)=true) (hot : ∀ a, Hot (f a)) (k : Key Q Γ)
    (keys : List (Key Q Γ)) (mem : k ∈ keys) {x} (hx : nf x=true)
    (p : List Bool) (op : Op Q Γ) :
    Route (directory f keys ⋄ x) (read tags (address k keys ++ p,op)) (f k ⋄ x) (read tags (p,op)) := by
  induction keys with
  | nil => contradiction
  | cons a ks ih =>
    by_cases eq : k = a
    · subst a
      simpa [address,directory,pick] using
        goPair tags (hf k) (Compiled.directory_normal _ hf ks) hx (hot k) false p op
    · have r := goPair tags (hf a) (Compiled.directory_normal _ hf ks) hx (hot a) true (address k ks ++ p) op
      simpa [address,eq,directory] using r.comp (ih (List.mem_of_ne_of_mem eq mem))

variable (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ)
def row (b : Bool) (k : Key Q Γ) := put (marker tags (resultTag (δ b) blank k))
def dir (b : Bool) := directory (row tags δ blank b) (tags.prod tags).items

theorem row_nf (b k) : nf (row tags δ blank b k)=true := by simp [row,Compiled.marker]
theorem dir_nf (b) : nf (dir tags δ blank b)=true :=
  Compiled.directory_normal _ (row_nf tags δ blank b) _

theorem dir_hot (b) : Hot (dir tags δ blank b) := by
  have p := (tags.prod tags).cover ((Desc.zero : Desc Q Γ).tag,(Desc.zero : Desc Q Γ).tag)
  unfold dir
  cases hk : (tags.prod tags).items with
  | nil => rw [hk] at p; contradiction
  | cons => exact hot_pair (hot_put _) _

def book : Book Q Γ :=
  ⟨tags,pair (dir tags δ blank false) (dir tags δ blank true),
   by simp [dir_nf],hot_pair (dir_hot tags δ blank false) _⟩
def node (h) := (book tags δ blank).call h
def input (x : Tape Q Γ) := node tags δ blank (Heap.initial x)
def arm (h : Heap Q Γ) (b : Bool) := dir tags δ blank b ⋄ (book tags δ blank).arg h
def look (tags : Tags Q Γ) (h : Heap Q Γ) := read tags (branch tags (Book.key h))
def report (tags : Tags Q Γ) (t : Term) := (read tags cp t).words

theorem node_blank (h) : report tags (node tags δ blank h) = ∅ :=
  congrArg Snapshot.words (quiet tags cp _ (cold_pair _ _ _))

theorem arm_blank (h b) : look tags h (arm tags δ blank h b) = ∅ :=
  quiet tags _ _ (cold_left (cool (dir_nf tags δ blank b)) _)

theorem dispatch (h : Heap Q Γ) (b : Bool) :
    let e := book tags δ blank
    let k := resultTag (δ b) blank (Book.key h)
    Route (arm tags δ blank h b) (look tags h)
      (e.arg h ⋄ cellG (descG (marker tags k) (e.arg h)))
      (read tags (afterTag (.built h.focus.tailEmpty) k)) := by
  let e := book tags δ blank
  let f := row tags δ blank b
  let k := Book.key h
  have r := lookupRoute tags f (row_nf tags δ blank b) (fun _ => hot_put _)
    k (tags.prod tags).items ((tags.prod tags).cover k) (e.na h)
    [false,false,true,false] (.built h.focus.tailEmpty)
  exact r.comp (installRoute tags (resultTag (δ b) blank k) h.focus.tailEmpty (e.na h))

theorem enabled (h h' : Heap Q Γ) (b : Bool) (lib : h.opposite.hasLibrary=true)
    (mv : Heap.machineStep (δ b) blank h = some h') :
    Route (arm tags δ blank h b) (look tags h) (node tags δ blank h') (read tags cp) := by
  let e := book tags δ blank
  obtain ⟨m,hm⟩ : ∃ m, h.opposite.mark = some m := by
    cases hm : h.opposite.mark with
    | none => simp [Heap.machineStep,hm] at mv
    | some m => exact ⟨m,rfl⟩
  cases g : δ b m.state (h.focus.top.getD blank) with
  | none => simp [Heap.machineStep,hm,g] at mv
  | some i =>
    let turn := i.moveRight != m.rightward
    let st : Mark Q := ⟨i.nextState,i.moveRight⟩
    let new := Desc.grown turn st i.write h.focus h.opposite
    have eq : Heap.advance h turn st i.write = h' := by simpa [Heap.machineStep,hm,g,turn,st] using mv
    subst h'
    have key : resultTag (δ b) blank (Book.key h) = new.tag := by
      rw [show new.tag = Desc.newTag turn st i.write h.focus.tag h.opposite.tag from Desc.tag_grown ..]
      simp [resultTag,Book.key,Desc.tag,hm,g,turn,st]
    have first := dispatch tags δ blank h b
    dsimp only at first
    rw [key] at first
    exact first.comp (e.continuation h.focus h.opposite turn st i.write
      (x:=cellG (descG (marker tags new.tag) (e.arg h))) (by simp [Compiled.marker]) lib)

theorem disabled (h : Heap Q Γ) (b : Bool)
    (mv : Heap.machineStep (δ b) blank h = none)
    {t} (r : Reach (arm tags δ blank h b) t) : look tags h t = ∅ := by
  have key : resultTag (δ b) blank (Book.key h) = (Desc.zero : Desc Q Γ).tag := by
    cases hm : h.opposite.mark with
    | none => simp [resultTag,Book.key,Desc.tag,hm]
    | some m =>
      cases g : δ b m.state (h.focus.top.getD blank) with
      | none => simp [resultTag,Book.key,Desc.tag,hm,g]
      | some i => simp [Heap.machineStep,hm,g] at mv
  have first := dispatch tags δ blank h b
  dsimp only at first
  rw [key] at first
  obtain ⟨u,_,p⟩ := first.visit _ r
  exact p.now.trans (stop tags _)

end Shield
