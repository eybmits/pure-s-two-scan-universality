import MultiwayFork

/-! The raw subterm decoder accepts an off-route checkpoint that cannot
occur in the simulated machine. This disproves the scan-all-addresses
converse of MultiwayFork.run_readable, already on the fixed parallel orbit. -/
namespace MultiwayGhost
open TwoScans TwoScans.Term TwoScans.Frames DirectS DirectMemory
open DirectMemory.Compiled DirectMemory.Encoding MultiwayFork
local infixl:70 " ⋄ " => Term.app

/-- The left sibling of the builder's genuine continuation contains n n. -/
theorem ghost_install {k h : Term} (hk : nf k = true) (hh : nf h = true) :
    let n := cell (descriptor k h)
    Track 8 [false,false,false] (install k ⋄ h) (n ⋄ n) := by
  let u := descriptor k h
  let x := s ⋄ u
  have hu : nf u = true := by simp [u,hk,hh]
  have hx : nf x = true := by simp [x,hu]
  have p := feed_left (show nf (s ⋄ (s ⋄ k)) = true by simp [hk])
    (show nf (feed s builder) = true by simp) hh hu
  have q := feed_left nf_s nf_builder hu hx
  have b := builder_four hu
  have left : Track 4 [false] (builder ⋄ x) (cell u ⋄ cell u) :=
    ⟨path_append b.located (by rfl : atPath _ [false] = some _),b.before⟩
  exact (p.comp q).comp left

def rightMark : Mark Unit := ⟨(),true⟩
def writer : Choices Unit Bool := fun _ _ _ => some ⟨(),true,true⟩
def initial : Tape Unit Bool := ⟨rightMark,[],[]⟩
def ghost : Tape Unit Bool := ⟨rightMark,[true],[true]⟩

theorem invariant {a t : Tape Unit Bool} {bs} (run : Run writer false a bs t)
    (direction : a.control.rightward = true) (empty : a.focus = []) :
    t.control.rightward = true ∧ t.focus = [] := by
  induction run with
  | nil => exact ⟨direction,empty⟩
  | cons b move _ ih =>
    simp [Heap.tapeStep,writer] at move
    rw [←move] at ih
    exact ih rfl (by simp [Heap.tapeAdvance,direction,empty])

theorem ghost_unreachable : ¬∃ bs, Run writer false initial bs ghost := by
  rintro ⟨bs,run⟩
  have impossible := (invariant run rfl rfl).2
  cases impossible

/-- Even with an exact structural tape decoder, the set formed by trying
every raw address contains a spurious logical configuration. Both source
choice slots expose the same write-one-and-move-right operation. -/
theorem scan_all_unsound (tags : Tags Unit Bool) :
    (∃ n p, ((atPath (rounds n (MultiwayFork.seed tags writer false initial)) p).bind
              (Decode.read tags)) = some ghost) ∧ ¬∃ bs, Run writer false initial bs ghost := by
  refine ⟨?_,ghost_unreachable⟩
  let e := compiled tags writer false
  let old : Desc Unit Bool := .baseEmpty rightMark
  let h : Heap Unit Bool := ⟨old,old⟩
  let H := contextArg e h
  let new : Desc Unit Bool := .grown false rightMark true old old
  let k := (old.tag,old.tag)
  have norm : nf H = true := nf_environment (nf_encode _ _) (nf_encode _ _)
  obtain ⟨n,p,_,table⟩ := fork_call e h (by rfl)
  have choose := pair_left (encoding tags (writer false) false).table_normal
    (encoding tags (writer true) false).table_normal norm
  have leaf := directory_hit (fun j => install (marker tags (resultTag (writer false) false j)))
    (by intro j; simp [install,Compiled.marker]) k (tags.prod tags).items ((tags.prod tags).cover k) norm
  have correct : resultTag (writer false) false k = new.tag := rfl
  rw [correct] at leaf
  have build := ghost_install (show nf (marker tags new.tag) = true from marker_normal _) norm
  have tr := ((table.comp choose).comp leaf).comp build
  obtain ⟨t,q,loc⟩ : Native (e.checkpoint h) (e.checkpoint ⟨new,new⟩) := .of_track tr
  have rep : (Heap.mk new new).Represents ghost := by exact ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨t,q,by
    change (atPath (rounds t (e.checkpoint h)) q).bind (Decode.read tags) = _
    rw [loc.located]
    exact read_checkpoint tags writer false rep⟩

end MultiwayGhost
#print axioms MultiwayGhost.scan_all_unsound
