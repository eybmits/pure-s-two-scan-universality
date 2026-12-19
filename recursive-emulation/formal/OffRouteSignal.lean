import DirectCertified

/-!
Test of the deterministic direct compiler. This supplement uses the public
Direct_S_Emulation_Proof sources without modifying them.

In the extracted project run "lake build DirectCertified" and then
"lake env lean /absolute/path/to/OffRouteSignal.lean".

The machine moves right on 0 and halts on 1. Its input is all blanks (0).
The actual detector is correct at every parallel round. The variant that
restarts this same detector at every subtree and accepts any hit is unsound.
This does not address other possible selectors or other encodings.
-/
namespace OffRouteSignal
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory DirectMemory.Encoding DirectMemory.Compiled
open DirectS DirectControl DirectTerminal DirectTrajectory
open DirectQueries DirectOutput

abbrev Q := Phase (DirectPost.Control Unit)

def M : Turing.TM0.Machine Bool Unit :=
  fun _ a => if a then none else some ((),.move .right)
def machine : Machine Q Bool := extend (DirectPost.instruction M)
def live : Mark Q := ⟨.live ((),false),true⟩
def init : Tape Q Bool := ⟨live,[],[]⟩
def alarm : Mark Q := ⟨.signal,true⟩
def spurious : Tape Q Bool := ⟨alarm,[],[true]⟩

theorem always_live (i : Nat) :
    let v := clock (DirectTrajectory.next machine false) i init
    v.control = live ∧ v.focus = [] := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [clock_succ]
    dsimp only at ih ⊢
    obtain ⟨ctrl,empty⟩ := ih
    simp only [DirectTrajectory.next,Heap.tapeAdvance,ctrl,empty]
    exact ⟨rfl,rfl⟩

variable (tags : Tags Q Bool)

def snapshot (n : Nat) := rounds n (seed tags machine false init)

theorem no_global_signal (n : Nat) : hit tags signal (snapshot tags n) = false := by
  unfold snapshot
  rw [hit_iff]
  cases h : readSnapshot tags (rounds n (seed tags machine false init)) with
  | none => rfl
  | some t =>
    obtain ⟨i,rfl⟩ := (read_graph tags machine false init t).mp ⟨n,h⟩
    simp only [Option.any_some,(always_live i).1]
    rfl

/-- Use a real directory key for a tape whose currently scanned bit is 1.
The actual tape has no 1. Even this row receives the real old environment. -/
theorem off_route :
    ∃ n p u, 0 < n ∧ atPath (snapshot tags n) p = some u ∧
      hit tags signal u = true ∧ readSnapshot tags u = some spurious := by
  let e := encoding tags (optional machine) false
  let old : Desc Q Bool := .baseEmpty live
  let k := ((Desc.base live true old).tag,old.tag)
  let new := Desc.grown false alarm true old old
  let h := Heap.advance ⟨old,old⟩ false alarm true
  have rep : h.Represents spurious := ⟨rfl,rfl,rfl,rfl⟩
  have key : resultTag (optional machine) false k = new.tag := rfl
  have route := directory_hit
    (fun j => install (marker tags (resultTag (optional machine) false j)))
    (by intro j; simp [install,Compiled.marker]) k (tags.prod tags).items ((tags.prod tags).cover k)
    (x:=environment (e.encode old) (e.encode old))
    (nf_environment (nf_encode _ _) (nf_encode _ _))
  rw [key] at route
  obtain ⟨n,p,pos,tr⟩ := step_given_leaf e old old false alarm true rfl (Native.of_track route)
  have pick : (reader tags).select (e.checkpoint h) ([],.check) = some [] :=
    (checkpoint_gate tags (optional machine) false h.focus h.opposite).before 0 (by decide)
  refine ⟨n,p,e.checkpoint h,pos,tr.located,?_,?_⟩
  · exact hit_at tags signal (optional machine) false pick (Decode.at_nil _) rep
  · unfold readSnapshot DirectTrajectory.select
    rw [pick]
    exact Decode.read_correct tags (optional machine) false h spurious rep

theorem scan_any_subtree_fails :
    (∀ n, hit tags signal (snapshot tags n) = false) ∧
    ∃ n p u, 0 < n ∧ p ≠ [] ∧ atPath (snapshot tags n) p = some u ∧
      hit tags signal u = true ∧ readSnapshot tags u = some spurious := by
  obtain ⟨n,p,u,pos,loc,det,read⟩ := off_route tags
  refine ⟨no_global_signal tags,n,p,u,pos,?_,loc,det,read⟩
  intro nil
  rw [nil,Decode.at_nil] at loc
  have eq := Option.some.inj loc
  rw [←eq,no_global_signal] at det
  contradiction

/-- An explicit finite tag enumeration, so the example does not need
a user-supplied witness of the finiteness assumption. -/
def alphabet : Tags Q Bool :=
  let states : Alphabet Unit := ⟨[()], by intro a; cases a; simp⟩
  Alphabet.tags (phases (states.prod Alphabet.bools)) Alphabet.bools

theorem concrete :
    (∀ n, hit alphabet signal (snapshot alphabet n) = false) ∧
    ∃ n p u, 0 < n ∧ p ≠ [] ∧ atPath (snapshot alphabet n) p = some u ∧
      hit alphabet signal u = true ∧ readSnapshot alphabet u = some spurious :=
  scan_any_subtree_fails alphabet

end OffRouteSignal
