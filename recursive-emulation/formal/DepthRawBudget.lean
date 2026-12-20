import DepthRawTape

/-! A uniform polynomial budget for the branching reader. We count
navigation instructions on a tree with colours precomputed, and charge
one descriptor lookup per stack slot whether or not that slot is used.
The bound is on these operations, independent of the transition table. -/
namespace Live.Branch.Raw.Uniform
open TwoScans TwoScans.Term
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
open DepthS.Branch (Machine₂)
open DepthS.Branch.Machine₂ (point)
variable {q k : Nat}
variable {s₀ t u v : Term} {w : History} {d : Bool}
open DirectMemory.Compiled (markerNat)
open TwoScans.Frames (nf)
variable {B : Nat}

theorem prod_len {α β : Type} (a : Alphabet α) (b : Alphabet β) :
    (a.prod b).items.length=a.items.length*b.items.length := by
  change (a.items.flatMap (fun x => b.items.map (fun y => (x,y)))).length=_
  induction a.items with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_map,List.length_cons,Nat.succ_mul]
    omega

def tags (q k : Nat) := 10*(2*(q+1)+1)*(k+2)

theorem key_count (q k : Nat) : (keys q k).items.length=tags q k := by
  simp only [keys,Alphabet.tags,Alphabet.project,Alphabet.option,List.length_map,
    List.length_cons,prod_len,alphabet,List.length_finRange]
  change 5*((((q+1)*2)+1)*(((k+1)+1)*2))=_
  unfold tags
  rw [show (10:Nat)=5*2 by rfl,Nat.mul_comm (q+1) 2,show k+1+1=k+2 by rfl]
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

def fixed (q k B : Nat) (t : Term) :=
  (Labels.read (keys q k) B t).map (fun x => Label.of q k (point x))

def meter (q k B : Nat) (t : Term) :=
  let n := (keys q k).items.length
  let m := width (keys q k)
  Query.build (fixed q k B) (fun _ => 2*B+1) (Query.compile B n m).code B t

def allowance (B n : Nat) := (2*Query.bound B n n + (2*B+1))*B

theorem allowance_mono {n i : Nat} (l : n≤i) : allowance B n≤allowance B i := by
  unfold allowance Query.bound
  gcongr

theorem evaluation (q k : Nat) (s : size t≤B) :
    (meter q k B t).1=body q k t ∧ (meter q k B t).2≤allowance B (tags q k) := by
  let n := (keys q k).items.length
  let m := width (keys q k)
  have w : m≤n := (List.dedup_sublist _).length_le
  obtain ⟨eq,h⟩ := Query.budget (fixed q k B) (fun _ => 2*B+1)
    (Query.compile B n m) (a:=2*B+1) (fun _ _ => le_rfl) t s
  refine ⟨eq.trans ?_,h.trans ?_⟩
  · apply image_ext
    intro w
    rw [body,exact_read,exact_read]
    change (walk n m w t).map _=(walk n m w t).map _
    cases g : walk n m w t with
    | none => rfl
    | some u =>
      have := walk_size n m w g
      simp only [Option.map_some,fixed,value,Labels.read_eq _ (show size u≤B by omega)]
  · rw [← key_count,allowance]
    change _ ≤ (2*Query.bound B n n + (2*B+1))*B
    unfold Query.bound
    gcongr

def run : Term → Query.Answer (Option Label)
  | app (app s (app (app s a) b)) t =>
    meter (size a-1) (size b-1) (size (app (app s (app (app s a) b)) t)) t
  | _ => (.empty,0)

def poly (B : Nat) := allowance B (tags B B)

theorem polynomial (t : Term) : (run t).1=decode t ∧ (run t).2≤poly (size t) := by
  unfold run decode
  split
  · rename_i a b z
    have e : size z≤size (app (app s (app (app s a) b)) z) := by simp only [size]; omega
    obtain ⟨eq,h⟩ := evaluation (size a-1) (size b-1) e
    refine ⟨eq,h.trans (allowance_mono ?_)⟩
    simp only [tags,size]
    gcongr <;> omega
  · split
    · rename_i h; exact (h _ _ _ rfl).elim
    · exact ⟨rfl,Nat.zero_le _⟩

theorem encoded_size (m : Machine₂ (Letters q) (Letters k)) (x : Tape (Letters q) (Letters k)) :
    let T := size (memory (keys q k) m.delta m.blank).tab
    size (input m x) ≤ 2148 + q + k + 1254 * tags q k + 2*T +
      (715 + 418 * tags q k + T) * (x.focus.length+x.opposite.length) := by
  let e := memory (keys q k) m.delta m.blank
  have h := Live.call_explicit e x
  have z : e.tags.items.length=tags q k := key_count _ _
  rw [z] at h
  change size (wrap q k (e.call (Heap.initial x))) ≤ _
  simp only [wrap,pair,size,Compiled.markerNat_size]
  change _ ≤ 2148 + q + k + 1254 * tags q k + 2*size e.tab +
    (715 + 418 * tags q k + size e.tab) * (x.focus.length+x.opposite.length)
  omega

end Live.Branch.Raw.Uniform
