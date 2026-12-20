import SpineInstructions
import InterpFull

/-! A single finite binary stack program is universal. The initial left
stack is empty. The right stack is filled by pushing the bits produced by
a fixed block encoder. The result is the final left stack itself. -/
namespace DepthS.Interpreter.SpineGuest
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)
open TwoScans TwoScans.Automata TwoScans.UniversalPost
open DirectPost (view eval_tape)
open Shield.Universal (TM)
open Macro
open Turing
open Nat.Partrec (Code)

variable {p : List Ins} {k : Nat} {x : Stacks} {y : Bits} {t : Config}

theorem inRange (r : OpResult p k x y) : k < p.length := by
  cases r with
  | last h _ _ | more h _ _ _ => exact (List.getElem?_eq_some_iff.mp h).choose

theorem produces (r : OpResult p k x y) (f : Fetch p k x t) : Gives t y := by
  induction r generalizing t with
  | last rd op dest =>
    obtain ⟨_,a,b⟩ := execute f rd op dest (by intro i h; cases h)
    exact a.quiet.gives (finished b)
  | more rd op dest r ih =>
    obtain ⟨_,a,b⟩ := execute f rd op dest (by intro i h; cases h; exact inRange r)
    exact a.quiet.gives (ih b)

theorem stop (g : Gives t y) : ∃ i, out (clock step i t)=.stop := by
  obtain ⟨_,read⟩ := parse_total (g:=machine.trace t) g
  obtain ⟨i,_,e⟩ := List.mem_map.mp (parse_stop read)
  exact ⟨i,e⟩

theorem unique {y' : Bits} (g : Gives t y) (h : Gives t y') : y=y' := by
  obtain ⟨_,read⟩ := parse_total (g:=machine.trace t) g
  exact Option.some.inj (read.symm.trans (first_stop (g:=machine.trace t) h (parse_stop read)))

def resume (p : List Ins) (x : Stacks) : Option Nat → Bits → Prop
  | none,y => y=x.l
  | some k,y => OpResult p k x y

theorem prepend {i : Ins} {b : Bool} {z : Stacks} {d : Option Nat}
    (rd : p[k]?=some i) (op : x.update i.op=(b,z)) (dest : (i.pick b).dest k=d)
    (tail : resume p z d y) : OpResult p k x y := by
  cases d with
  | none =>
    change y=z.l at tail
    exact tail.symm ▸ OpResult.last rd op dest
  | some j => exact .more rd op dest tail

variable {Q : Type}

theorem branch (u : Tree Q) (x : Stacks) : ∃ d z, Runs u x d z := by
  induction u generalizing x with
  | done => exact ⟨_,_,.done _⟩
  | go q => exact ⟨_,_,.go q _⟩
  | node o l r a b =>
    rcases h : x.update o with ⟨_|_,z⟩
    · obtain ⟨_,_,c⟩ := a z
      exact ⟨_,_,.zero h c⟩
    · obtain ⟨_,_,c⟩ := b z
      exact ⟨_,_,.one h c⟩

theorem expand {u : Tree Q} {d : Option Q} {z : Stacks} {loc : Q → Nat}
    (r : Runs u x d z) (s : Block p k (u.assemble loc k))
    (tail : resume p z (d.map loc) y) : resume p x (u.entry loc k) y := by
  induction r generalizing k with
  | done | go => exact tail
  | @zero x w o l r q z op a ih =>
    unfold Tree.assemble at s
    exact prepend s.head op (encodeTo_dest _ _) (ih s.tail.split.1 tail)
  | @one x w o l r q z op a ih =>
    unfold Tree.assemble at s
    have right := s.tail.split.2
    rw [Tree.length] at right
    exact prepend s.head op (encodeTo_dest _ _) (ih right tail)

variable [DecidableEq Q] (m : Net Q)

theorem reflect {q : Q} {i : Nat} (f : m.At q x t) (h : out (clock step i t)=.stop) :
    ∃ y, OpResult m.code (m.addr q) x y := by
  induction i using Nat.strong_induction_on generalizing t q x with
  | h i ih =>
    obtain ⟨d,z,r⟩ := branch (m.body q) x
    obtain ⟨u,a,b⟩ := m.proceed (q:=q) r f
    have e : (m.body q).entry m.addr (m.addr q) = some (m.addr q) := by
      have g := m.active q
      cases eq : m.body q <;> simp [eq,Tree.entry,Tree.count] at g ⊢
    have tail : ∃ y, resume m.code z (d.map m.addr) y := by
      cases d with
      | none => exact ⟨z.l,rfl⟩
      | some j =>
        obtain ⟨k,l,c⟩ := later_stop a.1 h
        obtain ⟨n,w,v⟩ := a.2.stop c
        exact ih n (lt_of_le_of_lt w l) (q:=j) (x:=z) b v
    obtain ⟨y,hz⟩ := tail
    have result := expand r (m.segment q) hz
    rw [e] at result
    exact ⟨_,result⟩

theorem netIff (w : Bits) : OpResult m.code 0 (load w) y ↔ Gives (m.init w) y := by
  have f := m.loaded w
  unfold Net.At at f
  rw [m.atStart] at f
  refine ⟨fun r => produces r f,fun g => ?_⟩
  obtain ⟨i,h⟩ := stop g
  obtain ⟨z,r⟩ := reflect m (m.loaded w) h
  rw [m.atStart] at r
  exact unique (produces r f) g ▸ r

/-- Input is pushed in this order, so the stack stores its reversal. -/
def digit (b : Bool) : Bits := if b then [false,true,true] else [false,true]
def separator : Bits := [false,true,true,true]
def ending : Bits := [false,true,true,false,true,true,true,true]
def encode (w x : Bits) : Bits :=
  w.flatMap digit ++ separator ++ x.flatMap digit ++ ending

open BinaryInput (col)

theorem data_eq (w : Bits) :
    (store Post.cells (w.reverse.map (fun b => col false (BinaryInput.digit b)))).reverse =
      w.flatMap digit := by
  induction w with
  | nil => rfl
  | cons b w h =>
    rw [List.reverse_cons,List.map_append,store,List.flatMap_append,List.reverse_append,
      List.flatMap_cons]
    unfold store at h
    rw [h]
    cases b <;> rfl

theorem encoded (w x : Bits) :
    (encode w x).reverse = store Post.cells (BinaryInput.tape w x) := by
  have h : (store Post.cells (BinaryInput.tape w x)).reverse = encode w x := by
    let bits (v : Bits) := v.reverse.map (fun b => col false (BinaryInput.digit b))
    change (store Post.cells ([col true .cons,col false .bit1] ++
      (bits x ++ ([col false .cons] ++ bits w)))).reverse = _
    have ap (l r : List Cell) : (store Post.cells (l++r)).reverse =
        (store Post.cells r).reverse ++ (store Post.cells l).reverse := by
      simp [store]
    unfold bits encode
    rw [ap,ap,ap,data_eq,data_eq]
    simp only [List.append_assoc]
    rfl
  rw [← h,List.reverse_reverse]

variable {P : Type} [Inhabited P] [FinStates P] [DecidableEq P]
variable (M : TM P)
variable (dom : ∀ (c : Code) (n : Nat), (TM0.eval M (tapeInput c n)).Dom ↔ (c.eval n).Dom)
variable (output : ∀ (c : Code) (n m : Nat) t,
    m ∈ c.eval n → t ∈ TM0.eval M (tapeInput c n) → Outputs t m)

include dom output in
theorem compileCorrect {f : Bits →. Bits} (c : Code)
    (pg : ∀ w, c.eval (StringCoding.pack w)=(f w).map StringCoding.pack)
    (x y : Bits) :
    OpResult (Post.compile M).net.code 0
      (load (encode (BinaryInput.program c) x).reverse) y ↔ y ∈ f x := by
  rw [encoded,BinaryInput.source_tape,netIff]
  have at0 := (Post.compile M).loaded (tapeInput c (StringCoding.pack x))
  have forward : ∀ z, z ∈ f x →
      Gives ((Post.compile M).init (tapeInput c (StringCoding.pack x))) z := by
    intro z h
    have src : StringCoding.pack z ∈ c.eval (StringCoding.pack x) := by
      rw [pg]
      exact Part.mem_map _ h
    obtain ⟨r,hr⟩ := Part.dom_iff_mem.mp ((dom c _).mpr src.1)
    obtain ⟨v,hv,eq⟩ := (eval_tape M _ _).mp hr
    subst r
    obtain ⟨u,a,b⟩ := (Post.compile M).atEnd (w:=v) at0 hv
    exact a.gives (Post.report M (v:=v) b (output c _ _ _ src hr))
  refine ⟨fun g => ?_,forward y⟩
  obtain ⟨i,h⟩ := stop g
  obtain ⟨v,hv⟩ := (Post.compile M).reflect (i:=i) at0 h
  have e := (eval_tape M (tapeInput c (StringCoding.pack x)) (view v).right₀).mpr ⟨v,hv,rfl⟩
  have k := (dom c _).mp e.1
  rw [pg] at k
  obtain ⟨z,hz⟩ := Part.dom_iff_mem.mp (show (f x).Dom from k)
  exact unique (forward z hz) g ▸ hz

set_option linter.style.haveILetI false in
theorem universal :
    ∃ p : List Ins, ∀ f : Bits →. Bits, Partrec f → ∃ w : Bits,
      ∀ x y, OpResult p 0 (load (encode w x).reverse) y ↔ y ∈ f x := by
  obtain ⟨A,fa,da,q,m,dom,out⟩ := FiniteUniversalPost.finite_universal
  letI := fa
  letI := da
  letI : Inhabited A := ⟨q⟩
  refine ⟨(Post.compile m).net.code,fun f hf => ?_⟩
  obtain ⟨c,pg⟩ := StringCoding.program hf
  exact ⟨BinaryInput.program c,compileCorrect m dom out c pg⟩

end DepthS.Interpreter.SpineGuest
