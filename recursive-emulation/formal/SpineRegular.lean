import SpineObserver
import SpineSignals
import SpineGuest

/-! Regular detectors of single trees have a regular eventual-hit language on
these very inputs, including the actual boundary used by the signal stream.
The Boolean flag also covers the term one contraction earlier. -/
namespace SpineRegular
open TwoScans TwoScans.Automata SpineSignals SpineOrbit Live.HeadOrder

def before (data : List Bool) :=
  Term.app SpineSignals.seed.y (SpineSignals.seed.chain (stage data 0))

def start (early : Bool) (data : List Bool) :=
  if early then before data else input data

def eventual (early : Bool) (P : Term → Prop) (w x : List Bool) :=
  ∃ i, P (run (start early (DepthS.Interpreter.SpineGuest.encode w x)) i)

def Recognizable (P : List Bool → Prop) :=
  ∃ (R : Type) (_ : Fintype R) (step : Bool → R → R) (base : R) (finish : R → Bool),
    ∀ x : List Bool, P x ↔ finish (x.foldr step base)=true

variable {Q : Type} [Fintype Q] [DecidableEq Q] (A : Reader Q) (accept : Q → Bool)

def prepend (b : Bool) (p : State Q) : State Q :=
  let t := tag (.bit b)
  (A.op (A.read (D t)) p.1, fun q => combine (A.long (A.read t) p.1 q) (p.2.1 q), id)

def empty : State Q := A.encode SpineSignals.seed .base id

theorem folded (data : List Bool) :
    data.foldr (prepend A) (empty A) = A.encode SpineSignals.seed (stage data 0) id := by
  induction data with
  | nil => rfl
  | cons b data ih => rw [List.foldr_cons,ih]; rfl

def acceptAt (early : Bool) (p : State Q) : Bool :=
  if early then accept (A.op (A.read SpineSignals.seed.y) p.1) ||
    A.detects SpineSignals.seed accept p
  else A.detects SpineSignals.seed accept p

theorem detects (early : Bool) (data : List Bool) :
    (∃ i, accept (A.read (run (start early data) i)) = true) ↔
      acceptAt A accept early (data.foldr (prepend A) (empty A)) = true := by
  rw [folded]
  cases early
  · exact A.boundary SpineSignals.seed accept (stage data 0)
  · exact A.seed SpineSignals.seed accept (stage data 0)

def step (b : Bool) (p : State Q) := (DepthS.Interpreter.SpineGuest.digit b).foldr (prepend A) p
def base : State Q := DepthS.Interpreter.SpineGuest.ending.foldr (prepend A) (empty A)
def finish (early : Bool) (w : List Bool) (p : State Q) :=
  acceptAt A accept early ((w.flatMap DepthS.Interpreter.SpineGuest.digit ++ DepthS.Interpreter.SpineGuest.separator).foldr (prepend A) p)

theorem encoded (x : List Bool) (p : State Q) :
    (x.flatMap DepthS.Interpreter.SpineGuest.digit).foldr (prepend A) p = x.foldr (step A) p := by
  induction x with
  | nil => rfl
  | cons b x ih => rw [List.flatMap_cons,List.foldr_append,ih]; rfl

theorem fixed (early : Bool) (w x : List Bool) :
    (∃ i, accept (A.read (run (start early (DepthS.Interpreter.SpineGuest.encode w x)) i)) = true) ↔
    finish A accept early w (x.foldr (step A) (base A)) = true := by
  rw [detects,DepthS.Interpreter.SpineGuest.encode,List.foldr_append,List.foldr_append,encoded]
  rfl

/-- A finite right-fold recognizer on the variable word alone. -/
theorem regular (early : Bool) {P : Term → Prop} (hp : Regular P) (w : List Bool) :
    Recognizable (eventual early P w) := by
  classical
  obtain ⟨R,states,B,f,h⟩ := hp
  let : Fintype R := Fintype.ofList states.enum states.covers
  let A : Reader R := ⟨B.leaf,B.fork⟩
  have eq (t) : A.read t = B.run t := by
    induction t with
    | s => rfl
    | app a b ha hb => rw [Reader.read,ha,hb]; rfl
  refine ⟨State R,inferInstance,step A,base A,finish A f early w,?_⟩
  intro x
  rw [← fixed]
  simp only [eq,h,eventual]

theorem primitive {L : List Bool → Prop} (h : Recognizable L) : PrimrecPred L := by
  classical
  obtain ⟨R,fin,g,b,f,e⟩ := h
  let : Fintype R := fin
  let : Primcodable R := Primcodable.ofEquiv _ (Fintype.equivFin R)
  have st : Primrec₂ (fun (_ : List Bool) (a : Bool × R) => g a.1 a.2) :=
    ((Primrec.dom_finite fun a : Bool × R => g a.1 a.2).comp Primrec.snd).to₂
  have wr : Primrec (fun x : List Bool => x.foldr g b) :=
    Primrec.list_foldr Primrec.id (Primrec.const b) st
  exact (Primrec.eq.comp ((Primrec.dom_finite f).comp wr) (Primrec.const true)).of_eq
    (fun x => (e x).symm)

abbrev Program := Nat.Partrec.Code
def data (c : Program) := (List.range (Encodable.encode c)).map fun _ => false
def decode (w : List Bool) := (Encodable.decode (α:=Program) w.length).getD default

theorem data_pr : Primrec data :=
  Primrec.list_map (Primrec.list_range.comp Primrec.encode) (Primrec.const false).to₂

theorem decode_pr : Primrec decode :=
  Primrec.option_getD.comp (Primrec.decode.comp Primrec.list_length) (Primrec.const default)

theorem cancel (c : Program) : decode (data c) = c := by simp [data,decode]

/-- Every fixed regular detector misses the halting language, for every
fixed program prefix, including on the actual signal-producing seed. -/
theorem separation (early : Bool) (P : Term → Prop) (hp : Regular P) (w : List Bool) :
    ¬ (∀ c : Program, eventual early P w (data c) ↔ (c.eval 0).Dom) := by
  intro h
  have k := (primitive (regular early hp w)).comp data_pr
  exact ComputablePred.halting_problem 0 (k.of_eq h).computablePred

def challenge : List Bool →. List Bool :=
  fun x => Part.assert ((decode x).eval 0).Dom fun _ => Part.some []

theorem challenge_pr : Partrec challenge := by
  have hr : REPred (fun x => ((decode x).eval 0).Dom) :=
    Partrec.comp (ComputablePred.halting_problem_re 0) decode_pr.to_comp
  unfold REPred at hr
  apply (hr.map (Computable.const ([]:List Bool)).to₂).of_eq
  intro x
  exact Part.ext (by intro y; simp [challenge,Part.mem_map_iff,Part.mem_assert_iff])

theorem challenge_dom (c : Program) : (challenge (data c)).Dom ↔ (c.eval 0).Dom := by
  rw [challenge,cancel]
  exact ⟨fun h => h.choose,fun r => ⟨r,trivial⟩⟩

end SpineRegular
