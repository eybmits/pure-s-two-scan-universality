import DepthParser

/-! A one-way subsequential transducer for raw output. Its only buffer holds at
most nineteen bits. This is a specification on all words, including malformed ones. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Automata
open Live.Stream (Token)
open Shield.Universal (code)
namespace SerialIO

structure Transducer (I Q : Type) where
  start : Word
  init : Q
  step : Q → I → Q × Word
  finish : Q → Option Word

namespace Transducer
variable {I Q : Type} (T : Transducer I Q)

def fromState (q : Q) : List I → Option Word
  | [] => T.finish q
  | i::is => (fromState (T.step q i).1 is).map ((T.step q i).2 ++ ·)

def run (xs : List I) := (T.fromState T.init xs).map (T.start ++ ·)
end Transducer

inductive Mode where
  | wait | lead | data | done | error

instance : FinStates Mode :=
  ⟨[.wait,.lead,.data,.done,.error],by intro q; cases q <;> simp⟩

def issue : Mode → Option Token → Mode × Word
  | m, none => (m,[])
  | .done,_ => (.done,[])
  | .wait,some .go => (.wait,[])
  | .wait,some .start => (.lead,[])
  | .lead,some (.bit true) => (.data,[])
  | .data,some (.bit b) => (.data,[b])
  | .data,some .stop => (.done,[])
  | _,_ => (.error,[])

def suffix : Mode → List Token → Option Word
  | .wait, ts => (parse ts).map List.reverse
  | .lead, .bit true :: ts => readBits ts
  | .data, ts => readBits ts
  | .done,_ => some []
  | _,_ => none

theorem suffix_cons (m : Mode) (a : Option Token) (ts : List Token) :
    suffix m (a.toList ++ ts) =
      (suffix (issue m a).1 ts).map ((issue m a).2 ++ ·) := by
  cases a with
  | none => simp [issue]
  | some a =>
    cases a with
    | bit b => cases b <;> cases m <;> simp [issue,suffix,parse,readBits]
    | start =>
      cases m with
      | wait =>
        cases ts with
        | nil => rfl
        | cons t ts =>
          cases t with
          | bit b =>
            cases b
            · rfl
            · cases h : readBits ts <;> simp [issue,suffix,parse,h]
          | _ => rfl
      | _ => rfl
    | _ => cases m <;> simp [issue,suffix,parse,readBits,Function.comp_def]

def short : Nat → List Word
  | 0 => [[]]
  | n+1 => [] :: ((short n).map (false :: ·) ++ (short n).map (true :: ·))

theorem short_mem {w : Word} {n} (h : w.length ≤ n) : w ∈ short n := by
  induction n generalizing w with
  | zero => cases w <;> simp_all [short]
  | succ n ih =>
    cases w with
    | nil => simp [short]
    | cons b w =>
      have hw : w ∈ short n := ih (by simpa using h)
      cases b <;> simp [short,hw]

abbrev Buffer := { w : Word // w.length ≤ 19 }

instance : FinStates Buffer := by
  let f (w : Word) : Option Buffer := if h : w.length ≤ 19 then some ⟨w,h⟩ else none
  refine ⟨(short 19).filterMap f,?_⟩
  rintro ⟨w,h⟩
  exact List.mem_filterMap.mpr ⟨w,short_mem h,by simp [f,h]⟩

theorem sufficient (v w : Word) (h : 20 ≤ v.length) : window (v ++ w) = window v := by
  apply Option.ext
  intro a
  rw [window_iff,window_iff,List.prefix_iff_eq_take,List.prefix_iff_eq_take,
    List.take_append_of_le_length ((lengths a).2.trans h)]

def readStep (s : Mode × Buffer) (b : Bool) : (Mode × Buffer) × Word :=
  let v := s.2.val ++ [b]
  if h : v.length ≤ 19 then ((s.1,⟨v,h⟩),[])
  else
    let r := issue s.1 (window v)
    ((r.1,⟨v.tail,by simpa [v] using s.2.property⟩),r.2)

def reader : Transducer Bool (Mode × Buffer) where
  start := []
  init := (.wait,⟨[],by decide⟩)
  step := readStep
  finish s := suffix s.1 (slide s.2.val)

theorem reader_state (m : Mode) (buf : Buffer) (w : Word) :
    reader.fromState (m,buf) w = suffix m (slide (buf.val ++ w)) := by
  induction w generalizing m buf with
  | nil => simp [Transducer.fromState,reader]
  | cons b w ih =>
    rw [Transducer.fromState]
    let v := buf.val ++ [b]
    have eq : buf.val ++ b :: w = v ++ w := by simp [v]
    rw [eq]
    by_cases h : v.length ≤ 19
    · have a : reader.step (m,buf) b = ((m,⟨v,h⟩),[]) := by
        change readStep (m,buf) b = _
        simp [readStep,v] at h ⊢
        simp [h]
      rw [a]
      simp [ih]
    · have tail : v.tail.length ≤ 19 := by simpa [v] using buf.property
      have a : reader.step (m,buf) b =
          (((issue m (window v)).1,⟨v.tail,tail⟩),(issue m (window v)).2) := by
        change readStep (m,buf) b = _
        unfold readStep
        dsimp only
        rw [dite_eq_right h]
      have hd : slide (v ++ w) = (window v).toList ++ slide (v.tail ++ w) := by
        rw [← sufficient v w (by omega)]
        cases e : v with
        | nil => simp [e] at h
        | cons => rfl
      rw [a,hd,suffix_cons]
      simp only [ih]

theorem read_all (w : Word) : reader.run w = (decode w).map List.reverse := by
  change (reader.fromState (.wait,⟨[],by decide⟩) w).map ([] ++ ·) = _
  rw [reader_state]
  simp [suffix,decode,Function.comp_def]

end SerialIO
end DepthS
