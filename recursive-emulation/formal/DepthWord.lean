import DepthExclusive
import StreamTheorem

/-! Six local shapes suffice to read output from the entire term. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
open TwoScans.Automata
open Live.Stream (Token)
open Shield.Universal (code code_prefix)

def glyph : Token → Term
  | .stop => s
  | .go => s ⋄ s
  | .bit false => s ⋄ (s ⋄ s)
  | .bit true => s ⋄ (s ⋄ (s ⋄ s))
  | .start => s ⋄ (s ⋄ (s ⋄ (s ⋄ s)))
  | .bad => s ⋄ (s ⋄ (s ⋄ (s ⋄ (s ⋄ s))))

def symbol : Term → Option Token
  | s => some .stop
  | app s s => some .go
  | app s (app s s) => some (.bit false)
  | app s (app s (app s s)) => some (.bit true)
  | app s (app s (app s (app s s))) => some .start
  | app s (app s (app s (app s (app s s)))) => some .bad
  | _ => none

@[simp] theorem normal_glyph (a : Token) : nf (glyph a)=true := by
  cases a with
  | bit b => cases b <;> rfl
  | _ => rfl

@[simp] theorem symbol_glyph (a : Token) : symbol (glyph a)=some a := by
  cases a with
  | bit b => cases b <;> rfl
  | _ => rfl

theorem symbol_iff {z : Term} {a : Token} : symbol z=some a ↔ z=glyph a := by
  constructor
  · intro h
    unfold symbol at h
    split at h <;> cases h <;> rfl
  · rintro rfl; exact symbol_glyph _

def pick (l : Term) := (badgeOf l).bind symbol

theorem badgeOf_iff {l z : Term} : badgeOf l=some z ↔ l=badge z := by
  constructor
  · intro h
    unfold badgeOf at h
    split at h <;> cases h
    rfl
  · rintro rfl; rfl

theorem pick_iff {l : Term} {a : Token} : pick l=some a ↔ l=badge (glyph a) := by
  simp [pick,Option.bind_eq_some_iff,badgeOf_iff,symbol_iff]

def text : Term → List Token
  | s => []
  | app l r => (pick l).toList ++ text l ++ text r

theorem local_read (l r : Term) :
    (if (badgeOf l).isSome then event l r else []).filterMap (fun x => symbol x.1) =
    (pick l).toList := by
  unfold pick
  cases h : badgeOf l with
  | none => rfl
  | some z =>
    have e := badgeOf_iff.mp h
    subst l
    cases t : symbol z with
    | none =>
      by_cases n : nf z=true <;> simp [event,eye,n,t]
    | some a =>
      have f := symbol_iff.mp t
      subst z
      simp [event,eye]

theorem text_eq (t : Term) : text t = (receipts t).filterMap (fun e => symbol e.1) := by
  induction t with
  | s => rfl
  | app l r ih jh =>
    simp only [text,receipts,List.filterMap_append,local_read,ih,jh]
    cases h : pick l with
    | none => simp
    | some a =>
      have n : nf l=true := by rw [pick_iff.mp h]; simp
      simp [(clean (scan_nf n)).1]

def alarm (t : Term) := ∃ x, Occ (badge s ⋄ x) t

theorem contains {a : Token} {t : Term} :
    a ∈ text t ↔ ∃ x, Occ (badge (glyph a) ⋄ x) t := by
  constructor
  · induction t with
    | s => simp [text]
    | app l r ih jh =>
      simp only [text,List.mem_append,Option.mem_toList,pick_iff]
      rintro ((h|h)|h)
      · subst l; exact ⟨r,.here⟩
      · obtain ⟨x,k⟩ := ih h
        exact ⟨x,.left k⟩
      · obtain ⟨x,k⟩ := jh h
        exact ⟨x,.right k⟩
  · rintro ⟨x,h⟩
    induction h with
    | here => simp [text,pick_iff]
    | left _ ih => simp [text,ih]
    | right _ ih => simp [text,ih]

theorem alarm_iff (t) : alarm t ↔ Token.stop ∈ text t := (contains (a:=.stop) (t:=t)).symm

theorem regular_alarm : Regular alarm := by
  have any : Regular (fun _ => True) :=
    ⟨Unit,inferInstance,⟨(),fun _ _ => ()⟩,fun _ => true,fun _ => iff_of_true rfl trivial⟩
  obtain ⟨Q,i,f,p,h⟩ := regular_somewhere (regular_app (regular_exact (badge s)) any)
  refine ⟨Q,i,f,p,fun t => ?_⟩
  rw [h]
  constructor
  · rintro ⟨u,o,l,r,rfl,rfl,_⟩
    exact ⟨r,o⟩
  · rintro ⟨r,o⟩
    exact ⟨_,o,_,r,rfl,rfl,trivial⟩

end DepthS
