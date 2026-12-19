import DepthWord

/-! Sliding windows on ordinary prefix notation. No parse stack or
knowledge of subtree boundaries is needed by this reader. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Automata
open Live.Stream (Token)
open Shield.Universal (code code_prefix)

abbrev Word := List Bool

def mark (a : Token) : Word := true :: code (badge (glyph a))

def tokens : List Token := [.start,.go,.bit false,.bit true,.stop,.bad]

theorem covers (a : Token) : a ∈ tokens := by
  cases a with
  | bit b => cases b <;> decide
  | _ => decide

theorem lengths (a : Token) : 10 ≤ (mark a).length ∧ (mark a).length ≤ 20 := by
  cases a with
  | bit b => cases b <;> decide
  | _ => decide

def window (w : Word) : Option Token := tokens.find? (fun a => decide (mark a <+: w))

def slide : Word → List Token
  | [] => []
  | b :: w => (window (b::w)).toList ++ slide w

theorem mark_unique {a b : Token} {w : Word} (h : mark a <+: w) (g : mark b <+: w) : a=b := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,g⟩ := g
  have eq := (code_prefix (a:=badge (glyph a)) (b:=badge (glyph b)) (p:=p) (q:=q)
    (List.cons.inj (h.trans g.symm)).2).1
  exact Option.some.inj (((pick_iff (a:=a)).mpr rfl).symm.trans (pick_iff.mpr eq))

theorem window_iff {a : Token} {w : Word} : window w=some a ↔ mark a <+: w := by
  constructor
  · intro h
    have q := List.find?_some h
    exact of_decide_eq_true q
  · intro h
    cases t : window w with
    | none =>
      exact False.elim ((List.find?_eq_none.mp t a (covers a)) (decide_eq_true h))
    | some b =>
      have q := List.find?_some t
      exact congrArg some (mark_unique (a:=b) (w:=w) (of_decide_eq_true q) h)

theorem read_left (l : Term) (w : Word) :
    window (true :: (code l ++ w)) = pick l := by
  apply Option.ext
  intro a
  rw [window_iff,pick_iff]
  constructor
  · rintro ⟨v,h⟩
    exact (code_prefix (p:=v) (q:=w) (List.cons.inj h).2).1.symm
  · rintro rfl
    exact ⟨w,rfl⟩

theorem no_leaf (w : Word) : window (false::w)=none := by
  apply Option.ext
  intro a
  rw [window_iff]
  simp [mark,List.cons_prefix_cons]

theorem slide_append (t : Term) (w : Word) :
    slide (code t ++ w) = text t ++ slide w := by
  induction t generalizing w with
  | s => simp [code,slide,no_leaf,text]
  | app l r ih jh =>
    simp only [code,List.cons_append,List.append_assoc,slide,read_left,ih,jh,text]

theorem slide_code (t : Term) : slide (code t)=text t := by
  simpa [slide] using slide_append t []

theorem slide_iff (a : Token) (w : Word) : a ∈ slide w ↔ mark a <:+: w := by
  induction w with
  | nil => simp [slide,mark]
  | cons b w ih =>
    simp only [slide,List.mem_append,Option.mem_toList,window_iff,ih,List.infix_cons_iff]

def beacon : Word := [true,true,true,false,true,false,true,false,false,false]

/-- Search for the ten consecutive bits 1110101000 at any offset. -/
theorem literal (t : Term) : beacon <:+: code t ↔ alarm t := by
  rw [alarm_iff,←slide_code,slide_iff]; rfl

end DepthS
