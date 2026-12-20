import StandardSpec
import Mathlib.Data.Fintype.Prod
import Mathlib.Computability.Primrec.List

/-! No assumption on how the reader was obtained. A compiler with constant
bit blocks and any specified reader can only implement partial recursive
functions, even assuming just the parallel-innermost graph equation. -/
namespace StandardS
open Term
namespace Executable
variable {A : Type} (z : A) (f : A → A → A)

def push (b : Bool) (xs : List A) : List A :=
  bif b then f (xs.getD 0 z) (xs.getD 1 z) :: xs.tail.tail else z :: xs

theorem fold {tag : Term → A} (hz : tag s = z) (hf : ∀ l r, tag (app l r) = f (tag l) (tag r))
    (t : Term) (xs : List A) : (code t).foldr (push z f) xs = tag t :: xs := by
  induction t generalizing xs with
  | s => rw [hz]; rfl
  | app l r ih jh => rw [code,List.foldr_cons,List.foldr_append,jh,ih,hf]; rfl

def parse (w : Word) : A := (w.foldr (push z f) []).getD 0 z

theorem parsed {tag : Term → A} (hz : tag s = z) (hf : ∀ l r, tag (app l r) = f (tag l) (tag r))
    (t : Term) : parse z f (code t) = tag t := by
  rw [parse,fold z f hz hf]; rfl

open Primrec
theorem parse_pr [Primcodable A] (hf : Primrec₂ f) : Primrec (parse z f) := by
  have hp : Primrec₂ (push z f) :=
    to₂ (Primrec.cond fst
      (list_cons.comp
        (hf.comp ((list_getD z).comp snd (const 0)) ((list_getD z).comp snd (const 1)))
        (list_tail.comp (list_tail.comp snd)))
      (list_cons.comp (const z) snd))
  exact (list_getD z).comp
    (list_foldr Primrec.id (const []) (to₂ (hp.comp (fst.comp snd) (snd.comp snd)))) (const 0)

def join (x y : Word) : Word := true :: (x ++ y)
theorem join_pr : Primrec₂ join :=
  to₂ (list_cons.comp (const true) (list_append.comp fst snd))

/-- The state consists of the original and updated prefix codes, the
normal-form flag, the S spine length capped at three and up to two operands. -/
abbrev State := Word × Word × Bool × Fin 4 × Word × Word

def head : Term → Fin 4 × Word × Word
  | s => (0,[],[])
  | app s x => (1,code x,[])
  | app (app s x) y => (2,code x,code y)
  | _ => (3,[],[])

def tag (t : Term) : State := (code t,code (inner t),normal t,head t)

def above (v : Fin 4 × Word × Word) (r : Word) : Fin 4 × Word × Word :=
  ((if v.1=0 then (1:Fin 4) else if v.1=1 then 2 else 3),
   (bif decide (v.1=0) then r else bif decide (v.1=1) then v.2.1 else []),
   (bif decide (v.1=1) then r else []))

def combine (l r : State) : State :=
  let a := l.2.2.2
  let nf := l.2.2.1 && r.2.2.1
  let old := join l.1 r.1
  let next := bif nf then
    (bif decide (a.1=2) then join (join a.2.1 r.1) (join a.2.2 r.1) else old)
    else join l.2.1 r.2.1
  (old,next,!(decide (a.1=2)) && nf,above a r.1)

theorem combine_tag (l r : Term) : tag (app l r) = combine (tag l) (tag r) := by
  have next : head (app l r) = above (head l) (code r) := by
    match l with
    | s | app s _ | app (app s _) _ | app (app (app _ _) _) _ => rfl
  have cold : (fire l r).isNone = !(decide ((head l).1=2)) := by
    match l with
    | s | app s _ | app (app s _) _ | app (app (app _ _) _) _ => rfl
  have red : code ((fire l r).getD (app l r)) =
      (bif decide ((head l).1=2) then
         join (join (head l).2.1 (code r)) (join (head l).2.2 (code r))
       else join (code l) (code r)) := by
    match l with
    | s | app s _ | app (app s _) _ | app (app (app _ _) _) _ => rfl
  simp only [tag,combine,next,normal.eq_2,cold,Bool.and_assoc]
  rw [inner]
  cases h : normal l && normal r
  · rfl
  · simp only [↓reduceIte,red]
    rfl

theorem above_pr : Primrec₂ above := by
  have a : Primrec (fun n : Fin 4 => decide (n=0)) := dom_finite _
  have b : Primrec (fun n : Fin 4 => decide (n=1)) := dom_finite _
  have c : Primrec (fun n : Fin 4 => if n=0 then (1:Fin 4) else if n=1 then 2 else 3) := dom_finite _
  exact to₂ (pair (c.comp (fst.comp fst)) (pair
    (Primrec.cond (a.comp (fst.comp fst)) snd
      (Primrec.cond (b.comp (fst.comp fst)) (fst.comp (snd.comp fst)) (const [])))
    (Primrec.cond (b.comp (fst.comp fst)) snd (const []))))

theorem combine_pr : Primrec₂ combine := by
  have andB : Primrec₂ (fun x y : Bool => x && y) := dom_finite _
  have b : Primrec (fun n : Fin 4 => decide (n=2)) := dom_finite _
  have nt : Primrec Bool.not := dom_finite _
  have l := @Primrec.fst State State _ _
  have r := @Primrec.snd State State _ _
  have a := snd.comp (snd.comp (snd.comp l))
  have nf := andB.comp (fst.comp (snd.comp (snd.comp l))) (fst.comp (snd.comp (snd.comp r)))
  have old := join_pr.comp (fst.comp l) (fst.comp r)
  have red := b.comp (fst.comp a)
  exact to₂ (pair old (pair
    (Primrec.cond nf
      (Primrec.cond red (join_pr.comp (join_pr.comp (fst.comp (snd.comp a)) (fst.comp r))
        (join_pr.comp (snd.comp (snd.comp a)) (fst.comp r))) old)
      (join_pr.comp (fst.comp (snd.comp l)) (fst.comp (snd.comp r))))
    (pair (andB.comp (nt.comp red) nf) (above_pr.comp a (fst.comp r)))))

def update (w : Word) := (parse (tag s) combine w).2.1
theorem update_pr : Primrec update := fst.comp (snd.comp (parse_pr _ _ combine_pr))
theorem update_code (t : Term) : update (code t) = code (inner t) := by
  rw [update,parsed _ _ (tag:=tag) rfl combine_tag]; rfl


variable {q i : Nat} (m : Reader q i)

abbrev Bank (q i : Nat) := Fin q × (Fin i → Option Word)
def mark (t : Term) : Bank q i := (m.label.run t,m.visit t)

def follow (c : Cmd i) (l r : Bank q i) : Option Word :=
  match c with
  | .fail => none
  | .stop => some []
  | .move false k b => (l.2 k).map (b.toList ++ ·)
  | .move true k b => (r.2 k).map (b.toList ++ ·)

def link (l r : Bank q i) : Bank q i :=
  let v := m.label.fork l.1 r.1
  (v,fun j => follow (m.table j v) l r)

theorem link_mark (l r : Term) : mark m (app l r) = link m (mark m l) (mark m r) := by
  refine Prod.ext rfl (funext fun j => ?_)
  rw [mark,mark,mark,link]
  simp only [Reader.visit,Test.run,follow]
  cases m.table j _ with
  | move d => cases d <;> rfl
  | _ => rfl

theorem follow_pr (c : Cmd i) : Primrec₂ (follow (q:=q) c) := by
  cases c with
  | fail | stop => exact to₂ (const _)
  | move d k b =>
    cases d
    · exact to₂ (option_map (fin_app.comp (snd.comp fst) (const k))
        (to₂ (list_append.comp (const b.toList) snd)))
    · exact to₂ (option_map (fin_app.comp (snd.comp snd) (const k))
        (to₂ (list_append.comp (const b.toList) snd)))

theorem link_pr : Primrec₂ (link m) := by
  have fork : Primrec₂ m.label.fork := dom_finite _
  have g : Primrec (fun x : Bank q i × Bank q i => m.label.fork x.1.1 x.2.1) :=
    fork.comp (fst.comp fst) (fst.comp snd)
  have bank : Primrec (fun x : Bank q i × Bank q i => fun j =>
      follow (m.table j (m.label.fork x.1.1 x.2.1)) x.1 x.2) := by
    apply fin_curry.mpr
    have h (j : Fin i) : Primrec (fun x : Bank q i × Bank q i =>
        follow (m.table j (m.label.fork x.1.1 x.2.1)) x.1 x.2) := by
      have lookup : Primrec₂ (fun v (x : Bank q i × Bank q i) =>
          follow (m.table j v) x.1 x.2) := fin_curry₁.mpr (fun _ => follow_pr _)
      exact lookup.comp g Primrec.id
    exact (fin_curry₁.mpr h).comp snd fst
  exact to₂ (pair g bank)

def report (w : Word) : Option Word :=
  ((parse (mark m s) (link m) w).2 m.start).map List.reverse

theorem report_pr : Primrec (report m) :=
  (option_map₁ list_reverse).comp
    (fin_app.comp (snd.comp (parse_pr _ _ (link_pr m))) (const m.start))

theorem report_code (t : Term) : report m (code t) = m.read t := by
  rw [report,parsed _ _ (tag:=mark m) rfl (link_mark m)]; rfl

theorem rounds (n : Nat) (t : Term) : update^[n] (code t) = code (inner^[n] t) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,update_code,Function.iterate_succ_apply']

theorem converse {f : Word →. Word} {enc : Word → Word} (h : Primrec enc)
    (ok : ∀ x, ∃ t, code t = enc x ∧ Graph m.read t (f x)) : Partrec f := by
  let look (x : Word) (n : Nat) := report m (update^[n] (enc x))
  have pr : Primrec₂ look :=
    to₂ ((report_pr m).comp (nat_iterate snd (h.comp fst) (to₂ (update_pr.comp snd))))
  refine (Partrec.rfindOpt pr.to_comp).of_eq ?_
  intro x
  obtain ⟨t,raw,graph⟩ := ok x
  have eq (n : Nat) : look x n = m.read (inner^[n] t) := by
    rw [show look x n = report m (update^[n] (enc x)) from rfl,←raw,rounds,report_code]
  have sound {y} (h : y ∈ Nat.rfindOpt (look x)) : y ∈ f x := by
    obtain ⟨n,k⟩ := Nat.rfindOpt_spec h
    exact (graph y).mp ⟨n,(eq n).symm.trans k⟩
  apply Part.ext
  intro y
  refine ⟨sound,fun hy => ?_⟩
  obtain ⟨n,e⟩ := (graph y).mpr hy
  have dom : (Nat.rfindOpt (look x)).Dom :=
    Nat.rfindOpt_dom.mpr ⟨n,y,(eq n).trans e⟩
  obtain ⟨w,hw⟩ := Part.dom_iff_mem.mp dom
  rwa [←Part.mem_unique (sound hw) hy]

theorem blocks (a b : Word) (d : Bool → Word) :
    Primrec (fun x : Word => a ++ x.flatMap d ++ b) := by
  have hd : Primrec d := dom_finite _
  exact list_append.comp (list_append.comp (const a)
    (list_flatMap Primrec.id (to₂ (hd.comp snd)))) (const b)

end Executable
end StandardS
