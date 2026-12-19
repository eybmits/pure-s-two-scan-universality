import DepthWindow
import HeadOrder

/-! A symbolic execution for ordinary leftmost-outermost reduction.
The parameters hide arbitrary normal components. No contraction in the
head computation needs to inspect their syntax. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
open TwoScans.Automata
namespace Head
open Live.HeadOrder (run)
local notation "lo" => Live.HeadOrder.contract


abbrev Val := Fin 7 → Term

inductive Expr
  | atomS
  | var (i : Fin 7)
  | ap (l r : Expr)

open Expr
local infixl:70 " ◇ " => Expr.ap

def ev (σ : Val) : Expr → Term
  | atomS => s
  | var i => σ i
  | ap l r => ev σ l ⋄ ev σ r

def Valid (σ : Val) : Prop := ∀ i, Plain (σ i) ∧ σ i ≠ s

def Good (x : Expr) : Prop :=
  ∀ σ, Valid σ → text (ev σ x) = [] ∧ pick (ev σ x) = none ∧ ev σ x ≠ s

def Fixed (x : Expr) : Prop := Good x ∧ ∀ σ, Valid σ → nf (ev σ x) = true

variable {l r a b c x y z u v t : Expr}

def par (l r : Expr) := atomS ◇ l ◇ r
def slow (x : Expr) := par atomS x
def send (x : Expr) := par (atomS ◇ atomS) (atomS ◇ x)
def red (a b c : Expr) := par a b ◇ c

theorem Good.ap (hl : Good l) (hr : Good r) : Good (l ◇ r) := by
  intro σ h
  obtain ⟨hl,pl,_⟩ := hl σ h
  obtain ⟨hr,_,n⟩ := hr σ h
  refine ⟨by simp [text,ev,hl,hr,pl],?_,by simp [ev]⟩
  rw [ev]
  cases e : ev σ r with
  | s => contradiction
  | app => simp [pick,badgeOf]

theorem Good.unary (hx : Good x) : Good (atomS ◇ x) := by
  intro σ h
  exact ⟨by simp [text,ev,pick,(hx σ h).1],rfl,by simp [ev]⟩

theorem ss : Good (atomS ◇ atomS) := by intro σ _; exact ⟨rfl,rfl,by simp [ev]⟩
theorem Good.delay (h : Good x) : Good (slow x) := ss.ap h
theorem Good.pair (a : Good x) (b : Good y) : Good (par x y) := a.unary.ap b
theorem Good.trigger (a : Good x) (b : Good y) (c : Good z) : Good (red x y z) :=
  (a.pair b).ap c
theorem Good.box (h : Good x) : Good (send x) := ss.pair h.unary

theorem Fixed.var (i : Fin 7) : Fixed (.var i) := by
  refine ⟨?_,fun σ h => (h i).1.normal⟩
  intro σ h
  obtain ⟨hp,ne⟩ := h i
  exact ⟨by rw [ev,text_eq,(clean (scan_nf hp.normal)).1]; rfl,
    by simp [pick,ev,hp.noBadge],ne⟩

theorem Fixed.delay (h : Fixed x) : Fixed (slow x) :=
  ⟨h.1.delay,fun σ k => by simp [slow,par,ev,nf,h.2 σ k]⟩

theorem Fixed.pair (hl : Fixed l) (hr : Fixed r) : Fixed (par l r) :=
  ⟨hl.1.pair hr.1,fun σ k => by simp [par,ev,hl.2 σ k,hr.2 σ k]⟩

theorem Fixed.box (h : Fixed x) : Fixed (send x) :=
  ⟨h.1.box,fun σ k => by simp [send,par,ev,nf,root,h.2 σ k]⟩

/-- Only head contractions. Left lifting is safe because the head already
has three arguments. The holes are never inspected. -/
inductive HeadStep : Expr → Expr → Prop
  | root (a b c : Expr) : HeadStep (red a b c) (a ◇ c ◇ (b ◇ c))
  | left {l r : Expr} (x : Expr) : HeadStep l r → HeadStep (l ◇ x) (r ◇ x)

theorem HeadStep.long (h : HeadStep t u) : ∃ a b c d, t = a ◇ b ◇ c ◇ d := by
  induction h with
  | root => exact ⟨_,_,_,_,rfl⟩
  | left _ _ ih =>
    obtain ⟨a,b,c,d,rfl⟩ := ih
    exact ⟨_,_,_,_,rfl⟩

theorem HeadStep.step (h : HeadStep t u) (σ : Val) : lo (ev σ t) = some (ev σ u) := by
  induction h with
  | root => rfl
  | left x p ih =>
    obtain ⟨a,b,c,d,rfl⟩ := p.long
    rw [ev,Live.HeadOrder.contract,ih]
    rfl

def tailField (j : Bool) := var (if j then 1 else 2)
def firstPort (j : Bool) := var (if j then 3 else 4)
def lastPort (j : Bool) := var (if j then 5 else 6)
def both (j : Bool) := par (slow (firstPort j)) (slow (lastPort j))
def header (j : Bool) := par (slow (var 0)) (both j)
def base (j : Bool) := par (header j) (tailField j)
def H := par (base false) (send (base true))
def Q := par (base true) H

theorem ports (j : Bool) : Fixed (both j) :=
  (Fixed.var _).delay.pair (Fixed.var _).delay
theorem front (j : Bool) : Fixed (header j) :=
  (Fixed.var 0).delay.pair (ports j)
theorem block (j : Bool) : Fixed (base j) := (front j).pair (Fixed.var _)
theorem hFixed : Fixed H := (block false).pair (block true).box
theorem qFixed : Fixed Q := (block true).pair hFixed

inductive Hot : Expr → Prop
  | q : Hot Q
  | two (j : Bool) {x : Expr} : Hot x → Hot (both j ◇ x)
  | one (j : Bool) {x : Expr} : Hot x → Hot (slow (lastPort j) ◇ x)

theorem Hot.good (h : Hot x) : Good x := by
  induction h with
  | q => exact qFixed.1
  | two j _ ih => exact (ports j).1.ap ih
  | one j _ ih => exact (Fixed.var _).1.delay.ap ih

/-- The first and third items of a head spine drive a closed recurrence.
The second item and the whole remaining suffix are passive. -/
inductive Spine : Expr → Prop
  | core {x y z : Expr} : Hot x → Good y → Hot z → Spine (red x y z)
  | more {t x : Expr} : Spine t → Good x → Spine (t ◇ x)
  | prior {t u : Expr} : Good t → HeadStep t u → Spine u → Spine t

theorem Spine.good (h : Spine t) : Good t := by
  induction h with
  | core x y z => exact x.good.trigger y z.good
  | more _ x ih => exact ih.ap x
  | prior k _ _ _ => exact k


theorem relay (ha : Good a) (hx : Hot x) (hz : Hot z) : Spine (red atomS a x ◇ z) :=
  .prior ((ha.delay.ap hx.good).ap hz.good) (.left _ (.root ..))
    (.core hx (ha.ap hx.good) hz)

theorem portLoop (ha : Good a) (hx : Hot x) (hy : Hot (b ◇ x)) :
    Spine (red (slow a) b x) := by
  have hb : Good b := by
    cases hy with
    | q => exact (block true).1.unary
    | two j => exact (ports j).1
    | one j => exact (Fixed.var _).1.delay
  exact .prior (ha.delay.trigger hb hx.good) (.root ..) (relay ha hx hy)

theorem beginBlock (j : Bool) (hy : Good y) (hz : Hot z) : Spine (red (base j) y z) :=
  .prior ((block j).1.trigger hy hz.good) (.root ..)
   (.more
     (.prior ((front j).1.trigger (Fixed.var _).1 hz.good) (.root ..)
       (.more (portLoop (Fixed.var 0).1 hz (.two j hz)) ((Fixed.var _).1.ap hz.good)))
     (hy.ap hz.good))

theorem Spine.advance (h : Spine t) : ∃ v, HeadStep t v ∧ Spine v := by
  induction h with
  | prior _ p s _ => exact ⟨_,p,s⟩
  | more _ hx ih =>
    obtain ⟨w,p,s⟩ := ih
    exact ⟨_,.left _ p,.more s hx⟩
  | @core x y z hx hy hz =>
    refine ⟨_,.root ..,?_⟩
    cases hx with
    | q => exact .more (beginBlock true hFixed.1 hz) (hy.ap hz.good)
    | two j ha =>
      exact .more (.more (portLoop (Fixed.var _).1 ha (.one j ha)) hz.good) (hy.ap hz.good)
    | one j ha =>
      exact .more (relay (Fixed.var _).1 ha hz) (hy.ap hz.good)

end Head
end DepthS
