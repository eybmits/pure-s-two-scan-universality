import DepthEveryPath

/-! The projection to the line is also readable directly from the
unannotated prefix word. This proof never queries a branch address. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
variable {X : Type} {N p q n : Nat} {t u v l r a b : Term}
variable {h : X} {d : Bool} {C D : Cut} {s₀ : Sector X} {M : Protocol N X}
open Sector Cut

def treeEvents (M : Protocol N X) (s : Sector X) : Cut → List Event
  | empty => []
  | node l r =>
    (match s with
    | .root _ => []
    | .arm h d => [M.item h d]) ++
    treeEvents M (.arm (target M s) false) l ++ treeEvents M (.arm (target M s) true) r

theorem events_done (M : Protocol N X) (h d) (ne : C ≠ empty) :
    treeEvents M (.arm h d) C =
      M.item h d :: treeEvents M (.root (M.next h d)) C := by
  cases C with
  | empty => contradiction
  | node => rfl

theorem Align.receipts_exact (z : Align M s₀ C p t) :
    receipts t=treeEvents M s₀ C := by
  induction z with
  | fresh h d => exact (entry_views (M.labNF h d) (M.bodyNF h d) (M.argNF h)).1
  | @done h d t C z ih =>
    have off : nf (M.stamp h d)=false := nf_redex ..
    have on : receipts (M.stamp h d)=[M.item h d] :=
      (badge_views (M.labNF h d) (M.argNF h)).1
    rw [(split_views (eye_off off) _).2.1,on,ih,events_done M h d z.nonempty]
    rfl
  | split a _ ih jh =>
    rw [(split_views (eye_off a.busy) _).2.1,ih,jh]
    rfl
  | silent _ g _ _ => exact (clean g).1
  | left _ g a ih => rw [(split_views (eye_off a.busy) _).2.1,(clean g).1,List.append_nil,ih]
  | right _ e g _ ih => rw [(split_views e _).2.1,(clean g).1,List.nil_append,ih]
  | shift _ _ ih => exact ih

def Protocol.events (M : Protocol N X) (h : X) : List Bool → List Event
  | [] => []
  | b::w => M.item h b :: M.events (M.next h b) w

theorem tree_chain (M : Protocol N X) (h : X) (w : List Bool) :
    treeEvents M (.root h) (chain w) = M.events h w := by
  induction w generalizing h with
  | nil => rfl
  | cons b w ih =>
    cases b
    · rw [chain,treeEvents,events_done _ _ _ (chain_start _),ih]
      simp [treeEvents,Protocol.events,target]
    · rw [chain,treeEvents,events_done _ _ _ (chain_start _),ih]
      simp [treeEvents,Protocol.events,target]

theorem Align.chain_output {w : List Bool} (z : Align M (.root h) (chain w) 0 t) :
    receipts t = M.events h w := by rw [z.receipts_exact,tree_chain]

open Live.Stream (Token)
open Shield.Universal (code)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

namespace Machine₂
variable (m : Machine₂ Q Γ)

def transcript (m : Machine₂ Q Γ) (x : Tape Q Γ) : List Bool → List Token
  | [] => []
  | d::w => m.token x [] d :: m.transcript (Live.tick (m.delta d) m.blank x) w

theorem arm_token (c : Config Q Γ) (d : Bool) :
    symbol (m.compiler.protocol.item c d).1=some (m.token c.tape [] d) := by
  obtain ⟨mark,_,focus,_⟩ := c.rep
  change symbol ((m.component d).table.label c.heap.focus.tag c.heap.opposite.tag)=_
  simp only [Machine.table,component,Desc.tag,mark,token,path,←focus,Desc.top_contents,symbol_glyph]

theorem transcript_exact (c : Config Q Γ) (w) :
    ((m.compiler.protocol.events c w).filterMap (fun x => symbol x.1)) =
      m.transcript c.tape w := by
  induction w generalizing c with
  | nil => rfl
  | cons d w ih =>
    rw [Protocol.events,transcript,List.filterMap_cons,m.arm_token,ih]; rfl

theorem line_output (x : Tape Q Γ) (p : Travel m.slots 0 (m.seed x) t)
    {w} (k : tip m.slots t w) : slide (code t)=m.transcript x w := by
  obtain ⟨v,z⟩ := m.line_state x p
  have eq : w=v := k.unique z.visible_iff
  rw [eq,slide_code,text_eq,z.chain_output,m.transcript_exact]
  rfl

end Machine₂
end Branch
end DepthS
