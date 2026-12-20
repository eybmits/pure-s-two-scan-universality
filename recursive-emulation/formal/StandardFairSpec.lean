import StandardSpec

namespace StandardS
open Term

def atAddress : Term → Word → Option Term
  | t, [] => some t
  | s, _::_ => none
  | app l _, false::p => atAddress l p
  | app _ r, true::p => atAddress r p

/-- No literal innermost redex may stay forever at the same address.
Contractions above the address may also discharge this condition. -/
def AddressFair (g : Nat → Term) : Prop :=
  ∀ i p l r, atAddress (g i) p = some (app l r) →
    normal l = true → normal r = true → fire l r ≠ none →
    ∃ j ≥ i, atAddress (g j) p ≠ some (app l r)

/-- Each sufficiently late snapshot can equally be reached by a reordered
derivation containing at least n complete disjoint rounds. -/
def FairClaim : Prop :=
  ∀ g : Nat → Term, (∀ i, Reach (g i) (g (i+1))) → AddressFair g →
    ∀ n, ∃ i, ∀ j ≥ i, Through n (g 0) (g j)
end StandardS
