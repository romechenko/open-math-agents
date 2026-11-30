import Mathlib

/-!
# Ends of a family of lamplighter Schreier graphs

Source: https://mathoverflow.net/questions/512887

This states all three cases for the subgroups that allow arbitrary
lamp changes outside a chosen set of sites I. In the quotient graph,
a vertex records the lamps in I and the current position. A step
moves to a neighboring integer or flips a lamp at the current site.
The case bounded below follows by reflection of the case bounded above.
-/

namespace OMA.S_mo_512887

abbrev Vertex (I : Set ℤ) := (I →₀ ZMod 2) × ℤ

noncomputable def lampGraph (I : Set ℤ) : SimpleGraph (Vertex I) :=
  SimpleGraph.fromRel fun x y =>
    (x.1 = y.1 ∧ x.2 + 1 = y.2) ∨
    (x.2 = y.2 ∧ ∃ i : I, i.val = x.2 ∧ y.1 = x.1 + Finsupp.single i 1)

theorem main :
    ∀ I : Set ℤ,
      (I.Finite → Cardinal.mk (lampGraph I).end = (2 ^ (I.ncard + 1) : ℕ)) ∧
      (I.Infinite → (BddAbove I ∨ BddBelow I) →
        Cardinal.mk (lampGraph I).end = Cardinal.aleph0) ∧
      (¬ BddAbove I → ¬ BddBelow I → Cardinal.mk (lampGraph I).end = 1) := by
  sorry

end OMA.S_mo_512887
