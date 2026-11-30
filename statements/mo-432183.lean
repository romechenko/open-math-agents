import Mathlib

/-!
# Prescribing the affine rational points of a hyperelliptic curve

Source: https://mathoverflow.net/questions/432183

The question concerns prescribed affine coordinates, as in the source's
example of the involution on pairs. The candidate sets are finite,
closed under the involution, and have a single squared ordinate over
each abscissa. This asks whether those necessary conditions suffice
for an equation of genus at least two.
-/

namespace OMA.S_mo_432183

def compatible (S : Finset (ℚ × ℚ)) : Prop :=
  (∀ x y : ℚ, (x, y) ∈ S → (x, -y) ∈ S) ∧
    (∀ x y z : ℚ, (x, y) ∈ S → (x, z) ∈ S → y ^ 2 = z ^ 2)

theorem main : ∀ (S : Finset (ℚ × ℚ)), compatible S →
    ∃ f : Polynomial ℚ, Squarefree f ∧ 5 ≤ f.natDegree ∧
      ∀ x y : ℚ, y ^ 2 = f.eval x ↔ (x, y) ∈ S := by
  sorry

end OMA.S_mo_432183
