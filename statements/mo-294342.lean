import Mathlib

/-!
# A constant-width body with finitely many stable and unstable equilibria

Source: https://mathoverflow.net/questions/294342

For the homogeneous body interpretation, the radial distance is
measured from the volume centroid. Its boundary minima and maxima
are the stable and unstable equilibria, respectively.

The support function 1 + t u₁u₂u₃ is a small odd perturbation of the
unit ball. Its width is 2 and the half-turn symmetries force the
centroid to vanish. This gives an explicit candidate for Q1 with
four equilibria of each kind. The final clause addresses the zero
counts allowed in Q2.
-/

namespace OMA.S_mo_294342

open MeasureTheory

abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable def support (K : Set Space) (u : Space) : ℝ :=
  sSup ((fun x : Space => inner ℝ u x) '' K)

noncomputable def center (K : Set Space) : Space :=
  ((volume K).toReal)⁻¹ • ∫ x in K, x

noncomputable def distanceFromCenter (K : Set Space) (x : Space) : ℝ :=
  dist x (center K)

def stable (K : Set Space) : Set Space :=
  {x ∈ frontier K | IsLocalMinOn (distanceFromCenter K) (frontier K) x}

def unstable (K : Set Space) : Set Space :=
  {x ∈ frontier K | IsLocalMaxOn (distanceFromCenter K) (frontier K) x}

def convexBody (K : Set Space) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

def candidate (t : ℝ) : Set Space :=
  {x : Space | ∀ u : Space, ‖u‖ = 1 →
    inner ℝ u x ≤ 1 + t * (u 0 * u 1 * u 2)}

theorem main :
    (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
      let K := candidate t
      convexBody K ∧ center K = 0 ∧
        (∀ u : Space, ‖u‖ = 1 → support K u = 1 + t * (u 0 * u 1 * u 2)) ∧
        (∀ u : Space, ‖u‖ = 1 → support K u + support K (-u) = 2) ∧
        (stable K).ncard = 4 ∧ (unstable K).ncard = 4) ∧
    (∀ K : Set Space, convexBody K → (stable K).Nonempty ∧ (unstable K).Nonempty) := by
  sorry

end OMA.S_mo_294342
