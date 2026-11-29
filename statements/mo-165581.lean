import Mathlib

namespace OMA.S_mo_165581

/-- MathOverflow 165581, as revised to restrict the input integer to
the interval `(X ^ γ, X)`. The constant is absolute, and the threshold
for `X` may depend on the exponents. -/
theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ θ γ : ℝ, 0 < θ → θ < γ → γ < 1 →
        ∃ X₀ : ℝ, 1 < X₀ ∧
          ∀ X : ℝ, X₀ ≤ X → ∀ q : ℕ, X ^ γ < (q : ℝ) → (q : ℝ) < X →
            ∃ k r : ℕ, X ^ θ / Real.log X < (k : ℝ) ∧
              (k : ℝ) < X ^ θ * Real.log X ∧
              Nat.ModEq k q r ∧ (r : ℝ) ≤ C * Real.log X := by
  sorry

end OMA.S_mo_165581
