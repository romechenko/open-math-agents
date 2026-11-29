import Mathlib

namespace OMA.S_mo_154562

private def IsMassFunction {V : Type} [Fintype V] (p : V → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1

private def sumMass {n : ℕ} (p q : (Fin n → Fin 2) → ℝ) (z : Fin n → Fin 3) : ℝ :=
  ∑ ab ∈ Finset.univ.filter (fun ab : (Fin n → Fin 2) × (Fin n → Fin 2) =>
    ∀ i, (ab.1 i).val + (ab.2 i).val = (z i).val), p ab.1 * q ab.2

/-- MathOverflow 154562. For `0 < α < 1`, taking the logarithm of the
power sum and dividing by `1 - α` gives the stated Rényi entropy bound.
The output coordinates use integer addition of the two binary symbols. -/
theorem main :
    ∀ (n : ℕ) (α : ℝ), 0 < α → α < 1 →
      ∀ p q : (Fin n → Fin 2) → ℝ, IsMassFunction p → IsMassFunction q →
        (∑ z : Fin n → Fin 3, sumMass p q z ^ α) ≤
          (((1 / 4 : ℝ) ^ α) + ((1 / 2 : ℝ) ^ α) + ((1 / 4 : ℝ) ^ α)) ^ n := by
  sorry

end OMA.S_mo_154562
