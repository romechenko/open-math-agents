import Mathlib

open Filter MeasureTheory

namespace OMA.S_mo_180218

private noncomputable def rotationLogSum (θ φ : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    Real.log ‖Complex.exp ((2 * Real.pi * ((k : ℝ) * θ + φ) : ℝ) * Complex.I) - 1‖

/-- MathOverflow 180218. The limit superior is taken in the extended reals
and asserted to be a finite positive real for almost every pair of parameters.
The logarithm's zero arguments occur only on a null set of pairs. -/
theorem main :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Set.Ico 0 1 ×ˢ Set.Ico 0 1)),
      ∃ c : ℝ, 0 < c ∧
        limsup (fun n : ℕ => (↑(rotationLogSum p.1 p.2 n / Real.log n) : EReal)) atTop =
          (c : EReal) := by
  sorry

end OMA.S_mo_180218
