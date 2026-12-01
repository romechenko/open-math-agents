import OMAStatements.S_mo_347351

open MeasureTheory Set OMA.S_mo_347351

namespace OMA.R_mo_347351_R1

/-- The Dirac, antipodal, tetrahedral and octahedral cases. -/
def H1 : Prop :=
  ∀ m : ℕ, m ≤ 3 → ∀ (f : ℝ → ℝ), ContinuousOn f (Icc (-1) 1) →
    (∀ k ≤ m, DifferentiableOn ℝ (iteratedDeriv k f) (Ioo (-1) 1)) →
    (∀ k ≤ m, ∀ t ∈ Ioo (-1) 1, 0 ≤ iteratedDeriv k f t) →
    (∀ t ∈ Ioo (-1) 1, iteratedDeriv (m + 1) f t < 0) →
    ∀ (μ : Measure Sphere), IsProbabilityMeasure μ →
      (∀ ν : Measure Sphere, IsProbabilityMeasure ν → energy f μ ≤ energy f ν) →
      ∃ s : Finset Sphere, μ ((s : Set Sphere)ᶜ) = 0

/-- The first order outside the four low-order cases. -/
def H2 : Prop :=
  ∀ (f : ℝ → ℝ), ContinuousOn f (Icc (-1) 1) →
    (∀ k ≤ 4, DifferentiableOn ℝ (iteratedDeriv k f) (Ioo (-1) 1)) →
    (∀ k ≤ 4, ∀ t ∈ Ioo (-1) 1, 0 ≤ iteratedDeriv k f t) →
    (∀ t ∈ Ioo (-1) 1, iteratedDeriv 5 f t < 0) →
    ∀ (μ : Measure Sphere), IsProbabilityMeasure μ →
      (∀ ν : Measure Sphere, IsProbabilityMeasure ν → energy f μ ≤ energy f ν) →
      ∃ s : Finset Sphere, μ ((s : Set Sphere)ᶜ) = 0

/-- The order corresponding to the icosahedron. -/
def H3 : Prop :=
  ∀ (f : ℝ → ℝ), ContinuousOn f (Icc (-1) 1) →
    (∀ k ≤ 5, DifferentiableOn ℝ (iteratedDeriv k f) (Ioo (-1) 1)) →
    (∀ k ≤ 5, ∀ t ∈ Ioo (-1) 1, 0 ≤ iteratedDeriv k f t) →
    (∀ t ∈ Ioo (-1) 1, iteratedDeriv 6 f t < 0) →
    ∀ (μ : Measure Sphere), IsProbabilityMeasure μ →
      (∀ ν : Measure Sphere, IsProbabilityMeasure ν → energy f μ ≤ energy f ν) →
      ∃ s : Finset Sphere, μ ((s : Set Sphere)ᶜ) = 0

/-- The remaining orders beyond the icosahedral case. -/
def H4 : Prop :=
  ∀ m : ℕ, 6 ≤ m → ∀ (f : ℝ → ℝ), ContinuousOn f (Icc (-1) 1) →
    (∀ k ≤ m, DifferentiableOn ℝ (iteratedDeriv k f) (Ioo (-1) 1)) →
    (∀ k ≤ m, ∀ t ∈ Ioo (-1) 1, 0 ≤ iteratedDeriv k f t) →
    (∀ t ∈ Ioo (-1) 1, iteratedDeriv (m + 1) f t < 0) →
    ∀ (μ : Measure Sphere), IsProbabilityMeasure μ →
      (∀ ν : Measure Sphere, IsProbabilityMeasure ν → energy f μ ≤ energy f ν) →
      ∃ s : Finset Sphere, μ ((s : Set Sphere)ᶜ) = 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_347351.main := by
  intro h1 h2 h3 h4 m
  by_cases hl : m ≤ 3
  · exact h1 m hl
  by_cases hm4 : m = 4
  · subst m
    exact h2
  by_cases hm5 : m = 5
  · subst m
    exact h3
  exact h4 m (by omega)

end OMA.R_mo_347351_R1
