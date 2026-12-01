import OMAStatements.S_mo_454499

open Set TopologicalSpace

namespace OMA.R_mo_454499_R1

/-- The given countable cover admits a closed shrinking. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T4Space X] [FirstCountableTopology X]
    (U : ℕ → Set X), (∀ n, IsOpen (U n)) → (∀ n, MetrizableSpace (U n)) →
    (⋃ n, U n) = univ →
    ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ (∀ n, F n ⊆ U n) ∧ (⋃ n, F n) = univ

/-- A closed shrinking of a countable open metrizable cover gives a compatible metric. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T4Space X] (U F : ℕ → Set X),
    (∀ n, IsOpen (U n)) → (∀ n, MetrizableSpace (U n)) →
    (∀ n, IsClosed (F n)) → (∀ n, F n ⊆ U n) → (⋃ n, F n) = univ →
    MetrizableSpace X

theorem main : H1 → H2 → type_of% @OMA.S_mo_454499.main := by
  intro hShrink hMetric X _ _ _ U hU hmet hcover
  obtain ⟨F, hF, hFU, hCoverF⟩ := hShrink X U hU hmet hcover
  exact hMetric X U F hU hmet hF hFU hCoverF

end OMA.R_mo_454499_R1
