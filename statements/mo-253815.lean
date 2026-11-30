import Mathlib

/-!
# Continuous and smooth actions of finite groups on manifolds

Source: https://mathoverflow.net/questions/253815

A nontrivial effective finite-group action contains a nontrivial
cyclic action. Thus the question is whether a smooth manifold with
a nonidentity continuous periodic self-map also has a nonidentity
smooth periodic self-map. The period makes each map invertible,
with inverse given by another iterate. The smooth periodic map can
have a different order from the continuous one.
-/

namespace OMA.S_mo_253815

open scoped Manifold ContDiff

def hasNontrivialFiniteOrder {M : Type*} (f : Equiv.Perm M) : Prop :=
  f ≠ 1 ∧ ∃ n : ℕ, 0 < n ∧ f ^ n = 1

theorem main :
    ∀ (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
      [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) ∞ M],
      (∃ f : Equiv.Perm M, hasNontrivialFiniteOrder f ∧ Continuous (f : M → M)) →
      ∃ g : Equiv.Perm M, hasNontrivialFiniteOrder g ∧
        ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
          ∞ (g : M → M) := by
  sorry

end OMA.S_mo_253815
