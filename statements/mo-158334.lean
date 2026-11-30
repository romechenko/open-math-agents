import Mathlib

/-!
# Connective constants of periodic tilings

Source: https://mathoverflow.net/questions/158334

The first question asks whether the connective constant exists beyond
lattice graphs, in particular for a periodic tiling. A locally finite
connected tiling graph having finitely many vertex orbits under translations
is quasi-transitive. The statement uses the graph-theoretic form of the
existence result and gives the same limit at every starting vertex.
See also https://arxiv.org/abs/1307.7132.
-/

namespace OMA.S_mo_158334

open Filter
open scoped Topology

def selfAvoidingWalks {V : Type} (G : SimpleGraph V) (v : V) (n : ℕ) :
    Set (Fin (n + 1) → V) :=
  {w | w 0 = v ∧ Function.Injective w ∧
    ∀ i : Fin n, G.Adj (w i.castSucc) (w i.succ)}

noncomputable def walkCount {V : Type} (G : SimpleGraph V) (v : V) (n : ℕ) : ℕ :=
  (selfAvoidingWalks G v n).ncard

theorem main :
    ∀ (V : Type) [Infinite V] (G : SimpleGraph V),
      G.Connected →
      (∀ v : V, (G.neighborSet v).Finite) →
      (∃ S : Finset V, ∀ v : V, ∃ s ∈ S, ∃ σ : G ≃g G, σ s = v) →
      ∃ μ : ℝ, ∀ v : V,
        Tendsto (fun n : ℕ => (walkCount G v n : ℝ) ^ (1 / (n : ℝ)))
          atTop (𝓝 μ) := by
  sorry

end OMA.S_mo_158334
