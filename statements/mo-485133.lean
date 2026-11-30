import Mathlib

/-!
# Four-coloring by deleting cages and swapping two-color components

Source: https://mathoverflow.net/questions/485133

The question asks for a hand-applicable procedure for certain small
planar cage graphs. Delete vertices in order, then color them in reverse
order. Three later neighbors leave a color available. With four later
neighbors in cyclic order, a planar drawing forces the two opposite-pair
paths in the remaining graph to meet if both paths exist. When the four
neighbors have four different colors, the two corresponding two-color
paths could not meet. Swapping colors on one component frees a color.

The statement expresses the path-intersection condition directly on the
deletion order, so the graph can be supplied with the local cyclic orders.
-/

namespace OMA.S_mo_485133

open Classical in
noncomputable def laterNeighbors {n : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun w => v < w ∧ G.Adj v w)

def OppositePathsMeet {n : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin n) (a : Fin 4 ↪ Fin n) : Prop :=
  ∀ (P : G.Walk (a 0) (a 2)) (Q : G.Walk (a 1) (a 3)),
    (∀ w ∈ P.support, v < w) → (∀ w ∈ Q.support, v < w) →
    ∃ w, w ∈ P.support ∧ w ∈ Q.support

def AllowsDeletion {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  (laterNeighbors G v).card ≤ 3 ∨
    ∃ a : Fin 4 ↪ Fin n,
      (∀ w : Fin n, w ∈ laterNeighbors G v ↔ w ∈ Set.range a) ∧
      OppositePathsMeet G v a

theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (∀ v : Fin n, AllowsDeletion G v) →
      ∃ coloring : Fin n → Fin 4,
        ∀ v w : Fin n, G.Adj v w → coloring v ≠ coloring w := by
  sorry

end OMA.S_mo_485133
