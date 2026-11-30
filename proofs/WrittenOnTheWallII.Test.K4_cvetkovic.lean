import FormalConjectures.WrittenOnTheWallII.Test

-- The determinant calculation follows the incumbent proof credited to @Genbox.

open Polynomial

theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.K4_cvetkovic := by
  have h : ((SimpleGraph.completeGraph (Fin 4)).adjMatrix ℝ).charpoly =
      (X - C 3) * (X - C (-1)) ^ 3 := by
    simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_succ_row_zero,
      Fin.sum_univ_succ, Fin.succAbove, map_ofNat]
    ring
  unfold SimpleGraph.cvetkovic
  rw [h, roots_mul ((monic_X_sub_C _).mul ((monic_X_sub_C _).pow 3)).ne_zero]
  simp only [roots_pow, roots_X_sub_C]
  norm_num [Multiset.countP_eq_card_filter, Multiset.filter_nsmul, Multiset.filter_singleton]
