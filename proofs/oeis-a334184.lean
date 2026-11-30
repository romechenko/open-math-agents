import OMAStatements.S_oeis_a334184

open OMA.S_oeis_a334184 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a334184.main) := fun h => by
  obtain ⟨p, h1, h2⟩ := h 57 (by norm_num)
  have a : width 57 2 = 3 := by decide +kernel
  have b : width 57 3 = 2 := by decide +kernel
  have c : width 57 4 = 3 := by decide +kernel
  rcases le_or_gt p 2 with hp | hp
  · have := h2 3 (by omega)
    norm_num [b, c] at this
  · have := h1 2 hp
    norm_num [a, b] at this
