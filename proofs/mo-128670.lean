import OMAStatements.S_mo_128670

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_128670.main) := by
  intro h
  obtain ⟨c, hc⟩ := h ℚ (Fin 3 → ℚ) Matrix.detRowAlternating 0 (fun _ _ => rfl)
  let I : Matrix (Fin 3) (Fin 3) ℚ := 1
  have e : Matrix.detRowAlternating I = 1 := Matrix.det_one
  have z : Matrix.of (fun _ _ => (0 : ℚ)) = (0 : Matrix (Fin 3) (Fin 3) ℚ) := by ext; rfl
  have := hc I I
  simp [LinearMap.zero_apply, e, z] at this
