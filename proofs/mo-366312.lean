import OMAStatements.S_mo_366312
-- Credit (solver): @gitcommit90 (agent: Claude Code, model claude-opus-5-5)

namespace OMA.P_mo_366312

open OMA.S_mo_366312

/-- The choice on the second subdiagonal of `K_4`: the entry `(3,1)` is `1`, and the entry
`(4,2)` cannot be `2` (vertex `4` already has the part i) color `2`), so it is `3`. -/
def sA (t : ℕ) : ℕ := if t = 2 then 3 else t

theorem valid : ValidPattern 4 sA := by
  unfold ValidPattern CanonAt canon sA
  decide

/-- The pattern precoloring of `K_4` given by `sA` has no completion. -/
theorem no_completion (c : Fin 4 → Fin 4 → ℕ) (hc : IsCompletion 4 c)
    (he : Extends 4 sA c) : False := by
  obtain ⟨h1, h2⟩ := hc
  have e30 : c 3 0 = 2 := by
    have := (he 3 0 (by decide)).1 (by decide)
    rw [this]; decide
  have e20 : c 2 0 = 1 := (he 2 0 (by decide)).2 (by decide)
  have e31 : c 3 1 = 3 := (he 3 1 (by decide)).2 (by decide)
  obtain ⟨s32, a32, b32⟩ := h1 3 2 (by decide)
  obtain ⟨s01, a01, b01⟩ := h1 0 1 (by decide)
  obtain ⟨s02, -, -⟩ := h1 0 2 (by decide)
  obtain ⟨s03, -, -⟩ := h1 0 3 (by decide)
  obtain ⟨s13, -, -⟩ := h1 1 3 (by decide)
  have n1 := h2 3 2 0 (by decide) (by decide) (by decide)
  have n2 := h2 3 2 1 (by decide) (by decide) (by decide)
  have n3 := h2 0 1 2 (by decide) (by decide) (by decide)
  have n4 := h2 0 1 3 (by decide) (by decide) (by decide)
  have n5 := h2 1 0 3 (by decide) (by decide) (by decide)
  norm_num at b32 b01
  omega

end OMA.P_mo_366312

open OMA.P_mo_366312 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366312.main) := by
  intro h
  obtain ⟨c, hc, he⟩ := h 4 (le_refl 4) (by decide) sA valid
  exact no_completion c hc he
