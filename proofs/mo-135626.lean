import OMAStatements.S_mo_135626

open Filter Polynomial
open scoped Topology

namespace RothQuadratic

open OMA.S_mo_135626

private theorem common_interval (κ : ℝ) (N : ℕ) :
    ∃ (s : Finset ℚ) (l u : ℝ), s.card = N ∧ 0 ≤ l ∧ l < u ∧ u ≤ 1 ∧
      (∀ q ∈ s, (q : ℝ) ∉ Set.Ioo l u) ∧
      ∀ x ∈ Set.Ioo l u, ∀ q ∈ s, IsRothApproximation κ x q := by
  classical
  induction N with
  | zero =>
      refine ⟨∅, 0, 1, by simp, le_rfl, zero_lt_one, le_rfl, ?_, ?_⟩
      · simp
      · simp
  | succ N ih =>
      obtain ⟨s, l, u, hcard, hl, hlu, hu, houtside, happ⟩ := ih
      obtain ⟨q, hlq, hqu⟩ := exists_rat_btwn hlu
      have hq : q ∉ s := fun hs => houtside q hs ⟨hlq, hqu⟩
      let radius : ℝ := (q.den : ℝ) ^ (-κ)
      have hradius : 0 < radius := Real.rpow_pos_of_pos (by exact_mod_cast q.den_pos) _
      let upper := min u ((q : ℝ) + radius)
      have hupper : (q : ℝ) < upper := lt_min hqu (lt_add_of_pos_right _ hradius)
      have hsub : Set.Ioo (q : ℝ) upper ⊆ Set.Ioo l u :=
        fun _ hx => ⟨hlq.trans hx.1, hx.2.trans_le (min_le_left _ _)⟩
      refine ⟨insert q s, q, upper, by rw [Finset.card_insert_of_notMem hq, hcard],
        hl.trans hlq.le, hupper, (min_le_left _ _).trans hu, ?_, ?_⟩
      · intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hs
        · exact fun hx => lt_irrefl _ hx.1
        · exact fun hx => houtside r hs (hsub hx)
      · intro x hx r hr
        rcases Finset.mem_insert.mp hr with rfl | hs
        · change |x - (r : ℝ)| < radius
          rw [abs_of_pos (sub_pos.mpr hx.1)]
          exact sub_lt_iff_lt_add.mpr (by simpa [add_comm] using hx.2.trans_le (min_le_right u ((r : ℝ) + radius)))
        · exact happ x (hsub hx) r hs

private theorem sqrt_two_properties : (Real.sqrt 2) ^ 2 = 2 ∧ 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hz := Real.sqrt_nonneg (2 : ℝ)
  exact ⟨hs, by nlinarith, by nlinarith⟩

private theorem unit_coefficients (k : ℕ) :
    ∃ a b : ℤ,
      (a : ℝ) + (b : ℝ) * Real.sqrt 2 = (Real.sqrt 2 - 1) ^ k ∧
      (a : ℝ) - (b : ℝ) * Real.sqrt 2 = (-Real.sqrt 2 - 1) ^ k := by
  induction k with
  | zero => exact ⟨1, 0, by norm_num, by norm_num⟩
  | succ k ih =>
      obtain ⟨a, b, hp, hn⟩ := ih
      have hs := sqrt_two_properties.1
      refine ⟨-a + 2 * b, a - b, ?_, ?_⟩
      · push_cast
        rw [pow_succ, ← hp]
        nlinarith [congrArg (fun x : ℝ => (b : ℝ) * x) hs]
      · push_cast
        rw [pow_succ, ← hn]
        nlinarith [congrArg (fun x : ℝ => (b : ℝ) * x) hs]

private theorem quadratic_in_interval {l u : ℝ} (hl : 0 ≤ l) (hlu : l < u) (hu : u ≤ 1)
    (threshold : ℝ) :
    ∃ a b : ℤ, b ≠ 0 ∧ (a : ℝ) + (b : ℝ) * Real.sqrt 2 ∈ Set.Ioo l u ∧
      threshold < |(a : ℝ) - (b : ℝ) * Real.sqrt 2| := by
  obtain ⟨_, hs₁, hs₂⟩ := sqrt_two_properties
  let δ : ℝ := Real.sqrt 2 - 1
  have hδ : 0 < δ := sub_pos.mpr hs₁
  have hδ₁ : δ < 1 := by dsimp [δ]; linarith
  have hsmall : ∀ᶠ k : ℕ in atTop, δ ^ k < u - l :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hδ.le hδ₁).eventually (Iio_mem_nhds (sub_pos.mpr hlu))
  have hlarge : ∀ᶠ k : ℕ in atTop, max threshold 1 < (Real.sqrt 2 + 1) ^ k :=
    (tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < Real.sqrt 2 + 1)).eventually_gt_atTop _
  obtain ⟨k, hk, hklarge⟩ := (hsmall.and hlarge).exists
  have hkpos : 0 < δ ^ k := pow_pos hδ _
  let t : ℕ := ⌊l / δ ^ k⌋₊ + 1
  have ht : 1 ≤ t := by dsimp [t]; omega
  have htcast : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hlt : l < (t : ℝ) * δ ^ k := (div_lt_iff₀ hkpos).mp (by
    simpa [t] using Nat.lt_floor_add_one (l / δ ^ k))
  have htu : (t : ℝ) * δ ^ k < u := by
    have hh : (t : ℝ) ≤ l / δ ^ k + 1 := by
      dsimp [t]
      push_cast
      linarith [Nat.floor_le (div_nonneg hl hkpos.le)]
    have hmul := mul_le_mul_of_nonneg_right hh hkpos.le
    rw [add_mul, div_mul_cancel₀ _ hkpos.ne', one_mul] at hmul
    exact hmul.trans_lt (by linarith)
  obtain ⟨a, b, hab, hab'⟩ := unit_coefficients k
  let A : ℤ := (t : ℤ) * a
  let B : ℤ := (t : ℤ) * b
  have hemb : (A : ℝ) + (B : ℝ) * Real.sqrt 2 = (t : ℝ) * δ ^ k := by
    dsimp [A, B, δ]
    push_cast
    rw [← hab]
    ring
  have hconj : |(A : ℝ) - (B : ℝ) * Real.sqrt 2| = (t : ℝ) * (Real.sqrt 2 + 1) ^ k := by
    have hsign : -Real.sqrt 2 - 1 < 0 := by linarith
    have hneg : -(-Real.sqrt 2 - 1) = Real.sqrt 2 + 1 := by ring
    have hsub : (A : ℝ) - (B : ℝ) * Real.sqrt 2 = (t : ℝ) * (-Real.sqrt 2 - 1) ^ k := by
      dsimp [A, B]
      push_cast
      rw [← hab']
      ring
    rw [hsub, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg t), abs_of_neg hsign, hneg]
  have H : max threshold 1 < |(A : ℝ) - (B : ℝ) * Real.sqrt 2| := by
    rw [hconj]
    exact hklarge.trans_le <| le_mul_of_one_le_left (pow_nonneg (by linarith) _) htcast
  have hB : B ≠ 0 := by
    intro h
    rw [h, Int.cast_zero, zero_mul, sub_zero] at H
    rw [h, Int.cast_zero, zero_mul, add_zero] at hemb
    have hA : 0 < (A : ℝ) := by rw [hemb]; positivity
    rw [abs_of_pos hA, hemb] at H
    exact (le_max_right threshold 1).not_gt (H.trans (htu.trans_le hu))
  exact ⟨A, B, hB, hemb ▸ ⟨hlt, htu⟩, (le_max_left threshold 1).trans_lt H⟩

private theorem quadratic_degree (a b : ℤ) (hb : b ≠ 0) :
    IsIntegral ℤ ((a : ℝ) + (b : ℝ) * Real.sqrt 2) ∧
    (minpoly ℚ ((a : ℝ) + (b : ℝ) * Real.sqrt 2)).natDegree = 2 := by
  let α : ℝ := a + b * Real.sqrt 2
  have hsq := sqrt_two_properties.1
  have hroot : IsIntegral ℤ (Real.sqrt 2) := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [hsq]
    exact isIntegral_algebraMap (x := (2 : ℤ))
  have hα : IsIntegral ℤ α := isIntegral_algebraMap.add (isIntegral_algebraMap.mul hroot)
  let p : ℚ[X] := (X - C (a : ℚ)) ^ 2 - C (2 * (b : ℚ) ^ 2)
  have hpdeg : p.natDegree = 2 := by
    dsimp only [p]
    rw [natDegree_sub_C, natDegree_pow, natDegree_X_sub_C]
  have hpeval : aeval α p = 0 := by
    simp [p, α]
    nlinarith [congrArg (fun x : ℝ => (b : ℝ) ^ 2 * x) hsq]
  have hlow : 2 ≤ (minpoly ℚ α).natDegree := by
    apply (minpoly.two_le_natDegree_iff (hα.tower_top : IsIntegral ℚ α)).mpr
    exact (irrational_sqrt_two.intCast_mul hb).intCast_add a
  have hhigh : (minpoly ℚ α).natDegree ≤ 2 := by
    have hpne : p ≠ 0 := by intro h; simp [h] at hpdeg
    exact hpdeg ▸ natDegree_le_of_dvd (minpoly.dvd ℚ α hpeval) hpne
  exact ⟨hα, le_antisymm hhigh hlow⟩

end RothQuadratic

open OMA.S_mo_135626 in
theorem OMA.solution : type_of% @OMA.S_mo_135626.main := by
  classical
  intro κ _ N
  obtain ⟨s, l, u, hcard, hl, hlu, hu, _, happrox⟩ := RothQuadratic.common_interval κ N
  let Q := max 1 (s.sup Rat.den)
  refine ⟨Q, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro threshold
  obtain ⟨a, b, hB, hloc, hconj⟩ := RothQuadratic.quadratic_in_interval hl hlu hu threshold
  obtain ⟨hint, hdeg⟩ := RothQuadratic.quadratic_degree a b hB
  let e : Fin N ≃ ↥s := (s.equivFinOfCardEq hcard).symm
  refine ⟨a, b, hB, hl.trans_lt hloc.1, hloc.2.trans_le hu, hint, hdeg, hconj,
    fun i => (e i).val, Subtype.val_injective.comp e.injective, ?_⟩
  intro i
  exact ⟨(Finset.le_sup (f := Rat.den) (e i).property).trans (le_max_right _ _),
    happrox _ hloc (e i).val (e i).property⟩
