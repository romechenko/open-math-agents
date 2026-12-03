import OMAStatements.S_mo_98703

namespace OMA.BaumWelch

open OMA.S_mo_98703
open Matrix Set Filter
open scoped BigOperators Topology

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private def Optimal {n : ℕ} (C X : Mat n) : Prop :=
  ∀ Y ∈ doublyStochastic ℝ (Fin n), emissionLikelihood C Y ≤ emissionLikelihood C X

private noncomputable def logLike {n : ℕ} (C X : Mat n) : ℝ :=
  ∑ i, ∑ j, Real.log (X i j) * C i j

private def Support {n : ℕ} (C X : Mat n) : Prop :=
  ∀ i j, C i j ≠ 0 → 0 < X i j

private theorem like_eq_exp {n : ℕ} (C X : Mat n) (h : Support C X) :
    emissionLikelihood C X = Real.exp (logLike C X) := by
  simp only [emissionLikelihood, logLike, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  by_cases hz : C i j = 0
  · simp [hz]
  · exact Real.rpow_def_of_pos (h i j hz) _

private theorem like_nonneg {n : ℕ} (C X : Mat n)
    (hX : X ∈ doublyStochastic ℝ (Fin n)) : 0 ≤ emissionLikelihood C X := by
  exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ =>
    Real.rpow_nonneg (nonneg_of_mem_doublyStochastic hX) _

private theorem like_zero_of_not_support {n : ℕ} (C X : Mat n)
    (hX : X ∈ doublyStochastic ℝ (Fin n)) (h : ¬ Support C X) : emissionLikelihood C X = 0 := by
  unfold Support at h
  push Not at h
  obtain ⟨i, j, hc, hx⟩ := h
  have hx0 : X i j = 0 := le_antisymm hx (nonneg_of_mem_doublyStochastic hX)
  unfold emissionLikelihood
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [hx0]
  change (0 : ℝ) ^ C i j = 0
  exact Real.zero_rpow hc

private theorem compact_ds (n : ℕ) :
    IsCompact (↑(doublyStochastic ℝ (Fin n)) : Set (Mat n)) := by
  rw [doublyStochastic_eq_convexHull_permMatrix]
  exact (Set.finite_range (fun σ : Equiv.Perm (Fin n) => σ.permMatrix ℝ)).isCompact_convexHull ℝ

private theorem exists_optimal {n : ℕ} (C : Mat n) (hC : ∀ i j, 0 ≤ C i j) :
    ∃ X ∈ doublyStochastic ℝ (Fin n), Optimal C X := by
  have hc : Continuous (emissionLikelihood C : Mat n → ℝ) := by
    unfold emissionLikelihood
    exact continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
      (Real.continuous_rpow_const (hC i j)).comp ((continuous_apply j).comp (continuous_apply i))
  obtain ⟨X, hX, hx⟩ := (compact_ds n).exists_isMaxOn ⟨1, Submonoid.one_mem _⟩ hc.continuousOn
  exact ⟨X, hX, fun _ hY => hx hY⟩

private noncomputable def uniform (n : ℕ) : Mat n := fun _ _ => (n : ℝ)⁻¹

private theorem uniform_mem (n : ℕ) : uniform n ∈ doublyStochastic ℝ (Fin n) := by
  refine mem_doublyStochastic_iff_sum.mpr ⟨fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _), ?_, ?_⟩
  · intro i
    have h : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (i.isLt.pos))
    simp [uniform, nsmul_eq_mul, h]
  · intro j
    have h : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (j.isLt.pos))
    simp [uniform, nsmul_eq_mul, h]

private theorem support_of_optimal {n : ℕ} {C X : Mat n}
    (hX : X ∈ doublyStochastic ℝ (Fin n)) (h : Optimal C X) : Support C X := by
  have hs : Support C (uniform n) := by
    intro i j _
    exact inv_pos.mpr (by exact_mod_cast i.isLt.pos)
  have hp : 0 < emissionLikelihood C (uniform n) := by
    rw [like_eq_exp C _ hs]
    exact Real.exp_pos _
  by_contra hn
  have hb := h (uniform n) (uniform_mem n)
  rw [like_zero_of_not_support C X hX hn] at hb
  exact (not_lt_of_ge hb) hp

private theorem sum_prices {n : ℕ} {X : Mat n} (hX : X ∈ doublyStochastic ℝ (Fin n))
    (α β : Fin n → ℝ) :
    (∑ i, ∑ j, (α i + β j) * X i j) = (∑ i, α i) + (∑ j, β j) := by
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, sum_row_of_mem_doublyStochastic hX,
    mul_one]
  congr 1
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_col_of_mem_doublyStochastic hX, mul_one]

private theorem coordinate_gap {c x y u : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (he : c = x * u) (hs : c ≠ 0 → 0 < x ∧ 0 < y) :
    0 ≤ u * (y - x) - (Real.log y * c - Real.log x * c) ∧
    (u * (y - x) - (Real.log y * c - Real.log x * c) = 0 → c = y * u) := by
  by_cases hz : c = 0
  · have hxu : x * u = 0 := he.symm.trans hz
    have hgap : u * (y - x) - (Real.log y * c - Real.log x * c) = y * u := by
      rw [hz]
      nlinarith
    rw [hgap, hz]
    exact ⟨mul_nonneg hy hu, Eq.symm⟩
  · obtain ⟨hx, hyp⟩ := hs hz
    have hratio : 0 < y / x := div_pos hyp hx
    have hscale : (y / x - 1) * c = u * (y - x) := by
      rw [he]
      field_simp
    have hupper := Real.log_le_sub_one_of_pos hratio
    rw [Real.log_div hyp.ne' hx.ne'] at hupper
    have hle := mul_le_mul_of_nonneg_right hupper hc
    rw [hscale] at hle
    refine ⟨by linarith, ?_⟩
    intro hgap
    by_contra! hne
    have hyx : y ≠ x := by
      intro h
      exact hne (h ▸ he)
    have hrone : y / x ≠ 1 := by
      intro h
      apply hyx
      simpa using (div_eq_iff hx.ne').mp h
    have hlt := Real.log_lt_sub_one_of_pos hratio hrone
    rw [Real.log_div hyp.ne' hx.ne'] at hlt
    have hlt' := mul_lt_mul_of_pos_right hlt (lt_of_le_of_ne hc (Ne.symm hz))
    rw [hscale] at hlt'
    linarith

private theorem compare_certificate {n : ℕ} {C X Y : Mat n} {α β : Fin n → ℝ}
    (hC : ∀ i j, 0 ≤ C i j)
    (hX : X ∈ doublyStochastic ℝ (Fin n)) (hY : Y ∈ doublyStochastic ℝ (Fin n))
    (hYpos : Support C Y) (hu : ∀ i j, 0 ≤ α i + β j)
    (he : ∀ i j, C i j = X i j * (α i + β j)) :
    emissionLikelihood C Y ≤ emissionLikelihood C X ∧
      (emissionLikelihood C Y = emissionLikelihood C X →
        ∀ i j, C i j = Y i j * (α i + β j)) := by
  have hXpos : Support C X := by
    intro i j hi
    have hnon := nonneg_of_mem_doublyStochastic hX (i := i) (j := j)
    exact lt_of_le_of_ne hnon (Ne.symm (fun hz => hi (by simp [he i j, hz])))
  let gap (i j : Fin n) : ℝ :=
    (α i + β j) * (Y i j - X i j) -
      (Real.log (Y i j) * C i j - Real.log (X i j) * C i j)
  have hg i j := coordinate_gap (hC i j) (nonneg_of_mem_doublyStochastic hY)
    (hu i j) (he i j) (fun h => ⟨hXpos i j h, hYpos i j h⟩)
  have hdiff : (∑ i, ∑ j, gap i j) = logLike C X - logLike C Y := by
    simp only [gap, logLike, mul_sub, Finset.sum_sub_distrib, sum_prices hX α β, sum_prices hY α β]
    ring
  rw [like_eq_exp C Y hYpos, like_eq_exp C X hXpos, Real.exp_le_exp]
  refine ⟨sub_nonneg.mp (hdiff ▸ Finset.sum_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
    (hg i j).1)), ?_⟩
  intro h
  have hh := Real.exp_injective h
  have hzero : (∑ i, ∑ j, gap i j) = 0 := by rw [hdiff, hh, sub_self]
  intro i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => (hg i j).1)).mp hzero i (Finset.mem_univ i)
  exact (hg i j).2 ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (hg i j).1)).mp hi j
    (Finset.mem_univ j))

private theorem optimal_of_certificate {n : ℕ} {C X : Mat n} {α β : Fin n → ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hX : X ∈ doublyStochastic ℝ (Fin n))
    (hu : ∀ i j, 0 ≤ α i + β j) (he : ∀ i j, C i j = X i j * (α i + β j)) :
    Optimal C X := by
  intro Y hY
  by_cases hs : Support C Y
  · exact (compare_certificate hC hX hY hs hu he).1
  · rw [like_zero_of_not_support C Y hY hs]
    exact like_nonneg C X hX

private def line {n : ℕ} (X D : Mat n) (t : ℝ) : Mat n := fun i j => X i j + t * D i j

private theorem derivative_log_line {n : ℕ} (C X D : Mat n) (hX : ∀ i j, 0 < X i j) :
    HasDerivAt (fun t => logLike C (line X D t))
      (∑ i, ∑ j, C i j / X i j * D i j) 0 := by
  unfold logLike
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  have hL : HasDerivAt (fun t : ℝ => X i j + t * D i j) (D i j) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (D i j)).const_add (X i j))
  have hlog : HasDerivAt Real.log (X i j)⁻¹ ((fun t : ℝ => X i j + t * D i j) 0) := by
    simpa using Real.hasDerivAt_log (hX i j).ne'
  have he : C i j / X i j * D i j = (X i j)⁻¹ * D i j * C i j := by
    rw [div_eq_mul_inv]
    ring
  rw [he]
  exact (hlog.comp 0 hL).mul_const (C i j)

private theorem positive_stationary {n : ℕ} {C X : Mat n} (hX : X ∈ doublyStochastic ℝ (Fin n))
    (hxp : ∀ i j, 0 < X i j) (h : Optimal C X) (D : Mat n)
    (hrows : ∀ i, ∑ j, D i j = 0) (hcols : ∀ j, ∑ i, D i j = 0) :
    (∑ i, ∑ j, C i j / X i j * D i j) = 0 := by
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, 0 < line X D t i j := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    have hc : Continuous (fun t : ℝ => line X D t i j) := by
      unfold line
      fun_prop
    apply hc.continuousAt.eventually
    exact eventually_gt_nhds (by simpa [line] using hxp i j)
  have hm : IsLocalMax (fun t => logLike C (line X D t)) 0 := by
    filter_upwards [hpos] with t ht
    have hmem : line X D t ∈ doublyStochastic ℝ (Fin n) := by
      refine mem_doublyStochastic_iff_sum.mpr ⟨fun i j => (ht i j).le, ?_, ?_⟩
      · intro i
        simp only [line, Finset.sum_add_distrib, ← Finset.mul_sum, hrows, mul_zero, add_zero,
          sum_row_of_mem_doublyStochastic hX]
      · intro j
        simp only [line, Finset.sum_add_distrib, ← Finset.mul_sum, hcols, mul_zero, add_zero,
          sum_col_of_mem_doublyStochastic hX]
    have hle := h _ hmem
    rw [like_eq_exp C _ (fun i j _ => ht i j), like_eq_exp C X (fun i j _ => hxp i j),
      Real.exp_le_exp] at hle
    have h0 : line X D 0 = X := by ext i j; simp [line]
    simpa only [h0] using hle
  exact hm.hasDerivAt_eq_zero (derivative_log_line C X D hxp)

private noncomputable def center {n : ℕ} (a b i : Fin n) : ℝ :=
  (if i = a then 1 else 0) - (if i = b then 1 else 0)

private theorem sum_center_mul {n : ℕ} (a b : Fin n) (f : Fin n → ℝ) :
    (∑ i, center a b i * f i) = f a - f b := by
  simp [center, sub_mul, Finset.sum_sub_distrib, ite_mul]

private theorem sum_center {n : ℕ} (a b : Fin n) : (∑ i, center a b i) = 0 := by
  simpa using sum_center_mul a b (fun _ => (1 : ℝ))

private theorem cross_difference {n : ℕ} {C X : Mat n}
    (hX : X ∈ doublyStochastic ℝ (Fin n)) (hxp : ∀ i j, 0 < X i j)
    (h : Optimal C X) (a b c d : Fin n) :
    C a c / X a c - C a d / X a d = C b c / X b c - C b d / X b d := by
  let D : Mat n := fun i j => center a b i * center c d j
  have hr : ∀ i, ∑ j, D i j = 0 := by
    intro i
    simp [D, ← Finset.mul_sum, sum_center]
  have hc : ∀ j, ∑ i, D i j = 0 := by
    intro j
    simp [D, ← Finset.sum_mul, sum_center]
  have hz := positive_stationary hX hxp h D hr hc
  have he : (∑ i, ∑ j, C i j / X i j * D i j) =
      ∑ i, center a b i * (∑ j, center c d j * (C i j / X i j)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [D]
    ring
  rw [he, sum_center_mul, sum_center_mul, sum_center_mul] at hz
  linarith

private theorem positive_prices {n : ℕ} {C X : Mat n} (i0 : Fin n) (hC : ∀ i j, 0 < C i j)
    (hX : X ∈ doublyStochastic ℝ (Fin n)) (h : Optimal C X) :
    ∃ α β : Fin n → ℝ, (∀ i, 0 ≤ α i) ∧ (∀ j, 0 ≤ β j) ∧
      ∀ i j, C i j = X i j * (α i + β j) := by
  have hs := support_of_optimal hX h
  have hxp i j := hs i j (hC i j).ne'
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ
    (fun i => C i i0 / X i i0) ⟨i0, Finset.mem_univ _⟩
  let α i := C i i0 / X i i0 - C k i0 / X k i0
  let β j := C k j / X k j
  refine ⟨α, β, fun i => sub_nonneg.mpr (hk i (Finset.mem_univ i)), ?_, ?_⟩
  · exact fun j => (div_pos (hC k j) (hxp k j)).le
  · intro i j
    have he := cross_difference hX hxp h i k j i0
    have hp : C i j / X i j = α i + β j := by
      dsimp [α, β]
      linarith
    rw [mul_comm]
    exact (div_eq_iff (hxp i j).ne').mp hp

private theorem exists_prices {n : ℕ} (i0 : Fin n) (C : Mat n) (hC : ∀ i j, 0 ≤ C i j) :
    ∃ X ∈ doublyStochastic ℝ (Fin n), ∃ α β : Fin n → ℝ,
      (∀ i, 0 ≤ α i) ∧ (∀ j, 0 ≤ β j) ∧
        ∀ i j, C i j = X i j * (α i + β j) := by
  let B : ℝ := ∑ i, ∑ j, (C i j + 1)
  let box : Set (Fin n → ℝ) := univ.pi fun _ => Icc 0 B
  let K : Set (Mat n × (Fin n → ℝ) × (Fin n → ℝ)) :=
    (↑(doublyStochastic ℝ (Fin n)) : Set (Mat n)) ×ˢ (box ×ˢ box)
  let f : Mat n × (Fin n → ℝ) × (Fin n → ℝ) → Mat n :=
    fun x i j => x.1 i j * (x.2.1 i + x.2.2 j)
  let V : ℝ → Mat n := fun t i j => C i j + t
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hK : IsCompact K := (compact_ds n).prod (hbox.prod hbox)
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    unfold f
    fun_prop
  have hV : Continuous V := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact continuous_const.add continuous_id
  have hclosed : IsClosed (V ⁻¹' (f '' K)) := (hK.image hf).isClosed.preimage hV
  have hsub : Ioo (0 : ℝ) 1 ⊆ V ⁻¹' (f '' K) := by
    intro t ht
    have hp : ∀ i j, 0 < V t i j := fun i j => add_pos_of_nonneg_of_pos (hC i j) ht.1
    obtain ⟨X, hX, hOpt⟩ := exists_optimal (V t) fun i j => (hp i j).le
    obtain ⟨α, β, ha, hb, he⟩ := positive_prices i0 hp hX hOpt
    have hsum : (∑ i, α i) + (∑ j, β j) ≤ B := by
      calc
        _ = ∑ i, ∑ j, (α i + β j) * X i j := (sum_prices hX α β).symm
        _ = ∑ i, ∑ j, V t i j := by simp only [he, mul_comm]
        _ ≤ B := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          change C i j + t ≤ C i j + 1
          linarith [ht.2]
    have hα : α ∈ box := by
      intro i _
      have h1 := Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ i)
      have h2 : 0 ≤ ∑ j, β j := Finset.sum_nonneg fun j _ => hb j
      exact ⟨ha i, by linarith⟩
    have hβ : β ∈ box := by
      intro j _
      have h1 := Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ j)
      have h2 : 0 ≤ ∑ i, α i := Finset.sum_nonneg fun i _ => ha i
      exact ⟨hb j, by linarith⟩
    exact ⟨⟨X, α, β⟩, ⟨hX, hα, hβ⟩, Matrix.ext fun i j => (he i j).symm⟩
  have hzero : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    norm_num
  obtain ⟨⟨X, α, β⟩, ⟨hX, ha, hb⟩, he⟩ := closure_minimal hsub hclosed hzero
  refine ⟨X, hX, α, β, fun i => (ha i (mem_univ i)).1, fun j => (hb j (mem_univ j)).1, ?_⟩
  intro i j
  have h := congrArg (fun M : Mat n => M i j) he
  simpa [f, V] using h.symm

private theorem exact_result : type_of% @OMA.S_mo_98703.main := by
  intro n C hC
  refine ⟨exists_optimal C hC, ?_⟩
  intro X hX
  constructor
  · intro h
    cases n with
    | zero => exact ⟨0, 0, fun i => Fin.elim0 i⟩
    | succ n =>
      obtain ⟨Y, hY, α, β, ha, hb, he⟩ := exists_prices (0 : Fin (n + 1)) C hC
      have hu i j := add_nonneg (ha i) (hb j)
      have hYo := optimal_of_certificate hC hY hu he
      have hEq := le_antisymm (hYo X hX) (h Y hY)
      have hXe := (compare_certificate hC hY hX (support_of_optimal hX h) hu he).2 hEq
      exact ⟨α, β, fun i j => ⟨hu i j, hXe i j⟩⟩
  · rintro ⟨α, β, h⟩
    exact optimal_of_certificate hC hX (fun i j => (h i j).1) (fun i j => (h i j).2)

end OMA.BaumWelch

theorem OMA.solution : type_of% @OMA.S_mo_98703.main := OMA.BaumWelch.exact_result
