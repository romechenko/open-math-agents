import OMAStatements.S_oeis_a046962
import Mathlib

namespace OMA.OEISA046962

private noncomputable abbrev J0 := OMA.S_oeis_a046962.besselJ0
private noncomputable abbrev seqA := OMA.S_oeis_a046962.a046962

private noncomputable def g0 (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * (x / 2) ^ (2 * k) / ((Nat.factorial k : ℝ) ^ 2)

private noncomputable def g1 (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) * (x / 2) ^ (2 * k + 1) /
    ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ))

private noncomputable def g2 (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) * ((2 * (k : ℝ) + 1) / 2) * (x / 2) ^ (2 * k) /
    ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ))

private noncomputable def J0' (x : ℝ) : ℝ := ∑' k : ℕ, g1 k x

private noncomputable def J0'' (x : ℝ) : ℝ := ∑' k : ℕ, g2 k x

private lemma fact_pos (k : ℕ) : (0 : ℝ) < (Nat.factorial k : ℝ) := by
  exact_mod_cast Nat.factorial_pos k

private lemma one_le_fact (k : ℕ) : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by
  exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)

private lemma norm_g0_le (k : ℕ) (x : ℝ) :
    ‖g0 k x‖ ≤ ((x / 2) ^ 2) ^ k / (Nat.factorial k : ℝ) := by
  rw [g0, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_pow, sq, abs_mul, abs_of_pos (fact_pos k)]
  have h1 : |x / 2| ^ (2 * k) = ((x / 2) ^ 2) ^ k := by
    rw [pow_mul, sq_abs]
  rw [h1]
  have hf : (Nat.factorial k : ℝ) ≤ (Nat.factorial k : ℝ) * (Nat.factorial k : ℝ) :=
    le_mul_of_one_le_right (le_of_lt (fact_pos k)) (one_le_fact k)
  exact div_le_div_of_nonneg_left (by positivity) (fact_pos k) hf

private lemma summable_g0 (x : ℝ) : Summable (fun k => g0 k x) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial ((x / 2) ^ 2)) (fun k => norm_g0_le k x)

private lemma norm_g1_le (k : ℕ) {x R : ℝ} (hR : 0 ≤ R) (hx : |x| ≤ R) :
    ‖g1 k x‖ ≤ (R / 2) * (((R / 2) ^ 2) ^ k / (Nat.factorial k : ℝ)) := by
  rw [g1, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_pow, abs_mul, abs_of_pos (fact_pos k), abs_of_pos (fact_pos (k + 1))]
  have hpow : |x / 2| ^ (2 * k + 1) ≤ (R / 2) * ((R / 2) ^ 2) ^ k := by
    have hle : |x / 2| ≤ R / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    calc |x / 2| ^ (2 * k + 1)
        = |x / 2| * (|x / 2| ^ 2) ^ k := by rw [pow_succ', pow_mul]
      _ ≤ (R / 2) * ((R / 2) ^ 2) ^ k := by gcongr
  have hf : (Nat.factorial k : ℝ) ≤ (Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ) :=
    le_mul_of_one_le_right (le_of_lt (fact_pos k)) (one_le_fact (k + 1))
  calc |x / 2| ^ (2 * k + 1) / ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ))
      ≤ ((R / 2) * ((R / 2) ^ 2) ^ k) / (Nat.factorial k : ℝ) :=
        div_le_div₀ (by positivity) hpow (fact_pos k) hf
    _ = (R / 2) * (((R / 2) ^ 2) ^ k / (Nat.factorial k : ℝ)) := by ring

private lemma norm_g2_le (k : ℕ) {x R : ℝ} (hx : |x| ≤ R) :
    ‖g2 k x‖ ≤ ((R / 2) ^ 2) ^ k / (Nat.factorial k : ℝ) := by
  rw [g2, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (2 * (k : ℝ) + 1) / 2),
    abs_pow, abs_mul, abs_of_pos (fact_pos k), abs_of_pos (fact_pos (k + 1))]
  have hcoeff : (2 * (k : ℝ) + 1) / 2 ≤ (Nat.factorial (k + 1) : ℝ) := by
    have hnat : k + 1 ≤ Nat.factorial (k + 1) := Nat.self_le_factorial (k + 1)
    have hreal : (k : ℝ) + 1 ≤ (Nat.factorial (k + 1) : ℝ) := by exact_mod_cast hnat
    linarith
  have hpow : |x / 2| ^ (2 * k) ≤ ((R / 2) ^ 2) ^ k := by
    have hle : |x / 2| ≤ R / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    rw [pow_mul]
    gcongr
  calc ((2 * (k : ℝ) + 1) / 2) * |x / 2| ^ (2 * k) /
        ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ))
      ≤ (Nat.factorial (k + 1) : ℝ) * ((R / 2) ^ 2) ^ k /
        ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ)) := by gcongr
    _ = ((R / 2) ^ 2) ^ k / (Nat.factorial k : ℝ) := by
        have hne : (Nat.factorial (k + 1) : ℝ) ≠ 0 := ne_of_gt (fact_pos (k + 1))
        field_simp

private lemma summable_g1 (x : ℝ) : Summable (fun k => g1 k x) :=
  Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial ((|x| / 2) ^ 2)).mul_left (|x| / 2))
    (fun k => norm_g1_le k (abs_nonneg x) le_rfl)

private lemma summable_g2 (x : ℝ) : Summable (fun k => g2 k x) :=
  Summable.of_norm_bounded
    (Real.summable_pow_div_factorial ((|x| / 2) ^ 2))
    (fun k => norm_g2_le k le_rfl)

private lemma hasDerivAt_g0_succ (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y => g0 (k + 1) y) (g1 k x) x := by
  have h1 : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
  have h2 : HasDerivAt (fun y : ℝ => (y / 2) ^ (2 * (k + 1)))
      ((2 * (k + 1) : ℕ) * (x / 2) ^ (2 * (k + 1) - 1) * (1 / 2)) x :=
    h1.pow (2 * (k + 1))
  have h3 : HasDerivAt (fun y : ℝ => (-1 : ℝ) ^ (k + 1) * (y / 2) ^ (2 * (k + 1)) /
      ((Nat.factorial (k + 1) : ℝ) ^ 2))
      ((-1 : ℝ) ^ (k + 1) * ((2 * (k + 1) : ℕ) * (x / 2) ^ (2 * (k + 1) - 1) * (1 / 2)) /
      ((Nat.factorial (k + 1) : ℝ) ^ 2)) x :=
    (h2.const_mul ((-1 : ℝ) ^ (k + 1))).div_const ((Nat.factorial (k + 1) : ℝ) ^ 2)
  refine h3.congr_deriv ?_
  unfold g1
  have hexp : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [hexp]
  have hfact : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hkne : (Nat.factorial k : ℝ) ≠ 0 := ne_of_gt (fact_pos k)
  have hk1ne : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [hfact]
  push_cast
  field_simp

private lemma hasDerivAt_g1 (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y => g1 k y) (g2 k x) x := by
  have h1 : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
  have h2 : HasDerivAt (fun y : ℝ => (y / 2) ^ (2 * k + 1))
      ((2 * k + 1 : ℕ) * (x / 2) ^ (2 * k + 1 - 1) * (1 / 2)) x :=
    h1.pow (2 * k + 1)
  have h3 : HasDerivAt (fun y : ℝ => (-1 : ℝ) ^ (k + 1) * (y / 2) ^ (2 * k + 1) /
      ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ)))
      ((-1 : ℝ) ^ (k + 1) * ((2 * k + 1 : ℕ) * (x / 2) ^ (2 * k + 1 - 1) * (1 / 2)) /
      ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ))) x :=
    (h2.const_mul ((-1 : ℝ) ^ (k + 1))).div_const
      ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ))
  refine h3.congr_deriv ?_
  unfold g2
  rw [Nat.add_sub_cancel]
  push_cast
  ring

private lemma hasDerivAt_J0 (x : ℝ) : HasDerivAt J0 (J0' x) x := by
  let R : ℝ := |x| + 1
  have hR : 0 ≤ R := by positivity
  have htsum : HasDerivAt (fun z => ∑' k : ℕ, g0 (k + 1) z) (∑' k : ℕ, g1 k x) x := by
    refine hasDerivAt_tsum_of_isPreconnected
      (u := fun k => (R / 2) * (((R / 2) ^ 2) ^ k / (Nat.factorial k : ℝ)))
      (t := Set.Ioo (-R) R) (y₀ := 0) ?_ isOpen_Ioo isPreconnected_Ioo ?_ ?_ ?_ ?_ ?_
    · exact (Real.summable_pow_div_factorial ((R / 2) ^ 2)).mul_left (R / 2)
    · intro k y _; exact hasDerivAt_g0_succ k y
    · intro k y hy
      exact norm_g1_le k hR (abs_le.mpr ⟨le_of_lt hy.1, le_of_lt hy.2⟩)
    · constructor <;> linarith [abs_nonneg x]
    · exact (summable_g0 0).comp_injective Nat.succ_injective
    · constructor
      · linarith [neg_abs_le x]
      · linarith [le_abs_self x]
  have heq : J0 = fun z => 1 + ∑' k : ℕ, g0 (k + 1) z := by
    funext z
    show ∑' k : ℕ, g0 k z = 1 + ∑' k : ℕ, g0 (k + 1) z
    rw [(summable_g0 z).tsum_eq_zero_add]
    simp [g0]
  rw [heq]
  simpa [J0'] using htsum.const_add (1 : ℝ)

private lemma hasDerivAt_J0' (x : ℝ) : HasDerivAt J0' (J0'' x) x := by
  let R : ℝ := |x| + 1
  refine hasDerivAt_tsum_of_isPreconnected
    (u := fun k => ((R / 2) ^ 2) ^ k / (Nat.factorial k : ℝ))
    (t := Set.Ioo (-R) R) (y₀ := 0) ?_ isOpen_Ioo isPreconnected_Ioo ?_ ?_ ?_ ?_ ?_
  · exact Real.summable_pow_div_factorial ((R / 2) ^ 2)
  · intro k y _; exact hasDerivAt_g1 k y
  · intro k y hy
    exact norm_g2_le k (abs_le.mpr ⟨le_of_lt hy.1, le_of_lt hy.2⟩)
  · constructor <;> linarith [abs_nonneg x]
  · exact summable_g1 0
  · constructor
    · linarith [neg_abs_le x]
    · linarith [le_abs_self x]

private lemma bessel_ode (x : ℝ) : x * J0'' x + J0' x + x * J0 x = 0 := by
  have hterm : ∀ k : ℕ, x * g2 k x + g1 k x + x * g0 k x = 0 := by
    intro k
    simp only [g0, g1, g2]
    have hfact : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hkne : (Nat.factorial k : ℝ) ≠ 0 := ne_of_gt (fact_pos k)
    have hk1ne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [hfact, pow_succ, pow_succ]
    field_simp
    ring
  have hs0 : Summable (fun k => x * g0 k x) := (summable_g0 x).mul_left x
  have hs1 : Summable (fun k => g1 k x) := summable_g1 x
  have hs2 : Summable (fun k => x * g2 k x) := (summable_g2 x).mul_left x
  calc x * J0'' x + J0' x + x * J0 x
      = (∑' k : ℕ, x * g2 k x) + (∑' k : ℕ, g1 k x) + (∑' k : ℕ, x * g0 k x) := by
        simp only [J0, OMA.S_oeis_a046962.besselJ0, J0', J0'', g0, tsum_mul_left]
    _ = ∑' k : ℕ, (x * g2 k x + g1 k x + x * g0 k x) := by
        rw [← hs2.tsum_add hs1, ← (hs2.add hs1).tsum_add hs0]
    _ = 0 := by simp [hterm]

private lemma J0_one_gt_half : (1 / 2 : ℝ) < J0 1 := by
  have hsplit := (summable_g0 1).sum_add_tsum_nat_add 2
  have hsum2 : ∑ i ∈ Finset.range 2, g0 i 1 = 3 / 4 := by
    simp [Finset.sum_range_succ, g0]
    norm_num
  have htail_bound : ∀ k : ℕ, |g0 (k + 2) 1| ≤ (1 / 4 : ℝ) ^ (k + 2) := by
    intro k
    have h := norm_g0_le (k + 2) 1
    rw [Real.norm_eq_abs] at h
    have h1 : ((1 / 2 : ℝ) ^ 2) ^ (k + 2) = (1 / 4 : ℝ) ^ (k + 2) := by norm_num
    rw [h1] at h
    exact h.trans (div_le_self (by positivity) (one_le_fact (k + 2)))
  have hgeom : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ (k + 2)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 2)
  have htail_le : ∑' k : ℕ, |g0 (k + 2) 1| ≤ 1 / 12 := by
    have hle : ∑' k : ℕ, |g0 (k + 2) 1| ≤ ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 2) :=
      Summable.tsum_le_tsum htail_bound
        ((summable_g0 1).abs.comp_injective (add_left_injective 2)) hgeom
    have hval : ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 2) = 1 / 12 := by
      have hpow : (fun k : ℕ => (1 / 4 : ℝ) ^ (k + 2)) =
          fun k : ℕ => (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k := by
        funext k; rw [pow_add]; norm_num; ring
      rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    linarith
  have habs_tail : |∑' k : ℕ, g0 (k + 2) 1| ≤ 1 / 12 := by
    calc |∑' k : ℕ, g0 (k + 2) 1|
        = ‖∑' k : ℕ, g0 (k + 2) 1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖g0 (k + 2) 1‖ :=
          norm_tsum_le_tsum_norm ((summable_g0 1).norm.comp_injective (add_left_injective 2))
      _ = ∑' k : ℕ, |g0 (k + 2) 1| := by simp only [Real.norm_eq_abs]
      _ ≤ 1 / 12 := htail_le
  have htail_ge : -(1 / 12 : ℝ) ≤ ∑' k : ℕ, g0 (k + 2) 1 := (abs_le.mp habs_tail).1
  have hJ0 : J0 1 = 3 / 4 + ∑' k : ℕ, g0 (k + 2) 1 := by
    change ∑' k : ℕ, g0 k 1 = _
    linarith
  linarith

private noncomputable def u (x : ℝ) : ℝ := √x * J0 x

private noncomputable def u' (x : ℝ) : ℝ := (1 / (2 * √x)) * J0 x + √x * J0' x

private noncomputable def u'' (x : ℝ) : ℝ := -u x - u x / (4 * x ^ 2)

private lemma hasDerivAt_u {x : ℝ} (hx : 0 < x) : HasDerivAt u (u' x) x :=
  (Real.hasDerivAt_sqrt (ne_of_gt hx)).mul (hasDerivAt_J0 x)

private lemma hasDerivAt_u' {x : ℝ} (hx : 0 < x) : HasDerivAt u' (u'' x) x := by
  have hsx : 0 < √x := Real.sqrt_pos.mpr hx
  have hsx_ne : √x ≠ 0 := ne_of_gt hsx
  have hsq2 : √x ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
  have hsq4 : √x ^ 4 = x ^ 2 := by
    calc √x ^ 4 = (√x ^ 2) ^ 2 := by ring
      _ = x ^ 2 := by rw [hsq2]
  have hdenom : HasDerivAt (fun y : ℝ => 2 * √y) (2 * (1 / (2 * √x))) x :=
    (Real.hasDerivAt_sqrt (ne_of_gt hx)).const_mul 2
  have h1 : HasDerivAt (fun y : ℝ => 1 / (2 * √y))
      ((0 * (2 * √x) - 1 * (2 * (1 / (2 * √x)))) / (2 * √x) ^ 2) x :=
    (hasDerivAt_const x (1 : ℝ)).div hdenom (by positivity)
  have hterm1 := h1.mul (hasDerivAt_J0 x)
  have hterm2 := (Real.hasDerivAt_sqrt (ne_of_gt hx)).mul (hasDerivAt_J0' x)
  have hsum : HasDerivAt u'
      (((0 * (2 * √x) - 1 * (2 * (1 / (2 * √x)))) / (2 * √x) ^ 2) * J0 x +
        (1 / (2 * √x)) * J0' x + ((1 / (2 * √x)) * J0' x + √x * J0'' x)) x :=
    hterm1.add hterm2
  refine hsum.congr_deriv ?_
  have hode := bessel_ode x
  simp only [u'', u]
  have hxne : x ≠ 0 := ne_of_gt hx
  have hJ0'' : J0'' x = -(J0' x + x * J0 x) / x := by
    field_simp
    linarith
  rw [hJ0'']
  field_simp
  have h1' : √x ^ 2 = x := hsq2
  have h2' : √x ^ 4 = x ^ 2 := hsq4
  ring_nf
  rw [h2', h1']
  ring

private noncomputable def energy (x : ℝ) : ℝ := (u x) ^ 2 + (u' x) ^ 2

private lemma energy_nonneg (x : ℝ) : 0 ≤ energy x := by
  unfold energy; positivity

private lemma hasDerivAt_energy {x : ℝ} (hx : 0 < x) :
    HasDerivAt energy (-(2 * u x * u' x) / (4 * x ^ 2)) x := by
  have h1 : HasDerivAt (fun y => (u y) ^ 2) (2 * u x * u' x) x :=
    ((hasDerivAt_u hx).pow 2).congr_deriv (by ring)
  have h2 : HasDerivAt (fun y => (u' y) ^ 2) (2 * u' x * u'' x) x :=
    ((hasDerivAt_u' hx).pow 2).congr_deriv (by ring)
  refine (h1.add h2).congr_deriv ?_
  simp only [u'']
  ring

private lemma hasDerivAt_const_div (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => c / y) (-(c / x ^ 2)) x := by
  have h := (hasDerivAt_const x c).div (hasDerivAt_id x) hx
  refine h.congr_deriv ?_
  simp only [id_eq]
  ring

private lemma energy_bounds :
    ∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧ ∀ x : ℝ, 1 ≤ x → c1 ≤ energy x ∧ energy x ≤ c2 := by
  have hE1_pos : 0 < energy 1 := by
    unfold energy u
    rw [Real.sqrt_one, one_mul]
    have h1 := J0_one_gt_half
    nlinarith [sq_nonneg (u' 1)]
  refine ⟨energy 1 * Real.exp (-(1 / 4 : ℝ)), energy 1 * Real.exp (1 / 4 : ℝ),
    by positivity, by positivity, ?_⟩
  have hlo_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun y => energy y * Real.exp (-(1 / (4 * y))))
        (((u x - u' x) ^ 2 / (4 * x ^ 2)) * Real.exp (-(1 / (4 * x)))) x := by
    intro x hx0
    have hd1 : HasDerivAt energy (-(2 * u x * u' x) / (4 * x ^ 2)) x := hasDerivAt_energy hx0
    have hd2 : HasDerivAt (fun y : ℝ => -(1 / (4 * y))) (1 / (4 * x ^ 2)) x := by
      have h4 : HasDerivAt (fun y : ℝ => 4 * y) 4 x := by
        simpa using (hasDerivAt_id x).const_mul 4
      have hdiv := ((hasDerivAt_const x (1 : ℝ)).div h4 (by positivity)).neg
      refine hdiv.congr_deriv ?_
      have hxne : x ≠ 0 := ne_of_gt hx0
      field_simp
      ring
    refine (hd1.mul (hd2.exp)).congr_deriv ?_
    unfold energy
    ring
  have hhi_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun y => energy y * Real.exp (1 / (4 * y)))
        (-(((u x + u' x) ^ 2 / (4 * x ^ 2)) * Real.exp (1 / (4 * x)))) x := by
    intro x hx0
    have hd1 : HasDerivAt energy (-(2 * u x * u' x) / (4 * x ^ 2)) x := hasDerivAt_energy hx0
    have hd2 : HasDerivAt (fun y : ℝ => 1 / (4 * y)) (-(1 / (4 * x ^ 2))) x := by
      have h4 : HasDerivAt (fun y : ℝ => 4 * y) 4 x := by
        simpa using (hasDerivAt_id x).const_mul 4
      have hdiv := (hasDerivAt_const x (1 : ℝ)).div h4 (by positivity)
      refine hdiv.congr_deriv ?_
      have hxne : x ≠ 0 := ne_of_gt hx0
      field_simp
      ring
    refine (hd1.mul (hd2.exp)).congr_deriv ?_
    unfold energy
    ring
  have hlo_mono : MonotoneOn (fun x => energy x * Real.exp (-(1 / (4 * x)))) (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · intro x hx
      exact (hlo_deriv x (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hlo_deriv x (by linarith [Set.mem_Ioi.mp hx])).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hlo_deriv x (by linarith [Set.mem_Ioi.mp hx])).deriv]
      positivity
  have hhi_anti : AntitoneOn (fun x => energy x * Real.exp (1 / (4 * x))) (Set.Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) ?_ ?_ ?_
    · intro x hx
      exact (hhi_deriv x (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hhi_deriv x (by linarith [Set.mem_Ioi.mp hx])).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hhi_deriv x (by linarith [Set.mem_Ioi.mp hx])).deriv]
      have : 0 ≤ ((u x + u' x) ^ 2 / (4 * x ^ 2)) * Real.exp (1 / (4 * x)) := by positivity
      linarith
  intro x hx
  have h1mem : (1 : ℝ) ∈ Set.Ici (1 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hxmem : x ∈ Set.Ici (1 : ℝ) := hx
  constructor
  · have hle := hlo_mono h1mem hxmem hx
    have hexp : Real.exp (-(1 / (4 * x))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 < 1 / (4 * x) := by positivity
      linarith
    have hmul : energy x * Real.exp (-(1 / (4 * x))) ≤ energy x * 1 :=
      mul_le_mul_of_nonneg_left hexp (energy_nonneg x)
    have h1val : energy 1 * Real.exp (-(1 / (4 * (1 : ℝ)))) = energy 1 * Real.exp (-(1 / 4 : ℝ)) := by
      norm_num
    linarith
  · have hle := hhi_anti h1mem hxmem hx
    have hexp : 1 ≤ Real.exp (1 / (4 * x)) := by
      rw [Real.one_le_exp_iff]
      positivity
    have hmul : energy x * 1 ≤ energy x * Real.exp (1 / (4 * x)) :=
      mul_le_mul_of_nonneg_left hexp (energy_nonneg x)
    have h1val : energy 1 * Real.exp (1 / (4 * (1 : ℝ))) = energy 1 * Real.exp (1 / 4 : ℝ) := by
      norm_num
    linarith

private noncomputable def zFun (x : ℝ) : ℂ :=
  Complex.exp (((-x : ℝ) : ℂ) * Complex.I) * ((u' x : ℂ) + Complex.I * (u x : ℂ))

private noncomputable def zFun' (x : ℝ) : ℂ :=
  -Complex.exp (((-x : ℝ) : ℂ) * Complex.I) * (((u x / (4 * x ^ 2) : ℝ) : ℂ))

private lemma hasDerivAt_zFun {x : ℝ} (hx : 0 < x) : HasDerivAt zFun (zFun' x) x := by
  have h1 : HasDerivAt (fun y : ℝ => ((-y : ℝ) : ℂ) * Complex.I) (-Complex.I) x := by
    have hneg : HasDerivAt (fun y : ℝ => -y) (-1 : ℝ) x := (hasDerivAt_id x).neg
    have hof : HasDerivAt (fun y : ℝ => ((-y : ℝ) : ℂ)) ((-1 : ℝ) : ℂ) x := hneg.ofReal_comp
    simpa using hof.mul_const Complex.I
  have hexp : HasDerivAt (fun y : ℝ => Complex.exp (((-y : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((-x : ℝ) : ℂ) * Complex.I) * (-Complex.I)) x :=
    HasDerivAt.cexp h1
  have hu : HasDerivAt (fun y : ℝ => (u y : ℂ)) (u' x : ℂ) x := (hasDerivAt_u hx).ofReal_comp
  have hu' : HasDerivAt (fun y : ℝ => (u' y : ℂ)) (u'' x : ℂ) x := (hasDerivAt_u' hx).ofReal_comp
  have hvec : HasDerivAt (fun y : ℝ => (u' y : ℂ) + Complex.I * (u y : ℂ))
      ((u'' x : ℂ) + Complex.I * (u' x : ℂ)) x :=
    hu'.add (hu.const_mul Complex.I)
  refine (hexp.mul hvec).congr_deriv ?_
  simp only [zFun', u'']
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma norm_zFun_eq (x : ℝ) : ‖zFun x‖ = √(energy x) := by
  unfold zFun energy
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im]
  ring_nf

private lemma bessel_asymptotic :
    ∃ R φ C : ℝ, 0 < R ∧ 0 ≤ C ∧
      ∀ x : ℝ, 1 ≤ x → |u x - R * Real.sin (x + φ)| ≤ C / x := by
  obtain ⟨c1, c2, hc1, hc2, hE⟩ := energy_bounds
  let C : ℝ := √c2 / 4
  have hC : 0 ≤ C := by positivity
  have hz'_bound : ∀ x : ℝ, 1 ≤ x → ‖zFun' x‖ ≤ C / x ^ 2 := by
    intro x hx
    unfold zFun'
    rw [norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * x ^ 2)]
    have hu_le : |u x| ≤ √c2 := by
      have hsq : (u x) ^ 2 ≤ c2 := by
        have := (hE x hx).2
        unfold energy at this
        nlinarith [sq_nonneg (u' x)]
      calc |u x| = √((u x) ^ 2) := (Real.sqrt_sq_eq_abs (u x)).symm
        _ ≤ √c2 := Real.sqrt_le_sqrt hsq
    calc |u x| / (4 * x ^ 2) ≤ √c2 / (4 * x ^ 2) := by gcongr
      _ = C / x ^ 2 := by simp only [C]; ring
  have hz_diff : ∀ a b : ℝ, 1 ≤ a → a ≤ b → ‖zFun b - zFun a‖ ≤ C / a - C / b := by
    intro a b ha hab
    by_cases h0 : zFun b - zFun a = 0
    · rw [h0, norm_zero]
      have : C / b ≤ C / a := div_le_div_of_nonneg_left hC (by linarith) hab
      linarith
    · let d : ℂ := zFun b - zFun a
      have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr h0
      let w : ℂ := starRingEnd ℂ d / (‖d‖ : ℂ)
      have hw_norm : ‖w‖ = 1 := by
        simp only [w, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hd_pos]
        exact div_self (ne_of_gt hd_pos)
      have hdw : (d * w).re = ‖d‖ := by
        have hmul : d * starRingEnd ℂ d = ((‖d‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hcalc : d * w = ((‖d‖ : ℝ) : ℂ) := by
          simp only [w]
          rw [← mul_div_assoc, hmul]
          have hne : ((‖d‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hd_pos)
          push_cast
          field_simp
        rw [hcalc, Complex.ofReal_re]
      let h : ℝ → ℝ := fun t => ((zFun t - zFun a) * w).re + C / t
      have hderiv : ∀ t : ℝ, 1 ≤ t → HasDerivAt h ((zFun' t * w).re - C / t ^ 2) t := by
        intro t ht
        have ht0 : 0 < t := by linarith
        have hz1 : HasDerivAt (fun y => (zFun y - zFun a) * w) (zFun' t * w) t :=
          ((hasDerivAt_zFun ht0).sub_const (zFun a)).mul_const w
        have hre : HasDerivAt (fun y => ((zFun y - zFun a) * w).re) (zFun' t * w).re t :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hz1
        have hinv : HasDerivAt (fun y : ℝ => C / y) (-(C / t ^ 2)) t :=
          hasDerivAt_const_div C (ne_of_gt ht0)
        exact (hre.add hinv).congr_deriv (by ring)
      have hanti : AntitoneOn h (Set.Ici 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 1) ?_ ?_ ?_
        · intro t ht
          exact (hderiv t (Set.mem_Ici.mp ht)).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          exact (hderiv t (le_of_lt (Set.mem_Ioi.mp ht))).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          have ht1 : 1 ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
          rw [(hderiv t ht1).deriv]
          have hre_le : (zFun' t * w).re ≤ ‖zFun' t * w‖ := Complex.re_le_norm _
          have hnorm : ‖zFun' t * w‖ ≤ C / t ^ 2 := by
            rw [norm_mul, hw_norm, mul_one]
            exact hz'_bound t ht1
          linarith
      have hba : h b ≤ h a := hanti (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr (ha.trans hab)) hab
      simp only [h, sub_self, zero_mul, Complex.zero_re, zero_add] at hba
      change (d * w).re + C / b ≤ C / a at hba
      rw [hdw] at hba
      linarith
  have hcauchy : CauchySeq (fun n : ℕ => zFun ((n : ℝ) + 1)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hstep : ∀ p q : ℕ, N ≤ p → p ≤ q → ‖zFun ((q : ℝ) + 1) - zFun ((p : ℝ) + 1)‖ < ε := by
      intro p q hp hpq
      have hp1 : (1 : ℝ) ≤ (p : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p]
      have hle : (p : ℝ) + 1 ≤ (q : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hpq 1
      have h1 := hz_diff ((p : ℝ) + 1) ((q : ℝ) + 1) hp1 hle
      have h2 : 0 ≤ C / ((q : ℝ) + 1) := by positivity
      have h3 : C / ((p : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have hNp : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        have hCε : C < ε * (N : ℝ) := by
          have := (div_lt_iff₀ hε).mp hN
          linarith
        nlinarith
      linarith
    rcases le_total m n with hmn | hnm
    · rw [norm_sub_rev]
      exact hstep m n hm hmn
    · exact hstep n m hn hnm
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hL_bound : ∀ x : ℝ, 1 ≤ x → ‖L - zFun x‖ ≤ C / x := by
    intro x hx
    have htend : Filter.Tendsto (fun n : ℕ => ‖zFun ((n : ℝ) + 1) - zFun x‖)
        Filter.atTop (nhds ‖L - zFun x‖) :=
      (hL.sub_const (zFun x)).norm
    refine le_of_tendsto htend ?_
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil x)] with n hn
    have hxn : x ≤ (n : ℝ) + 1 := by
      have : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
      have : (Nat.ceil x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h1 := hz_diff x ((n : ℝ) + 1) hx hxn
    have h2 : 0 ≤ C / ((n : ℝ) + 1) := by positivity
    linarith
  have hL_norm_ge : √c1 ≤ ‖L‖ := by
    have htend : Filter.Tendsto (fun n : ℕ => ‖zFun ((n : ℝ) + 1)‖) Filter.atTop (nhds ‖L‖) :=
      hL.norm
    refine ge_of_tendsto htend ?_
    refine Filter.Eventually.of_forall (fun n => ?_)
    rw [norm_zFun_eq]
    exact Real.sqrt_le_sqrt (hE ((n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n])).1
  have hR_pos : 0 < ‖L‖ := lt_of_lt_of_le (Real.sqrt_pos.mpr hc1) hL_norm_ge
  refine ⟨‖L‖, Complex.arg L, C, hR_pos, hC, ?_⟩
  intro x hx
  have hexp_mul : Complex.exp ((x : ℂ) * Complex.I) * (L - zFun x) =
      ((‖L‖ : ℝ) : ℂ) * Complex.exp (((x + Complex.arg L : ℝ) : ℂ) * Complex.I) -
        ((u' x : ℂ) + Complex.I * (u x : ℂ)) := by
    have hLpol : L = ((‖L‖ : ℝ) : ℂ) * Complex.exp ((Complex.arg L : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I L).symm
    have hcancel : Complex.exp ((x : ℂ) * Complex.I) *
        Complex.exp (((-x : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      push_cast
      ring_nf
      exact Complex.exp_zero
    have hcombine : Complex.exp ((x : ℂ) * Complex.I) *
        Complex.exp ((Complex.arg L : ℂ) * Complex.I) =
        Complex.exp (((x + Complex.arg L : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    unfold zFun
    rw [mul_sub, ← mul_assoc, hcancel, one_mul]
    conv_lhs => rw [hLpol]
    rw [← mul_assoc, mul_comm (Complex.exp ((x : ℂ) * Complex.I)) ((‖L‖ : ℝ) : ℂ),
      mul_assoc, hcombine]
  have him : (Complex.exp ((x : ℂ) * Complex.I) * (L - zFun x)).im =
      ‖L‖ * Real.sin (x + Complex.arg L) - u x := by
    rw [hexp_mul]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_im, Complex.add_im, Complex.I_re, Complex.I_im]
    ring
  have habs_im : |u x - ‖L‖ * Real.sin (x + Complex.arg L)| ≤
      ‖Complex.exp ((x : ℂ) * Complex.I) * (L - zFun x)‖ := by
    rw [← abs_neg, neg_sub, ← him]
    exact Complex.abs_im_le_norm _
  calc |u x - ‖L‖ * Real.sin (x + Complex.arg L)|
      ≤ ‖Complex.exp ((x : ℂ) * Complex.I) * (L - zFun x)‖ := habs_im
    _ = ‖L - zFun x‖ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    _ ≤ C / x := hL_bound x hx

private lemma sin_one_gt : (7 / 10 : ℝ) < Real.sin 1 := by
  have hpi4 : Real.pi / 4 < 1 := by linarith [Real.pi_lt_four]
  have h1pi2 : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hlt : Real.sin (Real.pi / 4) < Real.sin 1 := by
    refine Real.strictMonoOn_sin ?_ ?_ hpi4
    · constructor <;> linarith [Real.pi_pos]
    · constructor <;> linarith [Real.pi_pos]
  rw [Real.sin_pi_div_four] at hlt
  have hsqrt : (7 / 5 : ℝ) < √2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma exists_large_sin_ge (θ : ℝ) :
    (1 / 4 : ℝ) ≤ |Real.sin θ| ∨ (1 / 4 : ℝ) ≤ |Real.sin (θ + 1)| := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have hcos_sq : (9 / 16 : ℝ) < (Real.cos θ) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq θ
    have hsin_sq : (Real.sin θ) ^ 2 < 1 / 16 := by
      have : |Real.sin θ| ^ 2 < (1 / 4 : ℝ) ^ 2 := by nlinarith [abs_nonneg (Real.sin θ)]
      rw [sq_abs] at this
      linarith
    linarith
  have hcos_gt : (3 / 4 : ℝ) < |Real.cos θ| := by
    have hsq : (3 / 4 : ℝ) ^ 2 < |Real.cos θ| ^ 2 := by
      rw [sq_abs]; linarith
    nlinarith [abs_nonneg (Real.cos θ)]
  have hsin1 : (7 / 10 : ℝ) < |Real.sin 1| :=
    lt_of_lt_of_le sin_one_gt (le_abs_self _)
  have hadd : Real.cos θ * Real.sin 1 = Real.sin (θ + 1) - Real.sin θ * Real.cos 1 := by
    rw [Real.sin_add]; ring
  have hle : |Real.cos θ| * |Real.sin 1| < 1 / 2 := by
    rw [← abs_mul, hadd]
    have htri := abs_sub (Real.sin (θ + 1)) (Real.sin θ * Real.cos 1)
    have hcos1 : |Real.cos 1| ≤ 1 := Real.abs_cos_le_one 1
    have hmul : |Real.sin θ * Real.cos 1| ≤ |Real.sin θ| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hcos1
    linarith
  have hgt : (21 / 40 : ℝ) < |Real.cos θ| * |Real.sin 1| := by
    have : (3 / 4 : ℝ) * (7 / 10 : ℝ) < |Real.cos θ| * |Real.sin 1| := by
      nlinarith [abs_nonneg (Real.cos θ), abs_nonneg (Real.sin 1)]
    linarith
  linarith

private lemma exists_next_record (R φ C : ℝ) (hR : 0 < R) (hC : 0 ≤ C)
    (hasymp : ∀ x : ℝ, 1 ≤ x → |u x - R * Real.sin (x + φ)| ≤ C / x)
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, N < m ∧ 0 < |J0 (m : ℝ)| ∧ |J0 (m : ℝ)| < ε := by
  obtain ⟨M1, hM1⟩ := exists_nat_gt (8 * C / R)
  obtain ⟨M2, hM2⟩ := exists_nat_gt (((R + C) / ε) ^ 2)
  let m0 : ℕ := max (max (N + 1) 1) (max M1 M2)
  have hm0_gt : N < m0 := by omega
  have hm0_pos : 1 ≤ m0 := by omega
  have hm0_M1 : M1 ≤ m0 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm0_M2 : M2 ≤ m0 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hpick : ∃ m : ℕ, (m = m0 ∨ m = m0 + 1) ∧ (1 / 4 : ℝ) ≤ |Real.sin ((m : ℝ) + φ)| := by
    rcases exists_large_sin_ge ((m0 : ℝ) + φ) with h | h
    · exact ⟨m0, Or.inl rfl, h⟩
    · refine ⟨m0 + 1, Or.inr rfl, ?_⟩
      push_cast
      simpa [add_assoc, add_comm, add_left_comm] using h
  obtain ⟨m, hm_eq, hsin_ge⟩ := hpick
  have hm_ge : m0 ≤ m := by rcases hm_eq with rfl | rfl <;> omega
  have hm_N : N < m := lt_of_lt_of_le hm0_gt hm_ge
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans hm0_pos hm_ge
  have hmp : (0 : ℝ) < (m : ℝ) := by linarith
  have hsqrt_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hmp
  have hCm : C / (m : ℝ) < R / 8 := by
    have h1 : 8 * C / R < (m : ℝ) := by
      have : (M1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans hm0_M1 hm_ge
      linarith
    have h2 : 8 * C < R * (m : ℝ) := by
      have := (div_lt_iff₀ hR).mp h1
      linarith
    rw [div_lt_div_iff₀ hmp (by norm_num : (0 : ℝ) < 8)]
    linarith
  have ha := hasymp (m : ℝ) hm1
  have hu_ge : R / 8 < |u (m : ℝ)| := by
    have h1 : |R * Real.sin ((m : ℝ) + φ)| - |u (m : ℝ)| ≤
        |u (m : ℝ) - R * Real.sin ((m : ℝ) + φ)| := by
      rw [abs_sub_comm]
      exact abs_sub_abs_le_abs_sub _ _
    rw [abs_mul, abs_of_pos hR] at h1
    nlinarith
  have hu_le : |u (m : ℝ)| ≤ R + C := by
    have h1 : |u (m : ℝ)| - |R * Real.sin ((m : ℝ) + φ)| ≤
        |u (m : ℝ) - R * Real.sin ((m : ℝ) + φ)| :=
      abs_sub_abs_le_abs_sub _ _
    rw [abs_mul, abs_of_pos hR] at h1
    have hsin1 : |Real.sin ((m : ℝ) + φ)| ≤ 1 := Real.abs_sin_le_one _
    have hCm_le : C / (m : ℝ) ≤ C := div_le_self hC hm1
    nlinarith
  have hu_eq : |u (m : ℝ)| = √(m : ℝ) * |J0 (m : ℝ)| := by
    unfold u
    rw [abs_mul, abs_of_pos hsqrt_pos]
  refine ⟨m, hm_N, ?_, ?_⟩
  · have hpos : 0 < √(m : ℝ) * |J0 (m : ℝ)| := by rw [← hu_eq]; linarith
    exact (mul_pos_iff_of_pos_left hsqrt_pos).mp hpos
  · have hsqrt_gt : (R + C) / ε < √(m : ℝ) := by
      have hsq : ((R + C) / ε) ^ 2 < (m : ℝ) := by
        have : (M2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans hm0_M2 hm_ge
        linarith
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (R + C) / ε)]
      exact Real.sqrt_lt_sqrt (by positivity) hsq
    have hmul : R + C < ε * √(m : ℝ) := by
      have := (div_lt_iff₀ hε).mp hsqrt_gt
      linarith
    have h1 : √(m : ℝ) * |J0 (m : ℝ)| < ε * √(m : ℝ) := by
      rw [← hu_eq]; linarith
    nlinarith

private lemma seqA_props (R φ C : ℝ) (hR : 0 < R) (hC : 0 ≤ C)
    (hasymp : ∀ x : ℝ, 1 ≤ x → |u x - R * Real.sin (x + φ)| ≤ C / x) :
    ∀ n : ℕ, 1 ≤ seqA n ∧ 0 < |J0 (seqA n : ℝ)| ∧
      seqA n < seqA (n + 1) ∧ |J0 (seqA (n + 1) : ℝ)| < |J0 (seqA n : ℝ)| := by
  have hbase : ∀ n : ℕ, 1 ≤ seqA n ∧ 0 < |J0 (seqA n : ℝ)| := by
    intro n
    induction n with
    | zero =>
      simp only [seqA, OMA.S_oeis_a046962.a046962, Nat.cast_one]
      refine ⟨le_rfl, ?_⟩
      have := J0_one_gt_half
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    | succ n ih =>
      obtain ⟨hge, hpos⟩ := ih
      let S : Set ℕ := {m : ℕ | seqA n < m ∧ 0 < |J0 (m : ℝ)| ∧ |J0 (m : ℝ)| < |J0 (seqA n : ℝ)|}
      have hne : S.Nonempty := exists_next_record R φ C hR hC hasymp (seqA n) hpos
      have hmem : sInf S ∈ S := Nat.sInf_mem hne
      have hsucc : seqA (n + 1) = sInf S := rfl
      have hlt : seqA n < sInf S := hmem.1
      rw [hsucc]
      exact ⟨by omega, hmem.2.1⟩
  intro n
  obtain ⟨hge, hpos⟩ := hbase n
  let S : Set ℕ := {m : ℕ | seqA n < m ∧ 0 < |J0 (m : ℝ)| ∧ |J0 (m : ℝ)| < |J0 (seqA n : ℝ)|}
  have hne : S.Nonempty := exists_next_record R φ C hR hC hasymp (seqA n) hpos
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  have hsucc : seqA (n + 1) = sInf S := rfl
  rw [hsucc]
  exact ⟨hge, hpos, hmem.1, hmem.2.2⟩

private lemma sin_nat_ne_zero {d : ℕ} (hd : 0 < d) : Real.sin (d : ℝ) ≠ 0 := by
  intro h
  rw [Real.sin_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  have hk0 : k ≠ 0 := by
    intro h0
    subst h0
    simp only [Int.cast_zero, zero_mul] at hk
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    linarith
  have hrat : Real.pi = (((d : ℚ) / (k : ℚ) : ℚ) : ℝ) := by
    push_cast
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
    field_simp
    linarith
  exact irrational_pi ⟨(d : ℚ) / (k : ℚ), hrat.symm⟩

private lemma exists_small_sin_arith {d : ℕ} (hd : 0 < d) (θ0 : ℝ) (K : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, K ≤ k ∧ |Real.sin (θ0 + (k : ℝ) * (d : ℝ))| < η := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * Real.pi / η)
  have hM_pos : 0 < M := by
    by_contra h
    push Not at h
    have hM0 : M = 0 := Nat.eq_zero_of_le_zero h
    subst hM0
    have : (0 : ℝ) < 2 * Real.pi / η := div_pos (by linarith [Real.pi_pos]) hη
    simp only [Nat.cast_zero] at hM
    linarith
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
  let f : Fin (M + 1) → Fin M := fun i =>
    ⟨Nat.floor ((M : ℝ) * Int.fract ((i : ℝ) * (d : ℝ) / (2 * Real.pi))), by
      have hf1 : Int.fract ((i : ℝ) * (d : ℝ) / (2 * Real.pi)) < 1 := Int.fract_lt_one _
      have hM_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      have hmul : (M : ℝ) * Int.fract ((i : ℝ) * (d : ℝ) / (2 * Real.pi)) < (M : ℝ) := by
        nlinarith
      exact (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg _))).mpr hmul⟩
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)) := by simp
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hordered : ∃ p q : ℕ, p < q ∧
      Nat.floor ((M : ℝ) * Int.fract ((p : ℝ) * (d : ℝ) / (2 * Real.pi))) =
      Nat.floor ((M : ℝ) * Int.fract ((q : ℝ) * (d : ℝ) / (2 * Real.pi))) := by
    have hval : (f i).1 = (f j).1 := congrArg Fin.val hfeq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨i.1, j.1, hlt, hval⟩
    · exact ⟨j.1, i.1, hgt, hval.symm⟩
  obtain ⟨p, q, hpq, hfl⟩ := hordered
  let step : ℕ := q - p
  have hstep_pos : 0 < step := Nat.sub_pos_of_lt hpq
  let fp : ℝ := Int.fract ((p : ℝ) * (d : ℝ) / (2 * Real.pi))
  let fq : ℝ := Int.fract ((q : ℝ) * (d : ℝ) / (2 * Real.pi))
  have hdiff_fract : |fq - fp| < 1 / (M : ℝ) := by
    have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have h1 : (Nat.floor ((M : ℝ) * fp) : ℝ) ≤ (M : ℝ) * fp :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg _))
    have h2 : (M : ℝ) * fp < (Nat.floor ((M : ℝ) * fp) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (Nat.floor ((M : ℝ) * fq) : ℝ) ≤ (M : ℝ) * fq :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg _))
    have h4 : (M : ℝ) * fq < (Nat.floor ((M : ℝ) * fq) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfl' : (Nat.floor ((M : ℝ) * fp) : ℝ) = (Nat.floor ((M : ℝ) * fq) : ℝ) := by
      dsimp only [fp, fq]
      exact_mod_cast hfl
    have habs : |(M : ℝ) * (fq - fp)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith
    rw [abs_mul, abs_of_pos hMp] at habs
    rw [lt_div_iff₀ hMp]
    linarith
  let m : ℤ := ⌊(p : ℝ) * (d : ℝ) / (2 * Real.pi)⌋ - ⌊(q : ℝ) * (d : ℝ) / (2 * Real.pi)⌋
  let α : ℝ := (step : ℝ) * (d : ℝ) + (m : ℝ) * (2 * Real.pi)
  have hα_eq : α = (2 * Real.pi) * (fq - fp) := by
    simp only [α, fq, fp, Int.fract, m, step]
    rw [Nat.cast_sub (le_of_lt hpq)]
    push_cast
    field_simp [ne_of_gt h2pi_pos]
    ring
  have hα_lt : |α| < η := by
    rw [hα_eq, abs_mul, abs_of_pos h2pi_pos]
    have h1 : (2 * Real.pi) * |fq - fp| < (2 * Real.pi) * (1 / (M : ℝ)) :=
      mul_lt_mul_of_pos_left hdiff_fract h2pi_pos
    rw [mul_one_div] at h1
    have h2 : 2 * Real.pi / (M : ℝ) < η := by
      have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      rw [div_lt_iff₀ hMp]
      have := (div_lt_iff₀ hη).mp hM
      linarith
    linarith
  have hα_ne : α ≠ 0 := by
    intro h0
    have hm0 : m ≠ 0 := by
      intro hm
      have h0' : (step : ℝ) * (d : ℝ) + (m : ℝ) * (2 * Real.pi) = 0 := h0
      rw [hm] at h0'
      simp only [Int.cast_zero, zero_mul, add_zero] at h0'
      have hsd : (0 : ℝ) < (step : ℝ) * (d : ℝ) := by
        exact_mod_cast Nat.mul_pos hstep_pos hd
      linarith
    have hrat : Real.pi = (((-(step * d : ℤ) : ℚ) / ((2 * m : ℤ) : ℚ) : ℚ) : ℝ) := by
      push_cast
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
      field_simp
      linarith [show (step : ℝ) * (d : ℝ) + (m : ℝ) * (2 * Real.pi) = 0 from h0]
    exact irrational_pi ⟨(-(step * d : ℤ) : ℚ) / ((2 * m : ℤ) : ℚ), hrat.symm⟩
  let y0 : ℝ := θ0 + (K : ℝ) * (d : ℝ)
  have hex : ∃ (r : ℕ) (n : ℤ), |y0 + (r : ℝ) * α - (n : ℝ) * (2 * Real.pi)| ≤ |α| := by
    rcases lt_or_gt_of_ne hα_ne with hneg | hpos
    · let n : ℤ := ⌊y0 / (2 * Real.pi)⌋
      have hyn : (n : ℝ) * (2 * Real.pi) ≤ y0 := by
        have := Int.floor_le (y0 / (2 * Real.pi))
        exact (le_div_iff₀ h2pi_pos).mp this
      let r : ℕ := Nat.floor ((y0 - (n : ℝ) * (2 * Real.pi)) / (-α))
      refine ⟨r, n, ?_⟩
      have hma : 0 < -α := by linarith
      have hr1 : (r : ℝ) ≤ (y0 - (n : ℝ) * (2 * Real.pi)) / (-α) :=
        Nat.floor_le (div_nonneg (by linarith) (le_of_lt hma))
      have hr2 : (y0 - (n : ℝ) * (2 * Real.pi)) / (-α) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlo : 0 ≤ y0 + (r : ℝ) * α - (n : ℝ) * (2 * Real.pi) := by
        have := (le_div_iff₀ hma).mp hr1
        linarith
      have hhi : y0 + (r : ℝ) * α - (n : ℝ) * (2 * Real.pi) < -α := by
        have := (div_lt_iff₀ hma).mp hr2
        linarith
      rw [abs_of_nonneg hlo, abs_of_neg hneg]
      linarith
    · let n : ℤ := ⌈y0 / (2 * Real.pi)⌉
      have hyn : y0 ≤ (n : ℝ) * (2 * Real.pi) := by
        have := Int.le_ceil (y0 / (2 * Real.pi))
        exact (div_le_iff₀ h2pi_pos).mp this
      let r : ℕ := Nat.floor (((n : ℝ) * (2 * Real.pi) - y0) / α)
      refine ⟨r, n, ?_⟩
      have hr1 : (r : ℝ) ≤ ((n : ℝ) * (2 * Real.pi) - y0) / α :=
        Nat.floor_le (div_nonneg (by linarith) (le_of_lt hpos))
      have hr2 : ((n : ℝ) * (2 * Real.pi) - y0) / α < (r : ℝ) + 1 := Nat.lt_floor_add_one _
      have hhi : y0 + (r : ℝ) * α - (n : ℝ) * (2 * Real.pi) ≤ 0 := by
        have := (le_div_iff₀ hpos).mp hr1
        linarith
      have hlo : -α < y0 + (r : ℝ) * α - (n : ℝ) * (2 * Real.pi) := by
        have := (div_lt_iff₀ hpos).mp hr2
        linarith
      rw [abs_of_nonpos hhi, abs_of_pos hpos]
      linarith
  obtain ⟨r, n, hrn⟩ := hex
  refine ⟨K + r * step, Nat.le_add_right K (r * step), ?_⟩
  have hshift : θ0 + ((K + r * step : ℕ) : ℝ) * (d : ℝ) =
      (y0 + (r : ℝ) * α - (n : ℝ) * (2 * Real.pi)) + ((n - (r : ℤ) * m : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [y0, α]
    push_cast
    ring
  rw [hshift, Real.sin_add_int_mul_two_pi]
  exact lt_of_le_of_lt (Real.abs_sin_le_abs.trans hrn) hα_lt

private lemma main_false :
    ¬ (∀ n : ℕ, 16 < n → seqA n + seqA (n - 2) = 2 * seqA (n - 1)) := by
  intro hconj
  obtain ⟨R, φ, C, hR, hC, hasymp⟩ := bessel_asymptotic
  have hprops := seqA_props R φ C hR hC hasymp
  let a0 : ℕ := seqA 15
  have ha15_lt : seqA 15 < seqA 16 := (hprops 15).2.2.1
  let d : ℕ := seqA 16 - seqA 15
  have hd_pos : 0 < d := Nat.sub_pos_of_lt ha15_lt
  have harith : ∀ k : ℕ, seqA (15 + k) = a0 + k * d := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => simp [a0]
      | 1 =>
        show seqA 16 = seqA 15 + 1 * (seqA 16 - seqA 15)
        omega
      | k + 2 =>
        have hstep := hconj (15 + (k + 2)) (by omega)
        have h1 : 15 + (k + 2) - 2 = 15 + k := by omega
        have h2 : 15 + (k + 2) - 1 = 15 + (k + 1) := by omega
        rw [h1, h2, ih k (by omega), ih (k + 1) (by omega)] at hstep
        have : seqA (15 + (k + 2)) + (a0 + k * d) = 2 * (a0 + (k + 1) * d) := hstep
        linarith
  let δ : ℝ := |Real.sin (d : ℝ)|
  have hδ_pos : 0 < δ := abs_pos.mpr (sin_nat_ne_zero hd_pos)
  have hδ_le : δ ≤ 1 := Real.abs_sin_le_one (d : ℝ)
  obtain ⟨K1, hK1⟩ := exists_nat_gt (16 * C / (R * δ))
  let K : ℕ := max K1 1
  obtain ⟨k, hkK, hsin_small⟩ :=
    exists_small_sin_arith hd_pos ((a0 : ℝ) + φ) K (by positivity : (0 : ℝ) < δ / 8)
  let xk : ℝ := (seqA (15 + k) : ℝ)
  let xk1 : ℝ := (seqA (15 + k + 1) : ℝ)
  have hxk_eq : xk = (a0 : ℝ) + (k : ℝ) * (d : ℝ) := by
    simp only [xk, harith k]
    push_cast
    ring
  have hxk1_eq : xk1 = xk + (d : ℝ) := by
    have : 15 + k + 1 = 15 + (k + 1) := by omega
    simp only [xk1, this, harith (k + 1), hxk_eq]
    push_cast
    ring
  have hxk_ge1 : 1 ≤ xk := by
    dsimp only [xk]
    exact_mod_cast (hprops (15 + k)).1
  have hxk1_ge1 : 1 ≤ xk1 := by
    dsimp only [xk1]
    exact_mod_cast (hprops (15 + k + 1)).1
  have hxk_ge_d : (d : ℝ) ≤ xk := by
    rw [hxk_eq]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_right K1 1) hkK
    nlinarith
  have hxk_gt_K1 : 16 * C / (R * δ) < xk := by
    have hk1 : (K1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_left K1 1) hkK
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    rw [hxk_eq]
    nlinarith
  have hC_xk : C / xk < R * δ / 16 := by
    have h1 : 16 * C < R * δ * xk := by
      have := (div_lt_iff₀ (mul_pos hR hδ_pos)).mp hxk_gt_K1
      linarith
    rw [div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 16)]
    linarith
  have hC_xk1 : C / xk1 < R * δ / 16 := by
    have hle : C / xk1 ≤ C / xk := by
      refine div_le_div_of_nonneg_left hC (by linarith) ?_
      rw [hxk1_eq]
      linarith
    linarith
  let θk : ℝ := xk + φ
  have hsin_θk : |Real.sin θk| < δ / 8 := by
    have hθ : θk = (a0 : ℝ) + φ + (k : ℝ) * (d : ℝ) := by
      dsimp only [θk]
      rw [hxk_eq]
      ring
    rw [hθ]
    exact hsin_small
  have hcos_θk : (7 / 8 : ℝ) < |Real.cos θk| := by
    have hsin_lt : |Real.sin θk| < 1 / 8 := by linarith
    have hsin_sq : (Real.sin θk) ^ 2 < 1 / 64 := by
      have : |Real.sin θk| ^ 2 < (1 / 8 : ℝ) ^ 2 := by nlinarith [abs_nonneg (Real.sin θk)]
      rw [sq_abs] at this
      linarith
    have hcos_sq : (49 / 64 : ℝ) < (Real.cos θk) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θk]
    have hsq : (7 / 8 : ℝ) ^ 2 < |Real.cos θk| ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (Real.cos θk)]
  have hsin_θk1 : (3 / 4 : ℝ) * δ < |Real.sin (xk1 + φ)| := by
    have hθ1 : xk1 + φ = θk + (d : ℝ) := by simp only [θk, hxk1_eq]; ring
    rw [hθ1, Real.sin_add]
    have htri : |Real.cos θk * Real.sin (d : ℝ)| - |Real.sin θk * Real.cos (d : ℝ)| ≤
        |Real.sin θk * Real.cos (d : ℝ) + Real.cos θk * Real.sin (d : ℝ)| := by
      have := abs_sub_abs_le_abs_sub (Real.cos θk * Real.sin (d : ℝ))
        (-(Real.sin θk * Real.cos (d : ℝ)))
      simpa [sub_neg_eq_add, add_comm, abs_neg] using this
    rw [abs_mul, abs_mul] at htri
    have hcosd : |Real.cos (d : ℝ)| ≤ 1 := Real.abs_cos_le_one (d : ℝ)
    have h1 : |Real.sin θk| * |Real.cos (d : ℝ)| ≤ δ / 8 := by
      have := mul_le_mul_of_nonneg_left hcosd (abs_nonneg (Real.sin θk))
      linarith
    have h2 : (7 / 8 : ℝ) * δ < |Real.cos θk| * δ := by nlinarith
    linarith
  have huk_ub : |u xk| < (3 / 16 : ℝ) * R * δ := by
    have h1 := hasymp xk hxk_ge1
    have h2 : |u xk| - |R * Real.sin θk| ≤ |u xk - R * Real.sin θk| :=
      abs_sub_abs_le_abs_sub _ _
    rw [abs_mul, abs_of_pos hR] at h2
    nlinarith
  have huk1_lb : (11 / 16 : ℝ) * R * δ < |u xk1| := by
    have h1 := hasymp xk1 hxk1_ge1
    have h2 : |R * Real.sin (xk1 + φ)| - |u xk1| ≤ |u xk1 - R * Real.sin (xk1 + φ)| := by
      rw [abs_sub_comm]
      exact abs_sub_abs_le_abs_sub _ _
    rw [abs_mul, abs_of_pos hR] at h2
    nlinarith
  have hsqrt_ratio : √xk1 < 2 * √xk := by
    have hle : xk1 ≤ 2 * xk := by rw [hxk1_eq]; linarith
    have hlt : xk1 < 4 * xk := by linarith
    have h4 : √(4 * xk) = 2 * √xk := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      have : √(4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]
    rw [← h4]
    exact Real.sqrt_lt_sqrt (by linarith) hlt
  have hsqrt_xk : 0 < √xk := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_xk1 : 0 < √xk1 := Real.sqrt_pos.mpr (by linarith)
  have hJ0_xk : |J0 xk| < (3 / 16 : ℝ) * (R * δ / √xk) := by
    have hu_eq : |u xk| = √xk * |J0 xk| := by unfold u; rw [abs_mul, abs_of_pos hsqrt_xk]
    have h1 : |J0 xk| < ((3 / 16 : ℝ) * R * δ) / √xk := by
      rw [lt_div_iff₀ hsqrt_xk, mul_comm]
      linarith
    have h2 : ((3 / 16 : ℝ) * R * δ) / √xk = (3 / 16 : ℝ) * (R * δ / √xk) := by ring
    linarith
  have hJ0_xk1 : (11 / 32 : ℝ) * (R * δ / √xk) < |J0 xk1| := by
    have hu_eq : |u xk1| = √xk1 * |J0 xk1| := by unfold u; rw [abs_mul, abs_of_pos hsqrt_xk1]
    have h1 : ((11 / 16 : ℝ) * R * δ) / √xk1 < |J0 xk1| := by
      rw [div_lt_iff₀ hsqrt_xk1, mul_comm]
      linarith
    have h2 : ((11 / 32 : ℝ) * R * δ) / √xk < ((11 / 16 : ℝ) * R * δ) / √xk1 := by
      rw [div_lt_div_iff₀ hsqrt_xk hsqrt_xk1]
      have hpos : 0 < (11 / 32 : ℝ) * R * δ := by positivity
      have hmul : (11 / 32 : ℝ) * R * δ * √xk1 < (11 / 32 : ℝ) * R * δ * (2 * √xk) :=
        mul_lt_mul_of_pos_left hsqrt_ratio hpos
      linarith
    have h3 : ((11 / 32 : ℝ) * R * δ) / √xk = (11 / 32 : ℝ) * (R * δ / √xk) := by ring
    linarith
  have hdec : |J0 xk1| < |J0 xk| := (hprops (15 + k)).2.2.2
  have hpos_rhs : 0 < R * δ / √xk := by positivity
  linarith

end OMA.OEISA046962

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a046962.main) := by
  exact OMA.OEISA046962.main_false
