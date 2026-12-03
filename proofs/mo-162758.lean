import OMAStatements.S_mo_162758

/-!
Two centered Gaussian laws on real ℓ² use the same variances, with one
covariance basis rotated by 45 degrees in every coordinate pair. Permuting
the rotated basis leaves the two original-coordinate marginals equal within
each pair. The reference measure instead puts asymptotically opposite mass
on the same intervals, yielding the obstruction by Borel–Cantelli.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace GaussianMarginalObstruction

variable {X : Type*} [MeasurableSpace X]

private theorem tendsto_measure_zero_of_null_limsup
    (ν : Measure X) [IsFiniteMeasure ν] (A : ℕ → Set X)
    (hA : ∀ n, MeasurableSet (A n)) (hnull : ν (Filter.limsup A atTop) = 0) :
    Tendsto (fun n => ν (A n)) atTop (𝓝 0) := by
  let tail (n : ℕ) := ⋃ i : {i : ℕ // n ≤ i}, A i
  have hmeas (n : ℕ) : MeasurableSet (tail n) :=
    MeasurableSet.iUnion (fun i => hA i)
  have hanti : Antitone tail := by
    intro n m hnm x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨i.1,hnm.trans i.2⟩,hi⟩
  have hi : (⋂ n, tail n) = Filter.limsup A atTop := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    change (⋂ n, tail n) = ⋂ n : ℕ, ⋃ i, ⋃ (_ : i ≥ n), A i
    simp only [tail, iUnion_subtype]
  have ht := tendsto_measure_iInter_atTop
    (μ := ν) (fun n => (hmeas n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hi,hnull] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) (fun n => measure_mono ?_)
  exact subset_iUnion (fun i : {i : ℕ // n ≤ i} => A i) ⟨n,le_rfl⟩

/-- Summably rare events remain asymptotically rare under a finite
absolutely continuous measure. -/
theorem tendsto_measure_zero_of_summable
    (μ ν : Measure X) [IsFiniteMeasure ν] (hν : ν ≪ μ)
    (A : ℕ → Set X) (hA : ∀ n, MeasurableSet (A n)) (hrare : (∑' n, μ (A n)) ≠ ∞) :
    Tendsto (fun n => ν (A n)) atTop (𝓝 0) :=
  tendsto_measure_zero_of_null_limsup ν A hA
    (hν (measure_limsup_atTop_eq_zero hrare))

/-- A probability measure that gives the two events equal mass at every
index cannot be absolutely continuous with respect to a measure under
which the first events and the complements of the second are summably rare. -/
theorem not_absolutelyContinuous_of_equal_marginals
    (μ ν : Measure X) [IsProbabilityMeasure ν] (A B : ℕ → Set X)
    (hA : ∀ n, MeasurableSet (A n)) (hB : ∀ n, MeasurableSet (B n))
    (hrareA : (∑' n, μ (A n)) ≠ ∞) (hrareB : (∑' n, μ (B n)ᶜ) ≠ ∞)
    (heq : ∀ n, ν (A n) = ν (B n)) : ¬ ν ≪ μ := by
  intro hν
  have ha := tendsto_measure_zero_of_summable μ ν hν A hA hrareA
  have hb := tendsto_measure_zero_of_summable μ ν hν (fun n => (B n)ᶜ)
    (fun n => (hB n).compl) hrareB
  have hsum : Tendsto (fun n => ν (A n) + ν (B n)ᶜ) atTop (𝓝 0) := by
    simpa only [zero_add] using ha.add hb
  have hc : (fun n => ν (A n) + ν (B n)ᶜ) = fun _ => (1 : ℝ≥0∞) := by
    funext n
    rw [heq n, measure_add_measure_compl (hB n), measure_univ]
  rw [hc] at hsum
  exact zero_ne_one (tendsto_nhds_unique hsum tendsto_const_nhds)

section HilbertSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private theorem variance_centered_inner (ν : Measure E) [IsGaussian ν]
    (hcenter : (∫ x, x ∂ν) = 0) (u : E) :
    Var[innerSL ℝ u; ν] = ⟪covarianceOperator ν u, u⟫_ℝ := by
  rw [variance_eq_sub (IsGaussian.memLp_dual ν (innerSL ℝ u) 2 (by norm_num)),
    IsGaussian.integral_dual, hcenter, map_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero,
    covarianceOperator_inner (IsGaussian.memLp_two_id (μ := ν))]
  simp only [Pi.pow_apply, innerSL_apply_apply, pow_two]

/-- Equal-norm rotations of a pair of orthogonal covariance eigenvectors
give the same one-dimensional marginal of a centered Gaussian. -/
theorem map_add_eq_map_sub (ν : Measure E) [IsGaussian ν]
    (hcenter : (∫ x, x ∂ν) = 0) (u v : E) (s t c : ℝ)
    (hu : covarianceOperator ν u = s • u) (hv : covarianceOperator ν v = t • v)
    (huv : ⟪u, v⟫_ℝ = 0) :
    ν.map (innerSL ℝ (c • (u + v))) = ν.map (innerSL ℝ (c • (u - v))) := by
  rw [IsGaussian.map_eq_gaussianReal, IsGaussian.map_eq_gaussianReal,
    IsGaussian.integral_dual, IsGaussian.integral_dual, hcenter, map_zero, map_zero,
    variance_centered_inner ν hcenter, variance_centered_inner ν hcenter]
  have hvu : ⟪v, u⟫_ℝ = 0 := (real_inner_comm u v).trans huv
  have hsame :
      ⟪covarianceOperator ν (c • (u + v)), c • (u + v)⟫_ℝ =
        ⟪covarianceOperator ν (c • (u - v)), c • (u - v)⟫_ℝ := by
    simp only [map_smul, map_add, map_sub, hu, hv, real_inner_smul_left, real_inner_smul_right,
      inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, huv, hvu]
    ring
  rw [hsame]

/-- The two marginals give an obstruction if the reference measure puts
asymptotically opposite mass on the same scalar intervals. -/
theorem not_absolutelyContinuous_of_rotated_eigenpairs
    (μ ν : Measure E) [IsGaussian ν] (hcenter : (∫ x, x ∂ν) = 0)
    (u v : ℕ → E) (s t : ℕ → ℝ) (c : ℝ) (r : ℕ → ℝ)
    (hu : ∀ n, covarianceOperator ν (u n) = s n • u n)
    (hv : ∀ n, covarianceOperator ν (v n) = t n • v n)
    (huv : ∀ n, ⟪u n, v n⟫_ℝ = 0)
    (hrareA : (∑' n, μ ((innerSL ℝ (c • (u n + v n))) ⁻¹' Icc (-(r n)) (r n))) ≠ ∞)
    (hrareB : (∑' n, μ ((innerSL ℝ (c • (u n - v n))) ⁻¹' Icc (-(r n)) (r n))ᶜ) ≠ ∞) :
    ¬ ν ≪ μ := by
  refine not_absolutelyContinuous_of_equal_marginals μ ν _ _ ?_ ?_ hrareA hrareB ?_
  · exact fun n => measurableSet_Icc.preimage (by fun_prop)
  · exact fun n => measurableSet_Icc.preimage (by fun_prop)
  intro n
  have h := congrArg (fun m : Measure ℝ => m (Icc (-(r n)) (r n)))
    (map_add_eq_map_sub ν hcenter (u n) (v n) (s n) (t n) c (hu n) (hv n) (huv n))
  rwa [Measure.map_apply (by fun_prop) measurableSet_Icc,
    Measure.map_apply (by fun_prop) measurableSet_Icc] at h

end HilbertSpace

/-- Almost-sure limits of centered Gaussian real variables are centered Gaussian
when the variances converge. -/
theorem map_eq_gaussianReal_of_ae_tendsto (P : Measure X) [IsProbabilityMeasure P]
    {F : ℕ → X → ℝ} {f : X → ℝ} {v : ℕ → ℝ≥0} {w : ℝ≥0}
    (hF : ∀ n, AEMeasurable (F n) P) (hf : AEMeasurable f P)
    (hlaw : ∀ n, P.map (F n) = gaussianReal 0 (v n))
    (hpoint : ∀ᵐ x ∂P, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hvar : Tendsto v atTop (𝓝 w)) : P.map f = gaussianReal 0 w := by
  let : IsProbabilityMeasure (P.map f) := Measure.isProbabilityMeasure_map hf
  apply Measure.ext_of_charFun
  funext t
  let g (x : ℝ) := Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
  have hg : Continuous g := by fun_prop
  have heval {a : X → ℝ} (ha : AEMeasurable a P) :
      charFun (P.map a) t = ∫ x, g (a x) ∂P := by
    rw [charFun_apply_real]
    exact integral_map ha hg.measurable.aestronglyMeasurable
  have hdom (n : ℕ) : ∀ᵐ x ∂P, ‖g (F n x)‖ ≤ (1 : ℝ) := by
    filter_upwards with x
    simp only [g, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, le_rfl]
  have hlim : Tendsto (fun n => charFun (P.map (F n)) t) atTop
      (𝓝 (charFun (P.map f) t)) := by
    simp_rw [heval (hF _), heval hf]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hg.measurable.comp_aemeasurable (hF n)).aestronglyMeasurable)
      (integrable_const _) hdom ?_
    filter_upwards [hpoint] with x hx
    exact hg.continuousAt.tendsto.comp hx
  have hgauss : Tendsto (fun n => charFun (P.map (F n)) t) atTop
      (𝓝 (charFun (gaussianReal 0 w) t)) := by
    simp_rw [hlaw, charFun_gaussianReal]
    let φ (r : ℝ≥0) := Complex.exp ((t : ℂ) * (0 : ℝ) * Complex.I -
      ((r : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)
    have hφ : Continuous φ := by fun_prop
    exact hφ.continuousAt.tendsto.comp hvar
  exact tendsto_nhds_unique hlim hgauss

private theorem map_finsetSum_eq_gaussianReal (P : Measure X) [IsProbabilityMeasure P]
    {ι : Type*} {F : ι → X → ℝ} {v : ι → ℝ≥0} (s : Finset ι)
    (hF : ∀ i, AEMeasurable (F i) P) (hind : iIndepFun F P)
    (hlaw : ∀ i, P.map (F i) = gaussianReal 0 (v i)) :
    P.map (fun x => ∑ i ∈ s, F i x) = gaussianReal 0 (∑ i ∈ s, v i) := by
  let : IsProbabilityMeasure (P.map (fun x => ∑ i ∈ s, F i x)) :=
    Measure.isProbabilityMeasure_map (Finset.aemeasurable_fun_sum s (fun i _ => hF i))
  apply Measure.ext_of_charFun
  rw [(hind.restrict s).charFun_map_fun_finsetSum_eq_prod (fun i _ => hF i)]
  funext t
  simp only [Finset.prod_apply, hlaw, charFun_gaussianReal, Complex.ofReal_zero, mul_zero,
    zero_mul, zero_sub, ← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_mul]

section GaussianSeries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- A series of independent centered Gaussian vectors with summable expected
norms has a centered Gaussian law. The projected variances are the sums of
the variances of the projected terms. -/
theorem gaussian_series (P : Measure X) [IsProbabilityMeasure P] (F : ℕ → X → E)
    (hF : ∀ n, AEMeasurable (F n) P) (hind : iIndepFun F P)
    (hsize : (∑' n, ∫⁻ x, ‖F n x‖ₑ ∂P) ≠ ∞)
    (hv : ∀ L : E →L[ℝ] ℝ, ∃ v : ℕ → ℝ≥0, Summable v ∧
      ∀ n, P.map (fun x => L (F n x)) = gaussianReal 0 (v n)) :
    let μ := P.map (fun x => ∑' n, F n x)
    IsGaussian μ ∧ (∫ x, x ∂μ) = 0 ∧
    ∀ L : E →L[ℝ] ℝ, ∃ v : ℕ → ℝ≥0, Summable v ∧
      (∀ n, P.map (fun x => L (F n x)) = gaussianReal 0 (v n)) ∧
      μ.map L = gaussianReal 0 (∑' n, v n) := by
  let S (x : X) := ∑' n, F n x
  have hnorm (n : ℕ) : AEMeasurable (fun x => ‖F n x‖ₑ) P := (hF n).enorm
  have hfinite : ∫⁻ x, ∑' n, ‖F n x‖ₑ ∂P ≠ ∞ := by
    rw [lintegral_tsum hnorm]
    exact hsize
  have hpoint : ∀ᵐ x ∂P, Tendsto (fun n => ∑ i ∈ Finset.range n, F i x) atTop (𝓝 (S x)) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hnorm) hfinite] with x hx
    have hs := (tsum_enorm_ne_top_iff_summable_norm.mp hx.ne).of_norm
    exact hs.hasSum.tendsto_sum_nat
  have hS : AEMeasurable S P := aemeasurable_of_tendsto_metrizable_ae'
    (fun n => Finset.aemeasurable_fun_sum _ (fun i _ => hF i)) hpoint
  have hlaws (L : E →L[ℝ] ℝ) : ∃ v : ℕ → ℝ≥0, Summable v ∧
      (∀ n, P.map (fun x => L (F n x)) = gaussianReal 0 (v n)) ∧
      (P.map S).map L = gaussianReal 0 (∑' n, v n) := by
    obtain ⟨v, hvs, hvlaw⟩ := hv L
    have hm (i : ℕ) : AEMeasurable (fun x => L (F i x)) P := L.measurable.comp_aemeasurable (hF i)
    refine ⟨v, hvs, hvlaw, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable L.measurable.aemeasurable hS]
    refine map_eq_gaussianReal_of_ae_tendsto P
      (fun n => Finset.aemeasurable_fun_sum (Finset.range n) (fun i _ => hm i))
      (L.measurable.comp_aemeasurable hS)
      (fun n => map_finsetSum_eq_gaussianReal P (Finset.range n) hm
        (hind.comp (fun _ => L) (fun _ => L.measurable)) hvlaw) ?_ hvs.hasSum.tendsto_sum_nat
    filter_upwards [hpoint] with x hx
    have hx' : Tendsto (fun n => L (∑ i ∈ Finset.range n, F i x)) atTop (𝓝 (L (S x))) :=
      L.continuous.continuousAt.tendsto.comp hx
    simpa only [Function.comp_apply, map_sum] using hx'
  have hg : IsGaussian (P.map S) := isGaussian_of_map_eq_gaussianReal fun L => by
    obtain ⟨v, _, _, h⟩ := hlaws L
    exact ⟨0, ∑' n, v n, h⟩
  refine ⟨hg, ?_, hlaws⟩
  let m := ∫ x, x ∂(P.map S)
  obtain ⟨_, _, _, h⟩ := hlaws (innerSL ℝ m)
  have hzero : (∫ x, (innerSL ℝ m) x ∂(P.map S)) = 0 := by
    rw [← integral_map (innerSL ℝ m).measurable.aemeasurable (by fun_prop :
      AEStronglyMeasurable (fun x : ℝ => x) _), h, integral_id_gaussianReal]
  rw [IsGaussian.integral_dual, innerSL_apply_apply] at hzero
  change ⟪m, m⟫_ℝ = 0 at hzero
  exact inner_self_eq_zero.mp hzero

/-- A summable sequence of scales on unit vectors defines a centered Gaussian
with an explicit variance for every continuous linear functional. -/
theorem centered_gaussian_of_unit_vectors (b : ℕ → E) (hb : ∀ n, ‖b n‖ = 1)
    (s : ℕ → ℝ≥0) (hs : Summable s) (hbdd : ∀ n, s n ≤ 1) :
    ∃ μ : Measure E, IsGaussian μ ∧ (∫ x, x ∂μ) = 0 ∧
      ∀ L : E →L[ℝ] ℝ, Summable (fun n => (‖L (b n)‖₊ * s n) ^ 2) ∧
        μ.map L = gaussianReal 0 (∑' n, (‖L (b n)‖₊ * s n) ^ 2) := by
  let γ := gaussianReal 0 1
  let P := Measure.infinitePi (fun _ : ℕ => γ)
  let F (n : ℕ) (x : ℕ → ℝ) : E := ((s n : ℝ) * x n) • b n
  have hF (n : ℕ) : Measurable (F n) := by fun_prop
  have hind : iIndepFun F P := iIndepFun_infinitePi (X := fun n (a : ℝ) => ((s n : ℝ) * a) • b n)
    (fun _ => by fun_prop)
  let K := ∫⁻ x : ℝ, ‖x‖ₑ ∂γ
  have hK : K ≠ ∞ := ne_top_of_lt (hasFiniteIntegral_iff_enorm.mp
    (IsGaussian.integrable_id (μ := γ)).hasFiniteIntegral)
  have hsize (n : ℕ) : ∫⁻ x, ‖F n x‖ₑ ∂P = (s n : ℝ≥0∞) * K := by
    have heval : ∫⁻ x : ℕ → ℝ, ‖x n‖ₑ ∂P = K := by
      rw [← lintegral_map (show Measurable (fun x : ℝ => ‖x‖ₑ) by fun_prop)
        (measurable_pi_apply n), Measure.infinitePi_map_eval]
    have hpoint (x : ℕ → ℝ) : ‖F n x‖ₑ = (s n : ℝ≥0∞) * ‖x n‖ₑ := by
      rw [show F n x = (s n : ℝ) • (x n • b n) by simp [F, smul_smul],
        enorm_smul, enorm_smul, ← ofReal_norm (b n), hb, ENNReal.ofReal_one, mul_one,
        ← ofReal_norm (s n : ℝ), Real.norm_of_nonneg (s n).coe_nonneg, ENNReal.ofReal_coe_nnreal]
    simp_rw [hpoint, lintegral_const_mul _ (by fun_prop : Measurable (fun x : ℕ → ℝ => ‖x n‖ₑ)), heval]
  have hfinite : (∑' n, ∫⁻ x, ‖F n x‖ₑ ∂P) ≠ ∞ := by
    simp_rw [hsize, ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top (ENNReal.tsum_coe_ne_top_iff_summable.mpr hs) hK
  have hv (L : E →L[ℝ] ℝ) : Summable (fun n => (‖L (b n)‖₊ * s n) ^ 2) ∧
      ∀ n, P.map (fun x => L (F n x)) = gaussianReal 0 ((‖L (b n)‖₊ * s n) ^ 2) := by
    constructor
    · rw [← NNReal.summable_coe]
      simp only [NNReal.coe_pow, NNReal.coe_mul, coe_nnnorm]
      refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
        ((NNReal.summable_coe.mpr hs).mul_left (‖L‖ ^ 2))
      have hb' : ‖L (b n)‖ ≤ ‖L‖ := by simpa [hb] using L.le_opNorm (b n)
      have hm : ‖L (b n)‖ * (s n : ℝ) ≤ ‖L‖ * (s n : ℝ) :=
        mul_le_mul_of_nonneg_right hb' (s n).coe_nonneg
      have hsq : (s n : ℝ) ^ 2 ≤ (s n : ℝ) := by
        have hn : (s n : ℝ) ≤ 1 := by exact_mod_cast hbdd n
        nlinarith [(s n).coe_nonneg, mul_nonneg (s n).coe_nonneg (sub_nonneg.mpr hn)]
      calc
        (‖L (b n)‖ * (s n : ℝ)) ^ 2 ≤ (‖L‖ * (s n : ℝ)) ^ 2 := by gcongr
        _ = ‖L‖ ^ 2 * (s n : ℝ) ^ 2 := mul_pow _ _ _
        _ ≤ ‖L‖ ^ 2 * (s n : ℝ) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    · intro n
      let c := L (b n) * (s n : ℝ)
      have heq : (fun x => L (F n x)) = (c * ·) ∘ (fun x : ℕ → ℝ => x n) := by
        funext x
        simp [F, c, map_smul, smul_eq_mul]
        ring
      have hm : Measurable (fun x : ℝ => c * x) := by fun_prop
      rw [heq, ← Measure.map_map hm (measurable_pi_apply n),
        Measure.infinitePi_map_eval, gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      apply NNReal.eq
      simp only [c, NNReal.coe_mk, NNReal.coe_pow, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs]
      rw [mul_pow, mul_pow, sq_abs]
  obtain ⟨hg, hc, hlaws⟩ := gaussian_series P F (fun n => (hF n).aemeasurable) hind hfinite
    (fun L => ⟨_, (hv L).1, (hv L).2⟩)
  refine ⟨_, hg, hc, fun L => ⟨(hv L).1, ?_⟩⟩
  obtain ⟨v, _, hlaw, h⟩ := hlaws L
  have heq : v = fun n => (‖L (b n)‖₊ * s n) ^ 2 := by
    funext n
    exact (gaussianReal_ext_iff.mp ((hlaw n).symm.trans ((hv L).2 n))).2
  rwa [heq] at h

/-- The Gaussian constructed from an orthonormal basis has diagonal covariance
with eigenvalues equal to the squares of the scales. -/
theorem centered_gaussian_of_basis (b : HilbertBasis ℕ ℝ E)
    (s : ℕ → ℝ≥0) (hs : Summable s) (hbdd : ∀ n, s n ≤ 1) :
    ∃ μ : Measure E, IsGaussian μ ∧ (∫ x, x ∂μ) = 0 ∧
      (∀ n, covarianceOperator μ (b n) = (s n : ℝ) ^ 2 • b n) ∧
      ∀ n, μ.map (innerSL ℝ (b n)) = gaussianReal 0 (s n ^ 2) := by
  obtain ⟨μ, hg, hc, hL⟩ := centered_gaussian_of_unit_vectors b b.orthonormal.norm_eq_one s hs hbdd
  let f (x : E) (i : ℕ) := (⟪x, b i⟫_ℝ * (s i : ℝ)) ^ 2
  have hreal (x : E) (i : ℕ) : (↑((‖innerSL ℝ x (b i)‖₊ * s i) ^ 2) : ℝ) = f x i := by
    simp only [NNReal.coe_pow, NNReal.coe_mul, coe_nnnorm, innerSL_apply_apply, Real.norm_eq_abs, f]
    rw [mul_pow, sq_abs, ← mul_pow]
  have hf (x : E) : Summable (f x) := by
    simpa only [hreal] using NNReal.summable_coe.mpr (hL (innerSL ℝ x)).1
  have hquad (x : E) : ⟪covarianceOperator μ x, x⟫_ℝ = ∑' i, f x i := by
    rw [← variance_centered_inner μ hc x]
    have hm : Var[id; μ.map (innerSL ℝ x)] = Var[innerSL ℝ x; μ] :=
      variance_map measurable_id.aemeasurable (innerSL ℝ x).measurable.aemeasurable
    rw [← hm, (hL (innerSL ℝ x)).2, variance_id_gaussianReal]
    simp only [NNReal.coe_tsum, hreal]
  have horth := orthonormal_iff_ite.mp b.orthonormal
  have hsym (x y : E) : ⟪covarianceOperator μ x, y⟫_ℝ = ⟪covarianceOperator μ y, x⟫_ℝ := by
    simp_rw [covarianceOperator_inner (IsGaussian.memLp_two_id (μ := μ))]
    simp only [mul_comm]
  refine ⟨μ, hg, hc, ?_, ?_⟩
  · intro n
    apply ext_inner_right ℝ
    intro y
    have hsingle : (∑' i, (f (y + b n) i - f y i - f (b n) i)) =
        f (y + b n) n - f y n - f (b n) n := by
      apply tsum_eq_single n
      intro i hi
      simp [f, inner_add_left, horth n i, Ne.symm hi]
    rw [((hf _).sub (hf _)).tsum_sub (hf _), (hf _).tsum_sub (hf _),
      ← hquad, ← hquad, ← hquad] at hsingle
    simp only [map_add, inner_add_left, inner_add_right, f, horth n n, if_true, one_mul,
      real_inner_smul_left] at hsingle ⊢
    rw [hsym y (b n)] at hsingle
    rw [real_inner_comm (b n) y] at hsingle
    linear_combination hsingle / 2
  · intro n
    rw [(hL (innerSL ℝ (b n))).2]
    have hsingle : (∑' i, (‖innerSL ℝ (b n) (b i)‖₊ * s i) ^ 2) =
        (‖innerSL ℝ (b n) (b n)‖₊ * s n) ^ 2 := by
      apply tsum_eq_single n
      intro i hi
      simp [innerSL_apply_apply, horth n i, Ne.symm hi]
    rw [hsingle]
    simp only [innerSL_apply_apply, horth n n, if_true, nnnorm_one, one_mul]

/-- Orthogonal changes of variables conjugate the covariance operator. -/
theorem covariance_map_linearIsometryEquiv (μ : Measure E) [IsGaussian μ]
    (R : E ≃ₗᵢ[ℝ] E) (x : E) :
    covarianceOperator (μ.map R) (R x) = R (covarianceOperator μ x) := by
  let T := R.toLinearIsometry.toContinuousLinearMap
  have hgauss : IsGaussian (μ.map R) := show IsGaussian (μ.map T) from inferInstance
  apply ext_inner_right ℝ
  intro y
  obtain ⟨y, rfl⟩ := R.surjective y
  rw [covarianceOperator_inner (IsGaussian.memLp_two_id (μ := μ.map R)), R.inner_map_map,
    covarianceOperator_inner (IsGaussian.memLp_two_id (μ := μ)),
    integral_map R.continuous.measurable.aemeasurable (by fun_prop)]
  simp only [R.inner_map_map]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem continuousLinearMap_eq_of_basis {ι : Type*} (b : HilbertBasis ι ℝ E)
    {T U : E →L[ℝ] E} (h : ∀ i, T (b i) = U (b i)) : T = U := by
  ext x
  have hT := (b.hasSum_repr x).mapL T
  have hU := (b.hasSum_repr x).mapL U
  simp only [map_smul, h] at hT
  simp only [map_smul] at hU
  exact hT.unique hU

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- A symmetric endomorphism with a Hilbert eigenbasis and nonzero eigenvalues is injective. -/
theorem injective_of_basis_eigenvalues {ι : Type*} (b : HilbertBasis ι ℝ E)
    {T : E →L[ℝ] E} (hT : T.IsSymmetric) (v : ι → ℝ) (hne : ∀ i, v i ≠ 0)
    (heig : ∀ i, T (b i) = v i • b i) : Function.Injective T := by
  intro x y hxy
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [b.repr_apply_apply, b.repr_apply_apply]
  apply mul_left_cancel₀ (hne i)
  calc
    v i * ⟪b i, x⟫_ℝ = ⟪T (b i), x⟫_ℝ := by rw [heig, real_inner_smul_left]
    _ = ⟪b i, T x⟫_ℝ := hT _ _
    _ = ⟪b i, T y⟫_ℝ := by rw [hxy]
    _ = ⟪T (b i), y⟫_ℝ := (hT _ _).symm
    _ = v i * ⟪b i, y⟫_ℝ := by rw [heig, real_inner_smul_left]

/-- Applying the Gaussian construction twice gives a positive covariance
square root with the same eigenbasis. -/
theorem centered_gaussian_with_covariance_square (b : HilbertBasis ℕ ℝ E)
    (s : ℕ → ℝ≥0) (hs : Summable s) (hbdd : ∀ n, s n ≤ 1) :
    ∃ (μ : Measure E) (Q : E →L[ℝ] E), IsGaussian μ ∧ (∫ x, x ∂μ) = 0 ∧
      Q.IsPositive ∧ Q.comp Q = covarianceOperator μ ∧
      (∀ n, covarianceOperator μ (b n) = ((s n : ℝ) ^ 2) ^ 2 • b n) ∧
      ∀ n, μ.map (innerSL ℝ (b n)) = gaussianReal 0 ((s n ^ 2) ^ 2) := by
  have hle (n : ℕ) : s n ^ 2 ≤ s n := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left (hbdd n) (zero_le : 0 ≤ s n)
  obtain ⟨μ, hg, hc, hμ, hm⟩ := centered_gaussian_of_basis b (fun n => s n ^ 2)
    (NNReal.summable_of_le hle hs) (fun n => (hle n).trans (hbdd n))
  obtain ⟨ρ, _, _, hρ, _⟩ := centered_gaussian_of_basis b s hs hbdd
  let Q := covarianceOperator ρ
  have hp : Q.IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff Q).mp (isPositive_covarianceOperator (μ := ρ))
  have hsq : Q.comp Q = covarianceOperator μ := by
    apply continuousLinearMap_eq_of_basis b
    intro n
    change covarianceOperator ρ (covarianceOperator ρ (b n)) = covarianceOperator μ (b n)
    rw [hρ n, map_smul, hρ n, smul_smul, hμ n, NNReal.coe_pow, pow_two ((s n : ℝ) ^ 2)]
  exact ⟨μ, Q, hg, hc, hp, hsq, by simpa only [NNReal.coe_pow] using hμ, hm⟩

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Rotate each consecutive pair of basis vectors through 45 degrees. -/
theorem exists_rotated_basis (a : HilbertBasis ℕ ℝ E) :
    ∃ b : HilbertBasis ℕ ℝ E, (∀ n,
      b (2 * n) = Real.sqrt (1 / 2) • (a (2 * n) + a (2 * n + 1)) ∧
      b (2 * n + 1) = Real.sqrt (1 / 2) • (a (2 * n) - a (2 * n + 1))) ∧
      (∀ n, a (2 * n) = Real.sqrt (1 / 2) • (b (2 * n) + b (2 * n + 1)) ∧
      a (2 * n + 1) = Real.sqrt (1 / 2) • (b (2 * n) - b (2 * n + 1))) := by
  let c := Real.sqrt (1 / 2)
  have hc : c ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  let v (i : ℕ) : E :=
    if i % 2 = 0 then c • (a (2 * (i / 2)) + a (2 * (i / 2) + 1))
    else c • (a (2 * (i / 2)) - a (2 * (i / 2) + 1))
  have ve (n : ℕ) : v (2 * n) = c • (a (2 * n) + a (2 * n + 1)) := by
    have hd : 2 * n / 2 = n := by omega
    have hm : 2 * n % 2 = 0 := by omega
    simp only [v, hd, hm, if_true]
  have vo (n : ℕ) : v (2 * n + 1) = c • (a (2 * n) - a (2 * n + 1)) := by
    have hd : (2 * n + 1) / 2 = n := by omega
    have hm : (2 * n + 1) % 2 ≠ 0 := by omega
    simp only [v, hd, hm, if_false]
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    have haa := orthonormal_iff_ite.mp a.orthonormal
    have hee (m n : ℕ) : 2 * m = 2 * n ↔ m = n := by omega
    have hoo (m n : ℕ) : 2 * m + 1 = 2 * n + 1 ↔ m = n := by omega
    have heo (m n : ℕ) : 2 * m ≠ 2 * n + 1 := by omega
    have hoe (m n : ℕ) : 2 * m + 1 ≠ 2 * n := by omega
    by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0 <;>
      simp only [v, hi, hj, if_true, if_false, real_inner_smul_left, real_inner_smul_right,
        inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, haa, hee, hoo, heo, hoe] <;>
      split_ifs <;> first | omega | nlinarith [hc]
  let W := Submodule.span ℝ (Set.range v)
  have hmem (i : ℕ) : v i ∈ W := Submodule.subset_span (Set.mem_range_self i)
  have hvEven (n : ℕ) : a (2 * n) = c • (v (2 * n) + v (2 * n + 1)) := by
    have hcoef : 2 * (c * c) = 1 := by nlinarith [hc]
    calc
      _ = (2 * (c * c)) • a (2 * n) := by rw [hcoef, one_smul]
      _ = _ := by rw [ve, vo]; module
  have hvOdd (n : ℕ) : a (2 * n + 1) = c • (v (2 * n) - v (2 * n + 1)) := by
    have hcoef : 2 * (c * c) = 1 := by nlinarith [hc]
    calc
      _ = (2 * (c * c)) • a (2 * n + 1) := by rw [hcoef, one_smul]
      _ = _ := by rw [ve, vo]; module
  have hdense : ⊤ ≤ W.topologicalClosure := by
    rw [← a.dense_span]
    apply Submodule.topologicalClosure_mono
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hi : i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1 := by omega
    rcases hi with hi | hi
    · rw [hi, hvEven]
      exact W.smul_mem c (W.add_mem (hmem _) (hmem _))
    · rw [hi, hvOdd]
      exact W.smul_mem c (W.sub_mem (hmem _) (hmem _))
  let b := HilbertBasis.mk horth hdense
  have hb : (b : ℕ → E) = v := HilbertBasis.coe_mk horth hdense
  refine ⟨b, ?_, ?_⟩
  · change ∀ n, (b : ℕ → E) (2 * n) = c • (a (2 * n) + a (2 * n + 1)) ∧
      (b : ℕ → E) (2 * n + 1) = c • (a (2 * n) - a (2 * n + 1))
    rw [hb]
    exact fun n => ⟨ve n, vo n⟩
  · change ∀ n, a (2 * n) = c • ((b : ℕ → E) (2 * n) + (b : ℕ → E) (2 * n + 1)) ∧
      a (2 * n + 1) = c • ((b : ℕ → E) (2 * n) - (b : ℕ → E) (2 * n + 1))
    rw [hb]
    exact fun n => ⟨hvEven n, hvOdd n⟩

end GaussianSeries

/-- For the high-variance coordinate, the centered Gaussian density bounds
the probability of falling inside a narrow symmetric interval. -/
theorem gaussian_small_ball_bound (s : ℝ≥0) (hs : 0 < s) (t : ℝ) :
    gaussianReal 0 (s ^ 2) (Icc (-t) t) ≤ ENNReal.ofReal (1 / (s : ℝ)) * ENNReal.ofReal (2 * t) := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  rw [gaussianReal_apply _ (pow_ne_zero _ hs.ne')]
  have hroot : (s : ℝ) ≤ Real.sqrt (2 * Real.pi * (s : ℝ) ^ 2) := by
    calc
      (s : ℝ) = Real.sqrt ((s : ℝ) ^ 2) := (Real.sqrt_sq hs'.le).symm
      _ ≤ Real.sqrt (2 * Real.pi * (s : ℝ) ^ 2) := Real.sqrt_le_sqrt (by
        nlinarith [mul_nonneg (by linarith [Real.pi_gt_three] : 0 ≤ 2 * Real.pi - 1)
          (sq_nonneg (s : ℝ))])
  have hbound (x : ℝ) : gaussianPDFReal 0 (s ^ 2) x ≤ 1 / (s : ℝ) := by
    unfold gaussianPDFReal
    simp only [NNReal.coe_pow]
    have hExp : Real.exp (-(x - 0) ^ 2 / (2 * (s : ℝ) ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    calc
      _ ≤ (Real.sqrt (2 * Real.pi * (s : ℝ) ^ 2))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hExp (by positivity)
      _ ≤ 1 / (s : ℝ) := by simpa [one_div] using (inv_le_inv₀ (hs'.trans_le hroot) hs').2 hroot
  calc
    _ ≤ ∫⁻ _ in Icc (-t) t, ENNReal.ofReal (1 / (s : ℝ)) :=
      lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hbound x)
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]; ring_nf

/-- For the low-variance coordinate, Chebyshev bounds the complementary event. -/
theorem gaussian_tail_bound (v : ℝ≥0) (t : ℝ) (ht : 0 < t) :
    gaussianReal 0 v (Icc (-t) t)ᶜ ≤ ENNReal.ofReal ((v : ℝ) / t ^ 2) := by
  have h := meas_ge_le_variance_div_sq (memLp_id_gaussianReal (μ := 0) (v := v) 2) ht
  simp only [integral_id_gaussianReal, variance_id_gaussianReal, sub_zero, id_eq] at h
  refine (measure_mono ?_).trans h
  intro x hx
  change t ≤ |x|
  by_contra! hlt
  exact hx ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩

private theorem gaussian_pair_bounds (s : ℝ≥0) (hs : 0 < s) :
    gaussianReal 0 ((s ^ 2) ^ 2) (Icc (-(s : ℝ) ^ 4) ((s : ℝ) ^ 4)) ≤
      ((2 * s ^ 2 : ℝ≥0) : ℝ≥0∞) ∧
    gaussianReal 0 (((s ^ 3) ^ 2) ^ 2) (Icc (-(s : ℝ) ^ 4) ((s : ℝ) ^ 4))ᶜ ≤
      ((s ^ 4 : ℝ≥0) : ℝ≥0∞) := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  constructor
  · have h := gaussian_small_ball_bound (s ^ 2) (pow_pos hs 2) ((s : ℝ) ^ 4)
    rw [← ENNReal.ofReal_mul (by positivity)] at h
    have heq : 1 / (↑(s ^ 2) : ℝ) * (2 * (s : ℝ) ^ 4) = (↑(2 * s ^ 2 : ℝ≥0) : ℝ) := by
      push_cast
      field_simp [hs'.ne']
    simpa only [heq, ENNReal.ofReal_coe_nnreal] using h
  · have h := gaussian_tail_bound (((s ^ 3) ^ 2) ^ 2) ((s : ℝ) ^ 4) (pow_pos hs' 4)
    have heq : (↑(((s ^ 3) ^ 2) ^ 2) : ℝ) / ((s : ℝ) ^ 4) ^ 2 = (↑(s ^ 4 : ℝ≥0) : ℝ) := by
      push_cast
      field_simp [hs'.ne']
    simpa only [heq, ENNReal.ofReal_coe_nnreal] using h

private noncomputable def baseScale (n : ℕ) : ℝ≥0 := (1 / 2) ^ (n + 1)

private noncomputable def pairedScale (i : ℕ) : ℝ≥0 :=
  if i % 2 = 0 then baseScale i else baseScale (i - 1) ^ 3

private theorem pairedScale_even (n : ℕ) : pairedScale (2 * n) = baseScale (2 * n) := by
  have h : 2 * n % 2 = 0 := by omega
  simp [pairedScale, h]

private theorem pairedScale_odd (n : ℕ) : pairedScale (2 * n + 1) = baseScale (2 * n) ^ 3 := by
  simp [pairedScale]

private theorem baseScale_pos (n : ℕ) : 0 < baseScale n := by
  unfold baseScale
  positivity

private theorem baseScale_le_one (n : ℕ) : baseScale n ≤ 1 := by
  unfold baseScale
  exact pow_le_one₀ (by norm_num : 0 ≤ (1 / 2 : ℝ≥0)) (by norm_num)

private theorem baseScale_summable : Summable baseScale := by
  change Summable (fun n : ℕ => (1 / 2 : ℝ≥0) ^ (n + 1))
  simpa only [pow_succ] using
    (NNReal.summable_geometric (r := 1 / 2) (by norm_num)).mul_right (1 / 2)

private theorem pairedScale_pos (n : ℕ) : 0 < pairedScale n := by
  unfold pairedScale
  split_ifs
  · exact baseScale_pos n
  · exact pow_pos (baseScale_pos _) _

private theorem pairedScale_le (n : ℕ) : pairedScale n ≤ baseScale n := by
  unfold pairedScale
  split_ifs with h
  · rfl
  · unfold baseScale
    rw [← pow_mul]
    exact pow_le_pow_right_of_le_one' (by norm_num) (by omega)

private theorem even_scale_summable : Summable (fun n => baseScale (2 * n)) :=
  NNReal.summable_of_le (fun n => pow_le_pow_right_of_le_one' (by norm_num) (by omega))
    baseScale_summable

theorem gaussian_counterexample :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : CompleteSpace E) (_ : TopologicalSpace.SeparableSpace E)
      (_ : MeasurableSpace E) (_ : BorelSpace E)
      (μ ν : Measure E) (ι : Type) (a b : HilbertBasis ι ℝ E)
      (v : ι → ℝ) (Q : E →L[ℝ] E),
        (IsGaussian μ ∧ (∫ x, x ∂μ) = 0 ∧ Function.Injective (covarianceOperator μ)) ∧
        (IsGaussian ν ∧ (∫ x, x ∂ν) = 0 ∧ Function.Injective (covarianceOperator ν)) ∧
        Q.IsPositive ∧ Q.comp Q = covarianceOperator μ ∧
        (∀ i, covarianceOperator μ (a i) = v i • a i) ∧
        (∀ i, covarianceOperator ν (b i) = v i • b i) ∧
        (∀ i, b i ∈ Set.range Q) ∧
        ¬ ∃ (σ : Equiv.Perm ι) (R : E ≃ₗᵢ[ℝ] E),
          (∀ i, R (b i) = b (σ i)) ∧ ν.map R.symm ≪ μ := by
  let E := lp (fun _ : ℕ => ℝ) 2
  let a : HilbertBasis ℕ ℝ E := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ E)
  let : TopologicalSpace.SeparableSpace E := by
    have h := ((Set.countable_range a).isSeparable.span (R := ℝ)).closure
    rwa [← Submodule.topologicalClosure_coe, a.dense_span, Submodule.top_coe,
      TopologicalSpace.isSeparable_univ_iff] at h
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let v (i : ℕ) : ℝ := ((pairedScale i : ℝ) ^ 2) ^ 2
  have hv (i : ℕ) : v i ≠ 0 := by
    have h : 0 < (pairedScale i : ℝ) := by exact_mod_cast pairedScale_pos i
    exact pow_ne_zero _ (pow_ne_zero _ h.ne')
  have hs := NNReal.summable_of_le pairedScale_le baseScale_summable
  have hbdd (i : ℕ) : pairedScale i ≤ 1 := (pairedScale_le i).trans (baseScale_le_one i)
  have hle (i : ℕ) : pairedScale i ^ 2 ≤ pairedScale i := by
    simpa only [pow_two, mul_one] using
      mul_le_mul_of_nonneg_left (hbdd i) (zero_le : 0 ≤ pairedScale i)
  obtain ⟨b, hb, ha⟩ := exists_rotated_basis a
  obtain ⟨μ, Q, hgμ, hcμ, hpQ, hQ, heigμ, hprojμ⟩ :=
    centered_gaussian_with_covariance_square a pairedScale hs hbdd
  obtain ⟨ν, hgν, hcν, heigν', _⟩ := centered_gaussian_of_basis b (fun i => pairedScale i ^ 2)
    (NNReal.summable_of_le hle hs) (fun i => (hle i).trans (hbdd i))
  have heigν (i : ℕ) : covarianceOperator ν (b i) = v i • b i := by
    simpa only [v, NNReal.coe_pow] using heigν' i
  have hinj (m : Measure E) (d : HilbertBasis ℕ ℝ E)
      (hm : ∀ i, covarianceOperator m (d i) = v i • d i) :
      Function.Injective (covarianceOperator m) :=
    injective_of_basis_eigenvalues d
      ((ContinuousLinearMap.isPositive_toLinearMap_iff _).mp
        (isPositive_covarianceOperator (μ := m))).isSymmetric v hv hm
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, μ, ν, ℕ, a, b, v, Q, ⟨hgμ, hcμ, hinj μ a heigμ⟩,
    ⟨hgν, hcν, hinj ν b heigν⟩, hpQ, hQ, heigμ, heigν, ?_, ?_⟩
  · have haRange (i : ℕ) : a i ∈ Q.toLinearMap.range := by
      refine ⟨(v i)⁻¹ • Q (a i), ?_⟩
      change Q ((v i)⁻¹ • Q (a i)) = a i
      rw [map_smul, ← ContinuousLinearMap.comp_apply, hQ, heigμ i,
        smul_smul, inv_mul_cancel₀ (hv i), one_smul]
    intro i
    change b i ∈ Q.toLinearMap.range
    have hi : i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1 := by omega
    rcases hi with hi | hi
    · rw [hi, (hb _).1]
      exact Q.toLinearMap.range.smul_mem _ (Q.toLinearMap.range.add_mem (haRange _) (haRange _))
    · rw [hi, (hb _).2]
      exact Q.toLinearMap.range.smul_mem _ (Q.toLinearMap.range.sub_mem (haRange _) (haRange _))
  · rintro ⟨σ, R, hR, habs⟩
    let U := R.symm.toLinearIsometry.toContinuousLinearMap
    let ρ := ν.map U
    have hgρ : IsGaussian ρ := inferInstanceAs (IsGaussian (ν.map U))
    have hcρ : (∫ x, x ∂ρ) = 0 := by
      change (∫ x, x ∂(ν.map U)) = 0
      rw [U.integral_id_map (IsGaussian.integrable_id (μ := ν)), hcν, map_zero]
    have hρ (i : ℕ) : covarianceOperator ρ (b i) = v (σ i) • b i := by
      have hRi : R.symm (b (σ i)) = b i := by rw [← hR i, R.symm_apply_apply]
      calc
        _ = covarianceOperator ρ (R.symm (b (σ i))) := by rw [hRi]
        _ = R.symm (covarianceOperator ν (b (σ i))) :=
          covariance_map_linearIsometryEquiv ν R.symm (b (σ i))
        _ = _ := by rw [heigν, map_smul, hRi]
    let c := Real.sqrt (1 / 2)
    let u (n : ℕ) := baseScale (2 * n)
    let t (n : ℕ) : ℝ := (u n : ℝ) ^ 4
    let A (n : ℕ) := (innerSL ℝ (a (2 * n))) ⁻¹' Icc (-(t n)) (t n)
    let B (n : ℕ) := (innerSL ℝ (a (2 * n + 1))) ⁻¹' Icc (-(t n)) (t n)
    have hAb (n : ℕ) : μ (A n) ≤ ((2 * u n ^ 2 : ℝ≥0) : ℝ≥0∞) := by
      change μ ((innerSL ℝ (a (2 * n))) ⁻¹' Icc (-(t n)) (t n)) ≤ _
      rw [← Measure.map_apply (innerSL ℝ (a (2 * n))).measurable measurableSet_Icc,
        hprojμ, pairedScale_even]
      exact (gaussian_pair_bounds (u n) (baseScale_pos _)).1
    have hBb (n : ℕ) : μ ((B n)ᶜ) ≤ ((u n ^ 4 : ℝ≥0) : ℝ≥0∞) := by
      change μ (((innerSL ℝ (a (2 * n + 1))) ⁻¹' Icc (-(t n)) (t n))ᶜ) ≤ _
      rw [← Set.preimage_compl, ← Measure.map_apply (innerSL ℝ (a (2 * n + 1))).measurable
        measurableSet_Icc.compl, hprojμ, pairedScale_odd]
      exact (gaussian_pair_bounds (u n) (baseScale_pos _)).2
    have hsu (k : ℕ) (hk : 1 ≤ k) : Summable (fun n => u n ^ k) :=
      NNReal.summable_of_le (fun n => by
        simpa only [pow_one] using pow_le_pow_right_of_le_one' (baseScale_le_one (2 * n)) hk)
        even_scale_summable
    have hA : (∑' n, μ (A n)) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.tsum_coe_ne_top_iff_summable.mpr ((hsu 2 (by decide)).mul_left 2))
        (ENNReal.tsum_le_tsum hAb)
    have hB : (∑' n, μ ((B n)ᶜ)) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.tsum_coe_ne_top_iff_summable.mpr (hsu 4 (by decide)))
        (ENNReal.tsum_le_tsum hBb)
    have horth (n : ℕ) : ⟪b (2 * n), b (2 * n + 1)⟫_ℝ = 0 :=
      b.orthonormal.inner_eq_zero (by omega)
    refine (not_absolutelyContinuous_of_rotated_eigenpairs μ ρ hcρ
      (fun n => b (2 * n)) (fun n => b (2 * n + 1))
      (fun n => v (σ (2 * n))) (fun n => v (σ (2 * n + 1))) c t
      (fun n => hρ (2 * n)) (fun n => hρ (2 * n + 1)) horth ?_ ?_) habs
    · simpa only [A, (ha _).1, c] using hA
    · simpa only [B, (ha _).2, c] using hB

end GaussianMarginalObstruction

theorem OMA.solution : type_of% @OMA.S_mo_162758.main := by
  simpa only [OMA.S_mo_162758.CenteredNondegenerate] using
    GaussianMarginalObstruction.gaussian_counterexample
