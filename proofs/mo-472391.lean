import OMAStatements.S_mo_472391

open Set Filter MeasureTheory
open scoped Topology

namespace HausdorffCounterexample

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def Assertion : Prop :=
  ∀ (n : ℕ) (k : ℝ), 0 ≤ k → k < (n : ℝ) →
    ∀ (Ω : Set (Euclidean n)) (f : Euclidean n → ℝ),
      IsOpen Ω → ContinuousOn f Ω →
      (∀ᵐ x ∂((Measure.hausdorffMeasure k).restrict Ω), DifferentiableAt ℝ f x) →
      eLpNormEssSup (fderiv ℝ f) ((Measure.hausdorffMeasure k).restrict Ω) =
        eLpNormEssSup (fderiv ℝ f) ((Measure.hausdorffMeasure (n : ℝ)).restrict Ω)

private noncomputable def oneCoordinate : Euclidean 1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv
  norm_map' x := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    change ‖x 0‖ = Real.sqrt (‖x 0‖ ^ 2)
    rw [Real.sqrt_sq (norm_nonneg _)]

/-- Quadratic error from the identity gives derivative one at a point of agreement. -/
theorem hasDerivAt_one_of_quadratic_error {f : ℝ → ℝ} {x : ℝ} (hx : f x = x)
    (hclose : ∀ᶠ y in 𝓝 x, |f y - y| ≤ |y - x| ^ 2) : HasDerivAt f 1 x := by
  apply hasDerivAt_iff_isLittleO.mpr
  apply Asymptotics.isLittleO_iff.mpr
  intro c hc
  have hx' : ∀ᶠ y in 𝓝 x, |y - x| < c := by
    filter_upwards [Metric.ball_mem_nhds x hc] with y hy
    rwa [Metric.mem_ball, Real.dist_eq] at hy
  filter_upwards [hclose, hx'] with y hy hcy
  have heq : f y - f x - (y - x) • (1 : ℝ) = f y - y := by
    rw [hx, smul_eq_mul, mul_one]
    ring
  simp only [heq, Real.norm_eq_abs]
  exact hy.trans (by nlinarith [abs_nonneg (y - x)])

set_option maxHeartbeats 400000 in
/-- A differentiable-a.e. singular function with positive derivative on a
set of positive fractional Hausdorff measure would refute the statement. -/
theorem real_witness_refutes {d : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d < 1)
    {f : ℝ → ℝ} (hf : Continuous f)
    (hdiff : ∀ᵐ x ∂(Measure.hausdorffMeasure d), DifferentiableAt ℝ f x)
    (hzero : ∀ᵐ x ∂volume, HasDerivAt f 0 x)
    {C : Set ℝ} (hC : Measure.hausdorffMeasure d C ≠ 0)
    (hone : ∀ x ∈ C, HasDerivAt f 1 x) : ¬ Assertion := by
  let e := oneCoordinate
  let L : Euclidean 1 →L[ℝ] ℝ := e.toContinuousLinearEquiv.toContinuousLinearMap
  let g := f ∘ e
  have hcomp (x : Euclidean 1) (a : ℝ) (h : HasDerivAt f a (e x)) :
      HasFDerivAt g (a • L) x :=
    h.comp_hasFDerivAt x L.hasFDerivAt
  have transfer (s : ℝ) {P : ℝ → Prop} (h : ∀ᵐ x ∂(Measure.hausdorffMeasure s), P x) :
      ∀ᵐ x ∂(Measure.hausdorffMeasure s), P (e x) := by
    refine ae_of_ae_map e.continuous.measurable.aemeasurable ?_
    change ∀ᵐ (y : ℝ) ∂(Measure.map e.toIsometryEquiv (Measure.hausdorffMeasure s)), P y
    rw [e.toIsometryEquiv.map_hausdorffMeasure]
    exact h
  have hdiff' : ∀ᵐ x ∂(Measure.hausdorffMeasure d), DifferentiableAt ℝ g x := by
    filter_upwards [transfer d hdiff] with x hx
    exact (hcomp x (deriv f (e x)) hx.hasDerivAt).differentiableAt
  have hzero' : ∀ᵐ x ∂(Measure.hausdorffMeasure 1), fderiv ℝ g x = 0 := by
    rw [← hausdorffMeasure_real] at hzero
    filter_upwards [transfer 1 hzero] with x hx
    simpa using (hcomp x 0 hx).fderiv
  have hL : L ≠ 0 := by
    intro he
    have hv : (1 : ℝ) = 0 := by
      simpa [L, e] using congrArg (fun T : Euclidean 1 →L[ℝ] ℝ => T (e.symm 1)) he
    exact one_ne_zero hv
  intro hmain
  have hh := hmain 1 d hd₀ (by simpa using hd₁) Set.univ g isOpen_univ
    (hf.comp e.continuous).continuousOn (by simpa using hdiff')
  simp only [Measure.restrict_univ, Nat.cast_one] at hh
  have hz : eLpNormEssSup (fderiv ℝ g) (Measure.hausdorffMeasure 1) = 0 :=
    (eLpNormEssSup_eq_zero_iff (f := fderiv ℝ g)
      (μ := Measure.hausdorffMeasure (1 : ℝ))).mpr hzero'
  have hz' : ∀ᵐ x ∂(Measure.hausdorffMeasure d), fderiv ℝ g x = 0 :=
    (eLpNormEssSup_eq_zero_iff (f := fderiv ℝ g)
      (μ := Measure.hausdorffMeasure d)).mp (hh.trans hz)
  apply hC
  rw [← e.toIsometryEquiv.hausdorffMeasure_preimage d C]
  apply measure_mono_null _ (ae_iff.mp hz')
  intro x hx hnot
  have hd : fderiv ℝ g x = L := by simpa using (hcomp x 1 (hone (e x) hx)).fderiv
  exact hL (hd.symm.trans hnot)

open Real MeasureTheory
open scoped NNReal ENNReal

/-- Ternary words with digits zero and two lie at least one basic gap apart
at the scale of their first differing digit. -/
theorem leading_ternary_separation {u v : ℕ → Fin 3} {m : ℕ}
    (hprefix : ∀ j < m, u j = v j) (hu : u m = 0) (hv : v m = 2) :
    ((3 : ℝ) ^ (m + 1))⁻¹ ≤ ofDigits v - ofDigits u := by
  have hsum : ∑ j ∈ Finset.range m, ofDigitsTerm u j =
      ∑ j ∈ Finset.range m, ofDigitsTerm v j := by
    apply Finset.sum_congr rfl
    exact fun j hj => by simp [ofDigitsTerm, hprefix j (Finset.mem_range.mp hj)]
  let s : ℝ := ((3 : ℝ) ^ (m + 1))⁻¹
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hu' : ofDigitsTerm u m = 0 := by simp [ofDigitsTerm, hu]
  have hv' : ofDigitsTerm v m = 2 * s := by norm_num [ofDigitsTerm, hv, s, div_eq_mul_inv]
  have htail₁ := ofDigits_le_one (fun n => u (n + (m + 1)))
  have htail₂ := ofDigits_nonneg (fun n => v (n + (m + 1)))
  rw [ofDigits_eq_sum_add_ofDigits u (m + 1), ofDigits_eq_sum_add_ofDigits v (m + 1),
    Finset.sum_range_succ, Finset.sum_range_succ, hsum, hu', hv']
  change s ≤
    ((∑ j ∈ Finset.range m, ofDigitsTerm v j) + 2 * s + s * ofDigits (fun n => v (n + (m + 1)))) -
    ((∑ j ∈ Finset.range m, ofDigitsTerm v j) + 0 + s * ofDigits (fun n => u (n + (m + 1))))
  nlinarith [mul_le_mul_of_nonneg_left htail₁ hs, mul_nonneg hs htail₂]

private def binaryDigits (w : ℕ → Bool) : ℕ → Fin 2 := fun n => cond (w n) 1 0

private def ternaryDigits (w : ℕ → Bool) : ℕ → Fin 3 := fun n => cond (w n) 2 0

private theorem ternary_scale_bound (m : ℕ) :
    ((2 : ℝ) ^ m)⁻¹ ≤ 2 * ((((3 : ℝ) ^ (m + 1))⁻¹) ^ (3 / 5 : ℝ)) := by
  have hpow : ((3 : ℝ) ^ (3 / 5 : ℝ)) ^ 5 = 27 := by
    rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (3 : ℝ))]
    norm_num
  have hbase : (3 : ℝ) ^ (3 / 5 : ℝ) ≤ 2 := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by norm_num)
    rw [hpow]
    norm_num
  have hi : ((2 : ℝ) ^ (m + 1))⁻¹ ≤ (((3 : ℝ) ^ (3 / 5 : ℝ)) ^ (m + 1))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hbase _)
  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (3 : ℝ)),
    mul_comm ((m + 1 : ℕ) : ℝ) (3 / 5 : ℝ),
    Real.rpow_mul_natCast (by norm_num : 0 ≤ (3 : ℝ))]
  calc
    ((2 : ℝ) ^ m)⁻¹ = 2 * ((2 : ℝ) ^ (m + 1))⁻¹ := by
      rw [pow_succ]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (by norm_num)

private theorem binary_ternary_bound (u v : ℕ → Bool) :
    |ofDigits (binaryDigits u) - ofDigits (binaryDigits v)| ≤
      2 * |ofDigits (ternaryDigits u) - ofDigits (ternaryDigits v)| ^ (3 / 5 : ℝ) := by
  by_cases huv : u = v
  · simp [huv]
  classical
  have hdiff : ∃ n, u n ≠ v n := Function.ne_iff.mp huv
  let m := Nat.find hdiff
  have hprefix (j : ℕ) (hj : j < m) : u j = v j := by
    simpa using Nat.find_min hdiff hj
  have hm : u m ≠ v m := Nat.find_spec hdiff
  have hternary :
      ((3 : ℝ) ^ (m + 1))⁻¹ ≤ |ofDigits (ternaryDigits u) - ofDigits (ternaryDigits v)| := by
    have h : (u m = false ∧ v m = true) ∨ (v m = false ∧ u m = true) := by
      cases hu : u m <;> cases hv : v m <;> simp_all
    rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · rw [abs_sub_comm]
      exact (leading_ternary_separation (u := ternaryDigits u) (v := ternaryDigits v)
        (fun j hj => by simp [ternaryDigits, hprefix j hj])
        (by simp [ternaryDigits, hu]) (by simp [ternaryDigits, hv])).trans (le_abs_self _)
    · exact (leading_ternary_separation (u := ternaryDigits v) (v := ternaryDigits u)
        (fun j hj => by simp [ternaryDigits, hprefix j hj])
        (by simp [ternaryDigits, hv]) (by simp [ternaryDigits, hu])).trans (le_abs_self _)
  calc
    _ ≤ ((2 : ℝ) ^ m)⁻¹ := abs_ofDigits_sub_ofDigits_le (by
      intro j hj
      simp [binaryDigits, hprefix j hj])
    _ ≤ _ := (ternary_scale_bound m).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hternary (by norm_num)) (by norm_num))

private noncomputable def readCantor (x : ℝ) : ℝ :=
  ofDigits (binaryDigits (cantorToBinary x).get)

private theorem cantor_ternary_value {x : ℝ} (hx : x ∈ cantorSet) :
    ofDigits (ternaryDigits (cantorToBinary x).get) = x :=
  congrArg Subtype.val (cantorSetEquivNatToBool.symm_apply_apply ⟨x, hx⟩)

private theorem readCantor_holder : HolderOnWith 2 (3 / 5) readCantor cantorSet := by
  intro x hx y hy
  have h := binary_ternary_bound (cantorToBinary x).get (cantorToBinary y).get
  rw [cantor_ternary_value hx, cantor_ternary_value hy] at h
  change edist (readCantor x) (readCantor y) ≤ (2 : ℝ≥0∞) * edist x y ^ (3 / 5 : ℝ)
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num),
    ← htwo, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  simpa [readCantor, Real.dist_eq] using h

private theorem readCantor_covers : Set.Ico (0 : ℝ) 1 ⊆ readCantor '' cantorSet := by
  intro x hx
  let w : ℕ → Bool := fun i => decide (Real.digits x 2 i = 1)
  have hw : binaryDigits w = Real.digits x 2 := by
    funext i
    change cond (decide (Real.digits x 2 i = 1)) 1 0 = Real.digits x 2 i
    generalize Real.digits x 2 i = a
    fin_cases a <;> decide
  let z := cantorSetEquivNatToBool.symm w
  refine ⟨z.val, z.property, ?_⟩
  have hz : (cantorToBinary z.val).get = w := cantorSetEquivNatToBool.apply_symm_apply w
  rw [readCantor, hz, hw, Real.ofDigits_digits (by decide) hx]

/-- The ternary Cantor set has positive Hausdorff measure in dimension 3/5. -/
theorem cantor_positive : Measure.hausdorffMeasure (3 / 5 : ℝ) cantorSet ≠ 0 := by
  intro hz
  have h := readCantor_holder.hausdorffMeasure_image_le (by norm_num) (d := 1) (by norm_num)
  norm_num at h
  rw [hz, mul_zero] at h
  have hr := (measure_mono readCantor_covers).trans h
  rw [Real.volume_Ico] at hr
  norm_num at hr

open Filter Function Set MeasureTheory
open scoped Topology NNReal ENNReal

private abbrev Segment := Set.Icc (0 : ℝ) 1
private abbrev CapMap := C(Segment, ℝ)

private noncomputable def cap : ℝ → Segment := Set.projIcc 0 1 zero_le_one

private theorem cap_continuous : Continuous cap := continuous_projIcc

private theorem cap_of_nonpos {t : ℝ} (ht : t ≤ 0) : cap t = 0 :=
  Set.projIcc_of_le_left zero_le_one ht

private theorem cap_of_one_le {t : ℝ} (ht : 1 ≤ t) : cap t = 1 :=
  Set.projIcc_of_right_le zero_le_one ht

private theorem cap_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : cap t = ⟨t, ht⟩ :=
  Set.projIcc_of_mem zero_le_one ht

private def StairSpace : Set CapMap :=
  {f | f 0 = 0 ∧ f 1 = 1 ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1}

private theorem stairSpace_closed : IsClosed StairSpace := by
  have h₀ : IsClosed {f : CapMap | f 0 = 0} :=
    isClosed_eq (continuous_eval_const 0) continuous_const
  have h₁ : IsClosed {f : CapMap | f 1 = 1} :=
    isClosed_eq (continuous_eval_const 1) continuous_const
  have hr : IsClosed {f : CapMap | ∀ x : Segment, f x ∈ Icc (0 : ℝ) 1} := by
    rw [show {f : CapMap | ∀ x : Segment, f x ∈ Icc (0 : ℝ) 1} =
      (⋂ x : Segment, {f : CapMap | f x ∈ Icc (0 : ℝ) 1}) by ext f; simp]
    exact isClosed_iInter fun x => isClosed_Icc.preimage (continuous_eval_const x)
  exact h₀.inter (h₁.inter hr)

private instance stairSpaceComplete : CompleteSpace ↥StairSpace :=
  stairSpace_closed.isComplete.completeSpace_coe

private instance stairSpaceNonempty : Nonempty ↥StairSpace :=
  ⟨⟨⟨Subtype.val, continuous_subtype_val⟩, rfl, rfl, fun t => t.property⟩⟩

private noncomputable def leftArg (t : Segment) : Segment := cap (4 * (t : ℝ))
private noncomputable def rightArg (t : Segment) : Segment := cap (4 * (t : ℝ) - 3)

private theorem leftArg_cont : Continuous leftArg :=
  cap_continuous.comp (continuous_const.mul continuous_subtype_val)

private theorem rightArg_cont : Continuous rightArg :=
  cap_continuous.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)

private noncomputable def stairStep (f : ↥StairSpace) : ↥StairSpace := by
  let g : CapMap :=
    ⟨fun t => (f.val (leftArg t) + f.val (rightArg t)) / 2,
      ((f.val.continuous.comp leftArg_cont).add (f.val.continuous.comp rightArg_cont)).div_const _⟩
  have h0 : leftArg 0 = 0 := cap_of_nonpos (by norm_num)
  have h1 : rightArg 0 = 0 := cap_of_nonpos (by norm_num)
  have h2 : leftArg 1 = 1 := cap_of_one_le (by norm_num)
  have h3 : rightArg 1 = 1 := cap_of_one_le (by norm_num)
  refine ⟨g, ?_, ?_, ?_⟩
  · change (f.val (leftArg 0) + f.val (rightArg 0)) / 2 = 0
    simp [h0, h1, f.property.1]
  · change (f.val (leftArg 1) + f.val (rightArg 1)) / 2 = 1
    rw [h2, h3, f.property.2.1]
    norm_num
  · intro x
    change (f.val (leftArg x) + f.val (rightArg x)) / 2 ∈ Icc (0 : ℝ) 1
    obtain ⟨hl₀, hl₁⟩ := f.property.2.2 (leftArg x)
    obtain ⟨hr₀, hr₁⟩ := f.property.2.2 (rightArg x)
    constructor <;> linarith

private theorem stairStep_contracts : ContractingWith (1 / 2 : ℝ≥0) stairStep := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  change dist (stairStep f).val (stairStep g).val ≤
    ((1 / 2 : ℝ≥0) : ℝ) * dist f.val g.val
  simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  have hbound (u : Segment) : |f.val u - g.val u| ≤ ‖f.val - g.val‖ := by
    simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using
      (f.val - g.val).norm_coe_le_norm u
  change |(f.val (leftArg t) + f.val (rightArg t)) / 2 -
    (g.val (leftArg t) + g.val (rightArg t)) / 2| ≤ (1 / 2) * ‖f.val - g.val‖
  by_cases ht : (t : ℝ) ≤ 3 / 4
  · have hh : rightArg t = 0 := cap_of_nonpos (by linarith)
    rw [hh, f.property.1, g.property.1, add_zero, add_zero, ← sub_div, abs_div]
    simpa [div_eq_mul_inv, mul_comm] using
      (div_le_div_of_nonneg_right (hbound (leftArg t)) (by norm_num : (0 : ℝ) ≤ 2))
  · have hh : leftArg t = 1 := cap_of_one_le (by linarith)
    rw [hh, f.property.2.1, g.property.2.1, ← sub_div, add_sub_add_left_eq_sub, abs_div]
    simpa [div_eq_mul_inv, mul_comm] using
      (div_le_div_of_nonneg_right (hbound (rightArg t)) (by norm_num : (0 : ℝ) ≤ 2))

private noncomputable def stairPoint : ↥StairSpace :=
  stairStep_contracts.fixedPoint stairStep

/-- The middle-half Cantor staircase, extended by constants to the real line. -/
noncomputable def quarterStaircase (t : ℝ) : ℝ := stairPoint.val (cap t)

theorem quarterStaircase_continuous : Continuous quarterStaircase :=
  stairPoint.val.continuous.comp cap_continuous

theorem quarterStaircase_mem (t : ℝ) : quarterStaircase t ∈ Icc (0 : ℝ) 1 :=
  stairPoint.property.2.2 (cap t)

theorem quarterStaircase_of_nonpos {t : ℝ} (ht : t ≤ 0) : quarterStaircase t = 0 := by
  rw [quarterStaircase, cap_of_nonpos ht]
  exact stairPoint.property.1

theorem quarterStaircase_of_one_le {t : ℝ} (ht : 1 ≤ t) : quarterStaircase t = 1 := by
  rw [quarterStaircase, cap_of_one_le ht]
  exact stairPoint.property.2.1

theorem quarterStaircase_equation (t : ℝ) :
    quarterStaircase t = (quarterStaircase (4 * t) + quarterStaircase (4 * t - 3)) / 2 := by
  by_cases h₀ : t ≤ 0
  · rw [quarterStaircase_of_nonpos h₀, quarterStaircase_of_nonpos (by linarith),
      quarterStaircase_of_nonpos (by linarith)]
    norm_num
  by_cases h₁ : 1 ≤ t
  · rw [quarterStaircase_of_one_le h₁, quarterStaircase_of_one_le (by linarith),
      quarterStaircase_of_one_le (by linarith)]
    norm_num
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hfix := congrArg (fun f : ↥StairSpace => f.val ⟨t, ht⟩)
    stairStep_contracts.fixedPoint_isFixedPt
  rw [quarterStaircase, cap_of_mem ht]
  exact hfix.symm

private noncomputable def digitStage (b : ℝ) : ℕ → Set ℝ
  | 0 => Icc 0 1
  | n + 1 => (fun t => t / b) '' digitStage b n ∪
      (fun t => (b - 1 + t) / b) '' digitStage b n

/-- The closed support generated by the two extreme base-four children. -/
noncomputable def quarterCantor : Set ℝ := ⋂ n, digitStage 4 n

private theorem quarterStaircase_locallyEq_of_not_stage {n : ℕ} {x : ℝ}
    (hx : x ∉ digitStage 4 n) : ∀ᶠ y in 𝓝 x, quarterStaircase y = quarterStaircase x := by
  induction n generalizing x with
  | zero =>
    change x ∉ Icc (0 : ℝ) 1 at hx
    by_cases h : x < 0
    · filter_upwards [gt_mem_nhds h] with y hy
      exact (quarterStaircase_of_nonpos hy.le).trans (quarterStaircase_of_nonpos h.le).symm
    · have h' : 1 < x := lt_of_not_ge (fun h₁ => hx ⟨le_of_not_gt h, h₁⟩)
      filter_upwards [lt_mem_nhds h'] with y hy
      exact (quarterStaircase_of_one_le hy.le).trans (quarterStaircase_of_one_le h'.le).symm
  | succ n ih =>
    have h₁ : 4 * x ∉ digitStage 4 n := by
      intro hr
      exact hx (Or.inl ⟨4 * x, hr, by ring⟩)
    have h₂ : 4 * x - 3 ∉ digitStage 4 n := by
      intro hr
      exact hx (Or.inr ⟨4 * x - 3, hr, by ring⟩)
    have t₁ : Continuous (fun y : ℝ => 4 * y) := by fun_prop
    have t₂ : Continuous (fun y : ℝ => 4 * y - 3) := by fun_prop
    filter_upwards [(t₁.tendsto x).eventually (ih h₁), (t₂.tendsto x).eventually (ih h₂)] with y hy₁ hy₂
    rw [quarterStaircase_equation y, quarterStaircase_equation x, hy₁, hy₂]

theorem quarterStaircase_locallyEq {x : ℝ} (hx : x ∉ quarterCantor) :
    ∀ᶠ y in 𝓝 x, quarterStaircase y = quarterStaircase x := by
  have he : ∃ n, x ∉ digitStage 4 n := by simpa [quarterCantor] using hx
  obtain ⟨n, hn⟩ := he
  exact quarterStaircase_locallyEq_of_not_stage hn

private noncomputable def digitCell (b : ℝ) : (n : ℕ) → (Fin n → Bool) → Set ℝ
  | 0, _ => Icc 0 1
  | n + 1, bits =>
    let tail := digitCell b n (fun i => bits i.succ)
    if bits 0 then (fun t => (b - 1 + t) / b) '' tail else (fun t => t / b) '' tail

private theorem stage_subset_cells (b : ℝ) (n : ℕ) :
    digitStage b n ⊆ ⋃ bits : Fin n → Bool, digitCell b n bits := by
  induction n with
  | zero =>
    intro x hx
    exact mem_iUnion.mpr ⟨fun _ => false, hx⟩
  | succ n ih =>
    intro x hx
    rcases hx with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · obtain ⟨bits, hb⟩ := mem_iUnion.mp (ih ht)
      refine mem_iUnion.mpr ⟨Fin.cons false bits, ?_⟩
      simpa [digitCell] using (mem_image_of_mem (fun y => y / b) hb)
    · obtain ⟨bits, hb⟩ := mem_iUnion.mp (ih ht)
      refine mem_iUnion.mpr ⟨Fin.cons true bits, ?_⟩
      simpa [digitCell] using (mem_image_of_mem (fun y => (b - 1 + y) / b) hb)

private theorem cell_diameter_le {b : ℝ} (hb : 0 < b) (n : ℕ) (bits : Fin n → Bool) :
    Metric.ediam (digitCell b n bits) ≤
      (((b⁻¹).toNNReal : ℝ≥0∞)) ^ n := by
  induction n with
  | zero => simp [digitCell, Real.ediam_Icc]
  | succ n ih =>
    let k := (b⁻¹).toNNReal
    have hLip (c : ℝ) : LipschitzWith k (fun t : ℝ => (c + t) / b) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq, Real.dist_eq, ← sub_div, add_sub_add_left_eq_sub, abs_div, abs_of_pos hb]
      rw [Real.coe_toNNReal _ (by positivity)]
      ring_nf
      rfl
    have hleft : LipschitzWith k (fun t : ℝ => t / b) := by simpa using hLip 0
    have hright := hLip (b - 1)
    rw [digitCell]
    change Metric.ediam
        (if bits 0 then (fun t => (b - 1 + t) / b) '' digitCell b n (fun i => bits i.succ)
          else (fun t => t / b) '' digitCell b n (fun i => bits i.succ)) ≤ (k : ℝ≥0∞) ^ (n + 1)
    rw [pow_succ']
    split
    · exact (hright.ediam_image_le _).trans (by gcongr; exact ih _)
    · exact (hleft.ediam_image_le _).trans (by gcongr; exact ih _)

private theorem digit_limit_null {b d : ℝ} (hb : 1 < b) (hd : 0 ≤ d)
    (hdecay : 2 * ((b⁻¹).toNNReal : ℝ≥0∞) ^ d < 1) :
    Measure.hausdorffMeasure d (⋂ n, digitStage b n) = 0 := by
  let k : ℝ≥0∞ := (b⁻¹).toNNReal
  have hk : k < 1 := by
    change ((b⁻¹).toNNReal : ℝ≥0∞) < ((1 : ℝ≥0) : ℝ≥0∞)
    rw [ENNReal.coe_lt_coe]
    exact_mod_cast (show ((b⁻¹).toNNReal : ℝ) < 1 by
      rw [Real.coe_toNNReal _ (by positivity)]
      exact inv_lt_one_of_one_lt₀ hb)
  have hc := Measure.hausdorffMeasure_le_liminf_sum d (⋂ n, digitStage b n)
    (fun n => k ^ n) (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hk)
    (digitCell b) (.of_forall (cell_diameter_le (by linarith)))
    (.of_forall fun n x hx => stage_subset_cells b n (mem_iInter.mp hx n))
  have hsum (n : ℕ) : (∑ i : Fin n → Bool, Metric.ediam (digitCell b n i) ^ d) ≤
      (2 * k ^ d) ^ n := by
    calc
      _ ≤ ∑ _ : Fin n → Bool, (k ^ n) ^ d := Finset.sum_le_sum fun i _ =>
        ENNReal.rpow_le_rpow (cell_diameter_le (by linarith) n i) hd
      _ = _ := by
        simp [nsmul_eq_mul, mul_pow, ← ENNReal.rpow_natCast_mul,
          mul_comm (n : ℝ) d, ENNReal.rpow_mul_natCast]
  have hlim := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hdecay).liminf_eq
  exact le_antisymm (hc.trans ((Filter.liminf_le_liminf (.of_forall hsum)).trans_eq hlim)) bot_le

/-- The support of the auxiliary staircase is null in dimension 3/5. -/
theorem quarterCantor_null : Measure.hausdorffMeasure (3 / 5 : ℝ) quarterCantor = 0 := by
  apply digit_limit_null (by norm_num) (by norm_num)
  have hp : (((1 / 4 : ℝ) ^ (3 / 5 : ℝ)) ^ 5) = 1 / 64 := by
    rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (1 / 4 : ℝ))]
    norm_num
  have hq : (1 / 4 : ℝ) ^ (3 / 5 : ℝ) < 1 / 2 := by
    by_contra! h
    have hh := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) h 5
    rw [hp] at hh
    norm_num at hh
  have hreal : 2 * (1 / 4 : ℝ) ^ (3 / 5 : ℝ) < 1 := by linarith
  have hn : (((4 : ℝ)⁻¹).toNNReal : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal, one_div]
  rw [hn, ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  rw [← htwo, ← ENNReal.ofReal_mul (by norm_num)]
  simpa using ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1) |>.mpr hreal

private theorem digitStage_three (n : ℕ) : digitStage 3 n = preCantorSet n := by
  induction n with
  | zero => rfl
  | succ n ih => norm_num [digitStage, preCantorSet_succ, ih]

theorem ternaryCantor_volume_null : volume cantorSet = 0 := by
  rw [← hausdorffMeasure_real, cantorSet]
  simp only [← digitStage_three]
  apply digit_limit_null (by norm_num) (by norm_num)
  simp only [ENNReal.rpow_one]
  change 2 * ENNReal.ofReal ((3 : ℝ)⁻¹) < 1
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  rw [← htwo, ← ENNReal.ofReal_mul (by norm_num)]
  simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr
    (by norm_num : (2 : ℝ) * (3 : ℝ)⁻¹ < 1)

open Set Filter
open scoped Topology

private abbrev DyadicCell := Σ n : ℕ, Fin (2 ^ n)

private noncomputable def cellLeft (a : DyadicCell) : ℝ :=
  (a.2.val : ℝ) / (2 : ℝ) ^ a.1

private noncomputable def cellRight (a : DyadicCell) : ℝ :=
  ((a.2.val : ℝ) + 1) / (2 : ℝ) ^ a.1

private noncomputable def cell (a : DyadicCell) : Set ℝ := Icc (cellLeft a) (cellRight a)

private theorem cell_width (a : DyadicCell) :
    cellRight a - cellLeft a = ((2 : ℝ) ^ a.1)⁻¹ := by
  unfold cellRight cellLeft
  rw [← sub_div]
  ring

private theorem cell_nonempty (a : DyadicCell) : cellLeft a < cellRight a := by
  linarith [cell_width a, inv_pos.mpr (pow_pos (by norm_num : 0 < (2 : ℝ)) a.1)]

private theorem cell_inside_unit (a : DyadicCell) : cell a ⊆ Icc (0 : ℝ) 1 := by
  intro x hx
  have hl : 0 ≤ cellLeft a := by unfold cellLeft; positivity
  have hr : cellRight a ≤ 1 := by
    unfold cellRight
    apply (div_le_iff₀ (by positivity)).mpr
    have hk : a.2.val + 1 ≤ 2 ^ a.1 := Nat.succ_le_of_lt a.2.isLt
    simpa only [one_mul] using (show ((a.2.val : ℝ) + 1) ≤ (2 : ℝ) ^ a.1 by exact_mod_cast hk)
  exact ⟨hl.trans hx.1, hx.2.trans hr⟩

private theorem cell_at_level (n : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    ∃ a : DyadicCell, a.1 = n ∧ x ∈ cell a := by
  let scale : ℝ := (2 : ℝ) ^ n
  let k := ⌊x * scale⌋₊
  have hscale : 0 < scale := by dsimp [scale]; positivity
  have hfloor : (k : ℝ) ≤ x * scale := Nat.floor_le (mul_nonneg hx.1 hscale.le)
  have hceil : x * scale < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkReal : (k : ℝ) < scale := hfloor.trans_lt (mul_lt_of_lt_one_left hscale hx.2)
  have hk : k < 2 ^ n := by dsimp [scale] at hkReal; exact_mod_cast hkReal
  exact ⟨⟨n, ⟨k, hk⟩⟩, rfl,
    ⟨(div_le_iff₀ hscale).mpr hfloor, (le_div_iff₀ hscale).mpr hceil.le⟩⟩

/-- Read both endpoints of a coarser cell on the finer grid. -/
private theorem cell_endpoints_at_depth (a : DyadicCell) {n : ℕ} (hn : a.1 ≤ n) :
    cellLeft a = ((a.2.val * 2 ^ (n - a.1) : ℕ) : ℝ) / (2 : ℝ) ^ n ∧
    cellRight a = (((a.2.val + 1) * 2 ^ (n - a.1) : ℕ) : ℝ) / (2 : ℝ) ^ n := by
  have hpow : (2 : ℝ) ^ n = 2 ^ a.1 * 2 ^ (n - a.1) := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  constructor <;> simp only [cellLeft, cellRight] <;>
    push_cast <;> rw [hpow] <;>
    field_simp

private theorem cell_sub_of_indices {a t : DyadicCell} (hn : a.1 ≤ t.1)
    (hleft : a.2.val * 2 ^ (t.1 - a.1) ≤ t.2.val)
    (hright : t.2.val + 1 ≤ (a.2.val + 1) * 2 ^ (t.1 - a.1)) :
    cell t ⊆ cell a := by
  obtain ⟨h₀, h₁⟩ := cell_endpoints_at_depth a hn
  have hl : cellLeft a ≤ cellLeft t := by
    rw [h₀, cellLeft]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hleft) (by positivity)
  have hr : cellRight t ≤ cellRight a := by
    rw [h₁, cellRight]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hright) (by positivity)
  exact Icc_subset_Icc hl hr

private theorem coarser_contains (t : DyadicCell) {n : ℕ} (hn : n ≤ t.1) :
    ∃ a : DyadicCell, a.1 = n ∧ cell t ⊆ cell a := by
  let factor := 2 ^ (t.1 - n)
  have hfactor : 0 < factor := by dsimp [factor]; positivity
  have hpow : 2 ^ t.1 = 2 ^ n * factor := by
    dsimp [factor]
    rw [← pow_add, Nat.add_sub_of_le hn]
  let k := t.2.val / factor
  have hk : k < 2 ^ n := by
    apply (Nat.div_lt_iff_lt_mul hfactor).mpr
    rw [← hpow]
    exact t.2.isLt
  let a : DyadicCell := ⟨n, ⟨k, hk⟩⟩
  refine ⟨a, rfl, cell_sub_of_indices hn ?_ ?_⟩
  · exact Nat.div_mul_le_self _ _
  · change t.2.val + 1 ≤ (k + 1) * factor
    apply Nat.succ_le_of_lt
    exact (Nat.div_lt_iff_lt_mul hfactor).mp (Nat.lt_succ_self k)

private theorem cell_sub_of_overlap {a t : DyadicCell} (hn : a.1 ≤ t.1) {x : ℝ}
    (hx : (x ∈ Ioo (cellLeft a) (cellRight a) ∧ x ∈ cell t) ∨
      (x ∈ cell a ∧ x ∈ Ioo (cellLeft t) (cellRight t))) : cell t ⊆ cell a := by
  obtain ⟨h₀, h₁⟩ := cell_endpoints_at_depth a hn
  apply cell_sub_of_indices hn
  · by_contra! h
    have h' : cellRight t ≤ cellLeft a := by
      rw [h₀, cellRight]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt h)) (by positivity)
    rcases hx with ⟨ha, ht⟩ | ⟨ha, ht⟩
    · exact (not_lt_of_ge (ht.2.trans h')) ha.1
    · exact (not_lt_of_ge (h'.trans ha.1)) ht.2
  · by_contra! h
    have hn' : (a.2.val + 1) * 2 ^ (t.1 - a.1) ≤ t.2.val := by omega
    have h' : cellRight a ≤ cellLeft t := by
      rw [h₁, cellLeft]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hn') (by positivity)
    rcases hx with ⟨ha, ht⟩ | ⟨ha, ht⟩
    · exact (not_lt_of_ge (h'.trans ht.1)) ha.2
    · exact (not_lt_of_ge (ha.2.trans h')) ht.1

private theorem cell_eq_same_depth {a t : DyadicCell} (hn : a.1 = t.1)
    (hsub : cell t ⊆ cell a) : a = t := by
  rcases a with ⟨n, i⟩
  rcases t with ⟨m, j⟩
  dsimp only at hn
  subst m
  have hpos : 0 < (2 : ℝ) ^ n := by positivity
  have hl := (hsub (left_mem_Icc.mpr (cell_nonempty ⟨n, j⟩).le)).1
  have hr := (hsub (right_mem_Icc.mpr (cell_nonempty ⟨n, j⟩).le)).2
  have hil : i.val ≤ j.val := by
    exact_mod_cast (div_le_div_iff_of_pos_right hpos).mp hl
  have hir : j.val ≤ i.val := by
    have h := (div_le_div_iff_of_pos_right hpos).mp hr
    exact_mod_cast (show (j.val : ℝ) ≤ (i.val : ℝ) by linarith)
  have hij : i = j := Fin.ext (hil.antisymm hir)
  subst j
  rfl

private def Gap : Set ℝ := Ioo 0 1 \ cantorSet

private theorem gap_open : IsOpen Gap := isOpen_Ioo.sdiff isClosed_cantorSet

private theorem oneCantor : (1 : ℝ) ∈ cantorSet := by
  rw [← Real.ofDigits_const_last_eq_one 2]
  exact ofDigits_zero_two_sequence_mem_cantorSet (fun _ => by decide)

private def Eligible (a : DyadicCell) : Prop :=
  ∀ y ∈ cell a, ∀ c ∈ cantorSet, cellRight a - cellLeft a ≤ (y - c) ^ 2

private def Chosen : Set DyadicCell :=
  {a | Eligible a ∧ ∀ b, b.1 < a.1 → cell a ⊆ cell b → ¬ Eligible b}

private theorem eligible_cell_in_gap {a : DyadicCell} (ha : Eligible a) : cell a ⊆ Gap := by
  intro x hx
  have hD : x ∉ cantorSet := by
    intro h
    have h' := ha x hx x h
    simp at h'
    exact (cell_nonempty a).not_ge h'
  have hu := cell_inside_unit a hx
  refine ⟨⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩, hD⟩
  · intro he
    exact hD (he ▸ zero_mem_cantorSet)
  · intro he
    exact hD (he.symm ▸ oneCantor)

private theorem cell_distance_le_width {a : DyadicCell} {x y : ℝ}
    (hx : x ∈ cell a) (hy : y ∈ cell a) :
    dist x y ≤ cellRight a - cellLeft a := by
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private theorem small_cells_are_eligible {x : ℝ} (hx : x ∉ cantorSet) :
    ∃ δ > (0 : ℝ), ∃ N : ℕ, ∀ a : DyadicCell, N ≤ a.1 →
      (cell a ∩ Metric.ball x δ).Nonempty → Eligible a := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isClosed_cantorSet.isOpen_compl x hx
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have ht : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hh := ht.eventually (gt_mem_nhds (lt_min hδ (sq_pos_of_pos hδ)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hh
  refine ⟨δ, hδ, N, ?_⟩
  intro a ha hnear y hy c hc
  obtain ⟨z, hz, hzNear⟩ := hnear
  have hw : cellRight a - cellLeft a < min δ (δ ^ 2) := by
    rw [cell_width, ← inv_pow, ← one_div]
    exact hN a.1 ha
  have hyz := cell_distance_le_width hy hz
  have hzx : dist z x < δ := hzNear
  have hcx : ε ≤ dist c x := by
    by_contra! h
    exact (hball (show c ∈ Metric.ball x ε from h)) hc
  have hxy : dist y x ≤ dist y z + dist z x := dist_triangle _ _ _
  have hcy : dist c x ≤ dist c y + dist y x := dist_triangle _ _ _
  have hd : δ ≤ dist y c := by
    have hw' := hw.trans_le (min_le_left _ _)
    rw [dist_comm c y] at hcy
    dsimp [δ] at *
    linarith
  rw [Real.dist_eq] at hd
  have hpow := pow_le_pow_left₀ hδ.le hd 2
  rw [sq_abs] at hpow
  exact (hw.le.trans (min_le_right _ _)).trans hpow

private theorem chosen_covers : (⋃ a : ↥Chosen, cell a.val) = Gap := by
  apply Subset.antisymm
  · exact iUnion_subset fun a => eligible_cell_in_gap a.property.1
  · intro x hx
    classical
    let P (n : ℕ) := ∃ a : DyadicCell, a.1 = n ∧ x ∈ cell a ∧ Eligible a
    obtain ⟨δ, hδ, N, hN⟩ := small_cells_are_eligible hx.2
    obtain ⟨a, ha, hxa⟩ := cell_at_level N (show x ∈ Ico (0 : ℝ) 1 from ⟨hx.1.1.le, hx.1.2⟩)
    have hex : ∃ n, P n := ⟨N, a, ha, hxa, hN a ha.ge ⟨x, hxa, Metric.mem_ball_self hδ⟩⟩
    obtain ⟨t, ht, hxt, he⟩ := Nat.find_spec hex
    refine mem_iUnion.mpr ⟨⟨t, he, ?_⟩, hxt⟩
    intro b hb hsub heb
    exact (Nat.find_min hex (hb.trans_le ht.le)) ⟨b, rfl, hsub hxt, heb⟩

private theorem chosen_disjoint {a b : ↥Chosen} (h : a ≠ b) :
    Disjoint (Ioo (cellLeft a.val) (cellRight a.val)) (cell b.val) := by
  refine Set.disjoint_left.mpr fun x ha hb => ?_
  by_cases hn : a.val.1 ≤ b.val.1
  · have hsub := cell_sub_of_overlap hn (Or.inl ⟨ha, hb⟩)
    rcases lt_or_eq_of_le hn with hlt | heq
    · exact (b.property.2 a.val hlt hsub) a.property.1
    · exact h (Subtype.ext (cell_eq_same_depth heq hsub))
  · have hlt := lt_of_not_ge hn
    have hsub := cell_sub_of_overlap hlt.le (Or.inr ⟨hb, ha⟩)
    exact (a.property.2 b.val hlt hsub) b.property.1

private theorem shallow_finite (N : ℕ) : {a : DyadicCell | a.1 ≤ N}.Finite := by
  let embed : (Σ n : Fin (N + 1), Fin (2 ^ n.val)) → DyadicCell := fun a => ⟨a.1.val, a.2⟩
  refine (Set.finite_range embed).subset ?_
  intro a ha
  exact ⟨⟨⟨a.1, Nat.lt_succ_of_le ha⟩, a.2⟩, rfl⟩

private theorem chosen_locallyFinite :
    LocallyFinite (fun a : ↥Chosen => (Subtype.val : ↥Gap → ℝ) ⁻¹' cell a.val) := by
  intro x
  obtain ⟨δ, hδ, N, hN⟩ := small_cells_are_eligible x.property.2
  refine ⟨(Subtype.val : ↥Gap → ℝ) ⁻¹' Metric.ball x.val δ, ?_, ?_⟩
  · exact continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ)
  · refine ((shallow_finite N).preimage Subtype.val_injective.injOn).subset ?_
    intro a ha
    obtain ⟨z, hza, hzδ⟩ := ha
    change a.val.1 ≤ N
    by_contra! hh
    obtain ⟨b, hb, hab⟩ := coarser_contains a.val hh.le
    have he : Eligible b := hN b hb.ge ⟨z.val, hab hza, hzδ⟩
    exact (a.property.2 b (hb.trans_lt hh) hab) he

open Set Filter MeasureTheory
open scoped Topology ENNReal

private noncomputable def patchWidth (a : ↥Chosen) : ℝ := cellRight a.val - cellLeft a.val

private theorem patchWidth_pos (a : ↥Chosen) : 0 < patchWidth a :=
  sub_pos.mpr (cell_nonempty a.val)

private noncomputable def patchParam (a : ↥Chosen) (t : ℝ) : ℝ :=
  (t - cellLeft a.val) / patchWidth a

private noncomputable def patchScale (a : ↥Chosen) (t : ℝ) : ℝ :=
  cellLeft a.val + patchWidth a * t

private theorem patchScale_param (a : ↥Chosen) (t : ℝ) : patchScale a (patchParam a t) = t := by
  have hw := (patchWidth_pos a).ne'
  unfold patchScale patchParam
  rw [mul_div_cancel₀ _ hw]
  ring

private noncomputable def patchValue (a : ↥Chosen) (t : ℝ) : ℝ :=
  patchScale a (quarterStaircase (patchParam a t))

private theorem patchValue_continuous (a : ↥Chosen) : Continuous (patchValue a) := by
  have ha : Continuous (patchParam a) := by unfold patchParam; fun_prop
  have hb : Continuous (patchScale a) := by unfold patchScale; fun_prop
  exact hb.comp (quarterStaircase_continuous.comp ha)

private theorem patchValue_mem (a : ↥Chosen) (t : ℝ) : patchValue a t ∈ cell a.val := by
  obtain ⟨h₀, h₁⟩ := quarterStaircase_mem (patchParam a t)
  change cellLeft a.val ≤ patchValue a t ∧ patchValue a t ≤ cellRight a.val
  unfold patchValue patchScale
  constructor
  · linarith [mul_nonneg (patchWidth_pos a).le h₀]
  · have hh := mul_le_mul_of_nonneg_left h₁ (patchWidth_pos a).le
    simp only [mul_one] at hh
    linarith [show patchWidth a = cellRight a.val - cellLeft a.val from rfl]

private theorem patchValue_left (a : ↥Chosen) : patchValue a (cellLeft a.val) = cellLeft a.val := by
  simp [patchValue, patchScale, patchParam, quarterStaircase_of_nonpos (le_refl (0 : ℝ))]

private theorem patchValue_right (a : ↥Chosen) : patchValue a (cellRight a.val) = cellRight a.val := by
  unfold patchValue patchScale patchParam
  change cellLeft a.val + patchWidth a * quarterStaircase (patchWidth a / patchWidth a) = cellRight a.val
  rw [div_self (patchWidth_pos a).ne', quarterStaircase_of_one_le le_rfl, mul_one]
  unfold patchWidth
  ring

private def HasPatch (t : ℝ) : Prop :=
  ∃ a : ↥Chosen, t ∈ Ioo (cellLeft a.val) (cellRight a.val)

private noncomputable def patched (t : ℝ) : ℝ := by
  classical
  exact if h : HasPatch t then patchValue h.choose t else (cap t : ℝ)

private theorem noPatch_outside_gap {t : ℝ} (ht : t ∉ Gap) : ¬ HasPatch t := by
  rintro ⟨a, ha⟩
  exact ht (eligible_cell_in_gap a.property.1 (Ioo_subset_Icc_self ha))

private theorem patched_eq_cap {t : ℝ} (ht : t ∉ Gap) : patched t = (cap t : ℝ) := by
  classical
  simp [patched, noPatch_outside_gap ht]

private theorem patched_eq_on_cell {a : ↥Chosen} {t : ℝ} (ht : t ∈ cell a.val) :
    patched t = patchValue a t := by
  classical
  unfold patched
  split
  · rename_i hh
    have he : hh.choose = a := by
      by_contra hd
      exact (Set.disjoint_left.mp (chosen_disjoint hd)) hh.choose_spec ht
    rw [he]
  · rename_i hh
    have hcap : (cap t : ℝ) = t := congrArg Subtype.val (cap_of_mem (cell_inside_unit _ ht))
    rw [hcap]
    have h' : t = cellLeft a.val ∨ t = cellRight a.val := by
      by_contra! he
      exact hh ⟨a, lt_of_le_of_ne ht.1 he.1.symm, lt_of_le_of_ne ht.2 he.2⟩
    rcases h' with rfl | rfl
    · exact (patchValue_left a).symm
    · exact (patchValue_right a).symm

private theorem patch_error {x : ℝ} (hx : x ∈ cantorSet) (t : ℝ) :
    |patched t - (cap t : ℝ)| ≤ |t - x| ^ 2 := by
  classical
  by_cases hh : HasPatch t
  · obtain ⟨a, ha⟩ := hh
    have ht := Ioo_subset_Icc_self ha
    have hcap : (cap t : ℝ) = t := congrArg Subtype.val (cap_of_mem (cell_inside_unit _ ht))
    rw [patched_eq_on_cell ht, hcap, sq_abs]
    change dist (patchValue a t) t ≤ (t - x) ^ 2
    exact (cell_distance_le_width (patchValue_mem a t) ht).trans (a.property.1 t ht x hx)
  · simp only [patched, dif_neg hh, sub_self, abs_zero]
    positivity

private theorem patched_at_cantor {x : ℝ} (hx : x ∈ cantorSet) : patched x = x := by
  rw [patched_eq_cap (fun h => h.2 hx), cap_of_mem (cantorSet_subset_unitInterval hx)]

private theorem patched_deriv_one {x : ℝ} (hx : x ∈ cantorSet) (hi : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt patched 1 x := by
  apply hasDerivAt_one_of_quadratic_error (patched_at_cantor hx)
  filter_upwards [Ioo_mem_nhds hi.1 hi.2] with t ht
  have hcap : (cap t : ℝ) = t := congrArg Subtype.val (cap_of_mem (Ioo_subset_Icc_self ht))
  simpa only [hcap] using patch_error hx t

private theorem patched_exterior {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) :
    ∀ᶠ t in 𝓝 x, patched t = patched x := by
  by_cases h : x < 0
  · filter_upwards [gt_mem_nhds h] with t ht
    change t < 0 at ht
    rw [patched_eq_cap (fun he => ht.not_gt he.1.1), cap_of_nonpos ht.le,
      patched_eq_cap (fun he => h.not_gt he.1.1), cap_of_nonpos h.le]
  · have h' : 1 < x := lt_of_not_ge (fun hu => hx ⟨le_of_not_gt h, hu⟩)
    filter_upwards [lt_mem_nhds h'] with t ht
    change 1 < t at ht
    rw [patched_eq_cap (fun he => ht.not_gt he.1.2), cap_of_one_le ht.le,
      patched_eq_cap (fun he => h'.not_gt he.1.2), cap_of_one_le h'.le]

private theorem patched_continuous : Continuous patched := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hD : x ∈ cantorSet
  · have hcap : Continuous fun t => (cap t : ℝ) :=
      continuous_subtype_val.comp cap_continuous
    have hbound : Tendsto (fun t : ℝ => |t - x| ^ 2) (𝓝 x) (𝓝 0) := by
      have ht : Continuous (fun t : ℝ => |t - x| ^ 2) := by fun_prop
      simpa using (ht.continuousAt (x := x)).tendsto
    have hz : Tendsto (fun t => patched t - (cap t : ℝ)) (𝓝 x) (𝓝 0) :=
      squeeze_zero_norm' (.of_forall fun t => by simpa only [Real.norm_eq_abs] using patch_error hD t) hbound
    have ha := hz.add hcap.continuousAt
    change Tendsto patched (𝓝 x) (𝓝 (patched x))
    simpa only [sub_add_cancel, zero_add, ← patched_eq_cap (fun he => he.2 hD)] using ha
  by_cases hg : x ∈ Gap
  · have hcov : (⋃ a : ↥Chosen, (Subtype.val : ↥Gap → ℝ) ⁻¹' cell a.val) = univ := by
      rw [← preimage_iUnion, chosen_covers]
      exact preimage_eq_univ_iff.mpr (range_subset_iff.mpr Subtype.property)
    have hcont : Continuous (fun u : ↥Gap => patched u.val) :=
      chosen_locallyFinite.continuous hcov
        (fun _ => isClosed_Icc.preimage continuous_subtype_val) fun a =>
          ((patchValue_continuous a).comp continuous_subtype_val).continuousOn.congr
            (fun _ h => patched_eq_on_cell h)
    exact (continuousOn_iff_continuous_domRestrict.mpr hcont).continuousAt (gap_open.mem_nhds hg)
  · have ho : x ∉ Icc (0 : ℝ) 1 := by
      intro hu
      apply hg
      refine ⟨⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩, hD⟩
      · intro he
        exact hD (he ▸ zero_mem_cantorSet)
      · intro he
        exact hD (he.symm ▸ oneCantor)
    exact (continuousAt_const : ContinuousAt (fun _ : ℝ => patched x) x).congr_of_eventuallyEq
      (patched_exterior ho)

private noncomputable def patchBad (a : ↥Chosen) : Set ℝ :=
  ({cellLeft a.val, cellRight a.val} : Set ℝ) ∪ patchScale a '' quarterCantor

private noncomputable def patchedBad : Set ℝ :=
  ({0, 1} : Set ℝ) ∪ ⋃ a : ↥Chosen, patchBad a

private theorem patchedBad_null : Measure.hausdorffMeasure (3 / 5 : ℝ) patchedBad = 0 := by
  let _ := Measure.nullSingletonClass_hausdorff (X := ℝ) (d := 3 / 5) (by norm_num)
  have hpair (x y : ℝ) : Measure.hausdorffMeasure (3 / 5 : ℝ) ({x, y} : Set ℝ) = 0 := by
    rw [Set.insert_eq]
    exact measure_union_null (measure_singleton _) (measure_singleton _)
  apply measure_union_null (hpair _ _)
  apply measure_iUnion_null
  intro a
  apply measure_union_null (hpair _ _)
  have hL : LipschitzWith (patchWidth a).toNNReal (patchScale a) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, patchScale, patchScale, add_sub_add_left_eq_sub, ← mul_sub,
      abs_mul, abs_of_pos (patchWidth_pos a), Real.coe_toNNReal _ (patchWidth_pos a).le]
  have hh := hL.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 3 / 5) quarterCantor
  simpa [quarterCantor_null] using hh

private theorem patched_off_cantor_locallyEq {x : ℝ} (hx : x ∉ cantorSet)
    (hb : x ∉ patchedBad) : ∀ᶠ t in 𝓝 x, patched t = patched x := by
  by_cases hg : x ∈ Gap
  · obtain ⟨a, ha⟩ := mem_iUnion.mp (chosen_covers.symm ▸ hg)
    have hpa : x ∉ patchBad a := fun h => hb (Or.inr (mem_iUnion.mpr ⟨a, h⟩))
    have hi : x ∈ Ioo (cellLeft a.val) (cellRight a.val) := by
      refine ⟨lt_of_le_of_ne ha.1 ?_, lt_of_le_of_ne ha.2 ?_⟩
      · intro he
        exact hpa (Or.inl (Or.inl he.symm))
      · intro he
        exact hpa (Or.inl (Or.inr he))
    have hh : patchParam a x ∉ quarterCantor := fun h =>
      hpa (Or.inr ⟨patchParam a x, h, patchScale_param a x⟩)
    have hp : Continuous (patchParam a) := by unfold patchParam; fun_prop
    filter_upwards [Ioo_mem_nhds hi.1 hi.2,
      (hp.tendsto x).eventually (quarterStaircase_locallyEq hh)] with t ht he
    rw [patched_eq_on_cell (Ioo_subset_Icc_self ht), patched_eq_on_cell ha]
    change patchScale a (quarterStaircase (patchParam a t)) =
      patchScale a (quarterStaircase (patchParam a x))
    rw [he]
  · apply patched_exterior
    intro hu
    apply hg
    refine ⟨⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩, hx⟩
    · intro he
      exact hx (he ▸ zero_mem_cantorSet)
    · intro he
      exact hx (he.symm ▸ oneCantor)

private theorem patched_diff_ae :
    ∀ᵐ x ∂(Measure.hausdorffMeasure (3 / 5 : ℝ)), DifferentiableAt ℝ patched x := by
  have hgood : ∀ᵐ x ∂(Measure.hausdorffMeasure (3 / 5 : ℝ)), x ∉ patchedBad :=
    ae_iff.mpr (by simpa using patchedBad_null)
  filter_upwards [hgood] with x hx
  by_cases hD : x ∈ cantorSet
  · have hu := cantorSet_subset_unitInterval hD
    have h₀ : 0 < x := lt_of_le_of_ne hu.1 fun h => hx (Or.inl (Or.inl h.symm))
    have h₁ : x < 1 := lt_of_le_of_ne hu.2 fun h => hx (Or.inl (Or.inr h))
    exact (patched_deriv_one hD ⟨h₀, h₁⟩).differentiableAt
  · exact ((hasDerivAt_const x (patched x)).congr_of_eventuallyEq
      (patched_off_cantor_locallyEq hD hx)).differentiableAt

private theorem patched_deriv_zero_ae : ∀ᵐ x ∂volume, HasDerivAt patched 0 x := by
  have hb : volume patchedBad = 0 := by
    rw [← hausdorffMeasure_real]
    exact le_antisymm ((Measure.hausdorffMeasure_mono (by norm_num : (3 / 5 : ℝ) ≤ 1) _).trans_eq
      patchedBad_null) bot_le
  have hn : ∀ᵐ x ∂volume, x ∉ cantorSet ∪ patchedBad :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using
      measure_union_null ternaryCantor_volume_null hb)
  filter_upwards [hn] with x hx
  refine (hasDerivAt_const x (patched x)).congr_of_eventuallyEq (patched_off_cantor_locallyEq ?_ ?_)
  · exact fun h => hx (Or.inl h)
  · exact fun h => hx (Or.inr h)

private theorem kept_cantor_positive :
    Measure.hausdorffMeasure (3 / 5 : ℝ) (cantorSet ∩ Ioo 0 1) ≠ 0 := by
  let _ := Measure.nullSingletonClass_hausdorff (X := ℝ) (d := 3 / 5) (by norm_num)
  intro hzero
  apply cantor_positive
  apply measure_mono_null (t := (cantorSet ∩ Ioo 0 1) ∪ ({0, 1} : Set ℝ))
  · intro x hx
    obtain ⟨h₀, h₁⟩ := cantorSet_subset_unitInterval hx
    rcases lt_or_eq_of_le h₀ with hl | hl
    · rcases lt_or_eq_of_le h₁ with hr | hr
      · exact Or.inl ⟨hx, hl, hr⟩
      · exact Or.inr (Or.inr hr)
    · exact Or.inr (Or.inl hl.symm)
  · apply measure_union_null hzero
    rw [Set.insert_eq]
    exact measure_union_null (measure_singleton _) (measure_singleton _)

theorem hausdorff_counterexample : ¬ Assertion :=
  real_witness_refutes (by norm_num) (by norm_num) patched_continuous
    patched_diff_ae patched_deriv_zero_ae kept_cantor_positive
      (fun _ hx => patched_deriv_one hx.1 hx.2)

end HausdorffCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472391.main) :=
  HausdorffCounterexample.hausdorff_counterexample
