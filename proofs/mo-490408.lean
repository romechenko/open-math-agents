import OMAStatements.S_mo_490408

/-!
# Nonnegativity for the classical quintic wave equation

The positive Duhamel kernel is the basis of the positivity argument of
Beceanu and Soffer (arXiv:1605.07713, Proposition 1.12). We derive the
representation for the statement's classical solutions by differentiating
along an incoming characteristic and averaging over the unit sphere.
Rotation invariance cancels the angular Hessian terms. The forward-domain
derivative gives the prescribed right velocity at time zero. On a compact
backward cone, an exponential weight gives a strict bound on the maximum
of the negative part, forcing it to vanish.
-/


open MeasureTheory Set Metric
open scoped Topology Interval

namespace OMA.MO490408
open OMA.S_mo_490408

abbrev UnitDirections := sphere (0 : Space) 1

/-- The fixed backward cone of the point whose sign is being tested. -/
def backwardCone (t : ℝ) (x : Space) : Set (ℝ × Space) :=
  {z | 0 ≤ z.1 ∧ z.1 ≤ t ∧ ‖z.2 - x‖ ≤ t - z.1}

theorem isCompact_backwardCone (t : ℝ) (x : Space) : IsCompact (backwardCone t x) := by
  have hclosed : IsClosed (backwardCone t x) := by
    have h1 : IsClosed {z : ℝ × Space | 0 ≤ z.1} :=
      isClosed_le continuous_const continuous_fst
    have h2 : IsClosed {z : ℝ × Space | z.1 ≤ t} :=
      isClosed_le continuous_fst continuous_const
    have h3 : IsClosed {z : ℝ × Space | ‖z.2 - x‖ ≤ t - z.1} :=
      isClosed_le ((continuous_snd.sub continuous_const).norm)
        (continuous_const.sub continuous_fst)
    exact h1.inter (h2.inter h3)
  apply (isCompact_Icc.prod (isCompact_closedBall x t)).of_isClosed_subset hclosed
  rintro z ⟨h0, ht, hx⟩
  refine ⟨⟨h0, ht⟩, ?_⟩
  rw [mem_closedBall, dist_eq_norm]
  linarith

theorem backwardCone_wave_step {t : ℝ} {x : Space} {z : ℝ × Space}
    (hz : z ∈ backwardCone t x) {r : ℝ} (hr : r ∈ Icc 0 z.1) (w : UnitDirections) :
    (r, z.2 + (z.1 - r) • w.val) ∈ backwardCone t x := by
  rcases hz with ⟨_, hzt, hzx⟩
  refine ⟨hr.1, hr.2.trans hzt, ?_⟩
  have hwr : ‖w.val‖ = 1 := by simpa [mem_sphere, dist_eq_norm] using w.property
  change ‖z.2 + (z.1 - r) • w.val - x‖ ≤ t - r
  rw [add_sub_right_comm]
  calc
    ‖z.2 - x + (z.1 - r) • w.val‖ ≤ ‖z.2 - x‖ + ‖(z.1 - r) • w.val‖ := norm_add_le _ _
    _ = ‖z.2 - x‖ + (z.1 - r) := by
      rw [norm_smul, hwr, mul_one, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.2)]
    _ ≤ t - r := by linarith

noncomputable def sphericalMean (ν : Measure UnitDirections) (f : Space → ℝ)
    (x : Space) (r : ℝ) : ℝ :=
  ∫ w, f (x + r • w.val) ∂ν

noncomputable def waveSource (ν : Measure UnitDirections) (u : ℝ → Space → ℝ)
    (z : ℝ × Space) (r : ℝ) : ℝ :=
  (z.1 - r) * sphericalMean ν (fun y => u r y ^ 5) z.2 (z.1 - r)

/-- A forward wave representation on a compact cone, including the local integrability
needed to compare the source integrals. -/
def HasWaveRepresentation (ν : Measure UnitDirections) (u : ℝ → Space → ℝ)
    (v : Space → ℝ) (t : ℝ) (x : Space) : Prop :=
  ∀ z ∈ backwardCone t x,
    IntervalIntegrable (waveSource ν u z) volume 0 z.1 ∧
      u z.1 z.2 = z.1 * sphericalMean ν v z.2 z.1 + ∫ r in (0 : ℝ)..z.1, waveSource ν u z r

private theorem exp_interval_mul (lam s : ℝ) (hlam : lam ≠ 0) :
    (∫ r in (0 : ℝ)..s, Real.exp (lam * r)) = (Real.exp (lam * s) - 1) / lam := by
  have hd (r : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (lam * x) / lam) (Real.exp (lam * r)) r := by
    have hh := (((hasDerivAt_id r).const_mul lam).exp.div_const lam)
    simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ hlam] using hh
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  simp [sub_div]

theorem nonnegative_of_wave_representation (ν : Measure UnitDirections) [IsProbabilityMeasure ν]
    {u : ℝ → Space → ℝ} {v : Space → ℝ} {t : ℝ} {x : Space} (ht : 0 ≤ t)
    (hu : ContinuousOn (fun z : ℝ × Space => u z.1 z.2) (backwardCone t x))
    (hv : ∀ y, 0 ≤ v y) (hrep : HasWaveRepresentation ν u v t x) : 0 ≤ u t x := by
  let S := backwardCone t x
  have hS : IsCompact S := isCompact_backwardCone t x
  have htx : (t, x) ∈ S := by simp [S, backwardCone, ht]
  obtain ⟨bound, hbound⟩ := hS.exists_bound_of_continuousOn hu
  let B := max bound 1
  have hB1 : 1 ≤ B := le_max_right _ _
  have hB : 0 ≤ B := by linarith
  have hnorm (z) (hz : z ∈ S) : |u z.1 z.2| ≤ B :=
    (by simpa [Real.norm_eq_abs] using hbound z hz : |u z.1 z.2| ≤ bound).trans (le_max_left _ _)
  let C : ℝ := t * B ^ 4
  have hC : 0 ≤ C := mul_nonneg ht (pow_nonneg hB _)
  let lam : ℝ := C + 1
  have hlam : 0 < lam := by dsimp [lam]; linarith
  let F (z : ℝ × Space) : ℝ := Real.exp (-lam * z.1) * max 0 (-u z.1 z.2)
  have hF : ContinuousOn F S :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul
      ((continuous_const.continuousOn : ContinuousOn (fun _ : ℝ × Space => (0 : ℝ)) S).sup hu.neg)
  obtain ⟨p, hp, hpMax⟩ := hS.exists_isMaxOn ⟨(t, x), htx⟩ hF
  let M := F p
  have hM : 0 ≤ M := mul_nonneg (Real.exp_pos _).le (le_max_left _ _)
  have hnegPart (z) (hz : z ∈ S) : max 0 (-u z.1 z.2) ≤ M * Real.exp (lam * z.1) := by
    have he := mul_le_mul_of_nonneg_right (hpMax hz : F z ≤ M) (Real.exp_pos (lam * z.1)).le
    have hunit : Real.exp (-lam * z.1) * Real.exp (lam * z.1) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    change Real.exp (-lam * z.1) * max 0 (-u z.1 z.2) * Real.exp (lam * z.1) ≤ M * Real.exp (lam * z.1) at he
    rwa [mul_right_comm (Real.exp (-lam * z.1)), hunit, one_mul] at he
  have hpow (z) (hz : z ∈ S) : -(B ^ 4 * M * Real.exp (lam * z.1)) ≤ u z.1 z.2 ^ 5 := by
    by_cases hpos : 0 ≤ u z.1 z.2
    · exact (neg_nonpos.mpr (mul_nonneg (mul_nonneg (pow_nonneg hB _) hM) (Real.exp_pos _).le)).trans
        (pow_nonneg hpos _)
    have hnonneg : 0 ≤ -u z.1 z.2 := by linarith
    have hb : -u z.1 z.2 ≤ B := by
      simpa only [abs_of_neg (lt_of_not_ge hpos)] using hnorm z hz
    have hm : -u z.1 z.2 ≤ M * Real.exp (lam * z.1) :=
      (le_max_right _ _).trans (hnegPart z hz)
    have h4 : (-u z.1 z.2) ^ 4 ≤ B ^ 4 := by gcongr
    have hh := mul_le_mul h4 hm hnonneg (pow_nonneg hB 4)
    calc
      -(B ^ 4 * M * Real.exp (lam * z.1)) ≤ -((-u z.1 z.2) ^ 4 * (-u z.1 z.2)) := by
        rw [mul_assoc]
        exact neg_le_neg hh
      _ = u z.1 z.2 ^ 5 := by ring
  have hp0 : 0 ≤ p.1 := hp.1
  have hnew (r : ℝ) (hr : r ∈ Icc (0 : ℝ) p.1) :
      -(C * M) * Real.exp (lam * r) ≤ waveSource ν u p r := by
    let g (w : UnitDirections) := u r (p.2 + (p.1 - r) • w.val) ^ 5
    have hg : Continuous g := by
      have hmap : Continuous (fun w : UnitDirections => (r, p.2 + (p.1 - r) • w.val)) := by fun_prop
      exact (hu.comp_continuous hmap (fun w => backwardCone_wave_step hp hr w)).pow 5
    have hgi : Integrable g ν := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi : -(B ^ 4 * M * Real.exp (lam * r)) ≤ (∫ w, g w ∂ν) := by
      calc
        -(B ^ 4 * M * Real.exp (lam * r)) = (∫ _ : UnitDirections, -(B ^ 4 * M * Real.exp (lam * r)) ∂ν) := by simp
        _ ≤ _ := integral_mono (integrable_const _) hgi (fun w => hpow _ (backwardCone_wave_step hp hr w))
    have hcoef : 0 ≤ p.1 - r := sub_nonneg.mpr hr.2
    have hrt : p.1 - r ≤ t := by have hh := hp.2.1; linarith [hr.1]
    have hfactor : 0 ≤ B ^ 4 * M * Real.exp (lam * r) :=
      mul_nonneg (mul_nonneg (pow_nonneg hB _) hM) (Real.exp_pos _).le
    change -(C * M) * Real.exp (lam * r) ≤ (p.1 - r) * (∫ w, g w ∂ν)
    calc
      -(C * M) * Real.exp (lam * r) = t * (-(B ^ 4 * M * Real.exp (lam * r))) := by dsimp [C]; ring
      _ ≤ (p.1 - r) * (-(B ^ 4 * M * Real.exp (lam * r))) :=
        mul_le_mul_of_nonpos_right hrt (neg_nonpos.mpr hfactor)
      _ ≤ _ := mul_le_mul_of_nonneg_left hi hcoef
  obtain ⟨hi, he⟩ := hrep p hp
  have hfct : Continuous (fun r : ℝ => -(C * M) * Real.exp (lam * r)) := by fun_prop
  have hboundSource : (∫ r in (0 : ℝ)..p.1, -(C * M) * Real.exp (lam * r)) ≤
      (∫ r in (0 : ℝ)..p.1, waveSource ν u p r) :=
    intervalIntegral.integral_mono_on hp0 (hfct.intervalIntegrable 0 p.1) hi hnew
  rw [intervalIntegral.integral_const_mul, exp_interval_mul lam p.1 hlam.ne'] at hboundSource
  have hvMean : 0 ≤ sphericalMean ν v p.2 p.1 := integral_nonneg (fun _ => hv _)
  have hlow : -(C * M) * ((Real.exp (lam * p.1) - 1) / lam) ≤ u p.1 p.2 :=
    hboundSource.trans (he ▸ le_add_of_nonneg_left (mul_nonneg hp0 hvMean))
  have hM0 : M = 0 := by
    by_contra hn
    have hMpos := lt_of_le_of_ne hM (fun he => hn he.symm)
    have hnegative : u p.1 p.2 < 0 := by
      by_contra h
      push Not at h
      have : max 0 (-u p.1 p.2) = 0 := max_eq_left (by linarith)
      exact hn (by simp [M, F, this])
    have hunit : Real.exp (-lam * p.1) * Real.exp (lam * p.1) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    have hpMul := mul_le_mul_of_nonneg_left (neg_le_neg hlow) (Real.exp_pos (-lam * p.1)).le
    have hpEq : M = Real.exp (-lam * p.1) * (-u p.1 p.2) := by
      simp only [M, F, max_eq_right (neg_nonneg.mpr hnegative.le)]
    have hMle : M ≤ C * M / lam := by
      calc
        M = Real.exp (-lam * p.1) * (-u p.1 p.2) := hpEq
        _ ≤
          Real.exp (-lam * p.1) * (- (-(C * M) * ((Real.exp (lam * p.1) - 1) / lam))) := hpMul
        _ ≤ Real.exp (-lam * p.1) * (C * M * (Real.exp (lam * p.1) / lam)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          rw [neg_mul, neg_neg]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hlam.le)
            (mul_nonneg hC hM)
        _ = C * M / lam := by
          calc
            _ = C * M * (Real.exp (-lam * p.1) * Real.exp (lam * p.1)) / lam := by ring
            _ = _ := by rw [hunit, mul_one]
    have hcontra : M * lam ≤ C * M := (le_div_iff₀ hlam).mp hMle
    dsimp [lam] at hcontra
    nlinarith
  have hfinal := hnegPart (t, x) htx
  rw [hM0, zero_mul] at hfinal
  linarith [le_max_right 0 (-u t x)]

end OMA.MO490408

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

namespace OMA.MO490408
open OMA.S_mo_490408

abbrev Directions := sphere (0 : Space) 1

noncomputable def directionsVolume : Measure Directions := (volume : Measure Space).toSphere

noncomputable def directionProbability : Measure Directions :=
  (directionsVolume univ)⁻¹ • directionsVolume

theorem directionsVolume_univ_ne_zero : directionsVolume univ ≠ 0 :=
  (Measure.measure_univ_ne_zero).mpr (Measure.toSphere_ne_zero (volume : Measure Space))

instance : IsProbabilityMeasure directionProbability where
  measure_univ := by
    rw [directionProbability, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel directionsVolume_univ_ne_zero
      (measure_ne_top ((volume : Measure Space).toSphere) _)

noncomputable def transformDirection (R : Space ≃ₗᵢ[ℝ] Space) (w : Directions) : Directions :=
  ⟨R w.val, by
    have hw : ‖w.val‖ = 1 := by simpa [mem_sphere, dist_eq_norm] using w.property
    simpa [mem_sphere, dist_eq_norm] using hw⟩

theorem continuous_transformDirection (R : Space ≃ₗᵢ[ℝ] Space) :
    Continuous (transformDirection R) :=
  (R.continuous.comp continuous_subtype_val).subtype_mk _

theorem directionsVolume_transform (R : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving (transformDirection R) directionsVolume directionsVolume := by
  have hm : Measurable (transformDirection R) := (continuous_transformDirection R).measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, directionsVolume, Measure.toSphere_apply' _ (hm hs),
    Measure.toSphere_apply' _ hs]
  have hc : Ioo (0 : ℝ) 1 • (Subtype.val '' ((transformDirection R) ⁻¹' s)) =
      (R : Space → Space) ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨r, hr, R w.val, ⟨transformDirection R w, hw, rfl⟩, ?_⟩
      exact (R.map_smul r w.val).symm
    · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, h⟩
      let a := transformDirection R.symm w
      have ha : transformDirection R a = w := Subtype.ext (R.apply_symm_apply _)
      refine ⟨r, hr, a.val, ⟨a, by rw [mem_preimage, ha]; exact hw, rfl⟩, ?_⟩
      apply R.injective
      rw [R.map_smul]
      change r • (transformDirection R a).val = R x
      rw [ha]
      exact h
  have hpre (A : Set Space) : volume ((R : Space → Space) ⁻¹' A) = volume A := by
    have h := R.toHomeomorph.measurableEmbedding.map_apply (μ := volume) A
    change Measure.map (R : Space → Space) volume A = volume ((R : Space → Space) ⁻¹' A) at h
    rw [R.measurePreserving.map_eq] at h
    exact h.symm
  rw [hc, hpre]

theorem directionProbability_transform (R : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving (transformDirection R) directionProbability directionProbability := by
  have h := directionsVolume_transform R
  refine ⟨h.measurable, ?_⟩
  rw [directionProbability, Measure.map_smul, h.map_eq]

noncomputable def directionEquiv (R : Space ≃ₗᵢ[ℝ] Space) : Directions ≃ᵐ Directions where
  toFun := transformDirection R
  invFun := transformDirection R.symm
  left_inv := fun w => Subtype.ext (R.symm_apply_apply w.val)
  right_inv := fun w => Subtype.ext (R.apply_symm_apply w.val)
  measurable_toFun := (continuous_transformDirection R).measurable
  measurable_invFun := (continuous_transformDirection R.symm).measurable

theorem integral_transform_direction (R : Space ≃ₗᵢ[ℝ] Space) (f : Directions → ℝ) :
    (∫ w, f (transformDirection R w) ∂directionProbability) =
      ∫ w, f w ∂directionProbability :=
  MeasurePreserving.integral_comp' (f := directionEquiv R) (directionProbability_transform R) f

end OMA.MO490408

open MeasureTheory Set Filter
open scoped Topology

namespace OMA.MO490408

theorem hasDerivAt_integral_of_compact_parameter
    {D : Type*} [TopologicalSpace D] [CompactSpace D] [MeasurableSpace D] [BorelSpace D]
    (ν : Measure D) [IsFiniteMeasure ν] {F F' : ℝ → D → ℝ} {s a b : ℝ}
    (has : a < s) (hsb : s < b)
    (hF : ContinuousOn (fun z : ℝ × D => F z.1 z.2) (Icc a b ×ˢ univ))
    (hF' : ContinuousOn (fun z : ℝ × D => F' z.1 z.2) (Icc a b ×ˢ univ))
    (hderiv : ∀ r ∈ Ioo a b, ∀ d, HasDerivAt (fun x => F x d) (F' r d) r) :
    HasDerivAt (fun x => ∫ d, F x d ∂ν) (∫ d, F' s d ∂ν) s := by
  have hslice {r : ℝ} (hr : r ∈ Icc a b) : Continuous (F r) :=
    hF.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hr, trivial⟩)
  have hs' : s ∈ Icc a b := ⟨has.le, hsb.le⟩
  have hslice' : Continuous (F' s) :=
    hF'.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hs', trivial⟩)
  have hk : IsCompact (Icc a b ×ˢ (univ : Set D)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hF'
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun _ : D => C) (Ioo_mem_nhds has hsb)
    (by
      filter_upwards [Ioo_mem_nhds has hsb] with r hr
      exact (hslice (Ioo_subset_Icc_self hr)).aestronglyMeasurable)
    ((hslice hs').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hslice'.aestronglyMeasurable
    (Eventually.of_forall fun d r hr => hC (r, d) ⟨Ioo_subset_Icc_self hr, trivial⟩)
    (integrable_const C) (Eventually.of_forall fun d r hr => hderiv r hr d)).2

end OMA.MO490408

open scoped BigOperators
namespace OMA.MO490408
open OMA.S_mo_490408

abbrev coordinate (x : Space) (i : Fin 3) : ℝ := x i

noncomputable def axis (i : Fin 3) : Space := EuclideanSpace.single i 1

noncomputable def rotateVector (i j : Fin 3) (θ : ℝ) (x : Space) : Space :=
  x + (((Real.cos θ - 1) * coordinate x i - Real.sin θ * coordinate x j) • axis i) +
    ((Real.sin θ * coordinate x i + (Real.cos θ - 1) * coordinate x j) • axis j)

theorem rotateVector_coordinate {i j : Fin 3} (hij : i ≠ j) (θ : ℝ) (x : Space) (k : Fin 3) :
    coordinate (rotateVector i j θ x) k =
      if k = i then Real.cos θ * coordinate x i - Real.sin θ * coordinate x j
      else if k = j then Real.sin θ * coordinate x i + Real.cos θ * coordinate x j
      else coordinate x k := by
  dsimp [rotateVector, axis, coordinate]
  try simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  by_cases hi : k = i
  · subst k
    simp [Pi.single_apply, hij, hij.symm] <;> ring
  by_cases hj : k = j
  · subst k
    simp [Pi.single_apply, hij, hij.symm] <;> ring
  · simp [hi, hj, Ne.symm hi, Ne.symm hj]

theorem rotateVector_inverse {i j : Fin 3} (hij : i ≠ j) (θ : ℝ) (x : Space) :
    rotateVector i j (-θ) (rotateVector i j θ x) = x := by
  ext k
  change coordinate (rotateVector i j (-θ) (rotateVector i j θ x)) k = coordinate x k
  rw [rotateVector_coordinate hij]
  by_cases hi : k = i
  · subst k
    simp [rotateVector_coordinate hij, hij.symm]
    linear_combination coordinate x i * (Real.sin_sq_add_cos_sq θ)
  by_cases hj : k = j
  · subst k
    simp [rotateVector_coordinate hij, hij.symm]
    linear_combination coordinate x j * (Real.sin_sq_add_cos_sq θ)
  · simp [rotateVector_coordinate hij, hi, hj]

theorem rotateVector_norm {i j : Fin 3} (hij : i ≠ j) (θ : ℝ) (x : Space) :
    ‖rotateVector i j θ x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have hcut (f : Fin 3 → ℝ) :
      ∑ w, f w = ∑ w ∈ (Finset.univ.erase i).erase j, f w + f j + f i := by
    rw [Finset.sum_erase_add _ _ (by simp [hij.symm]), Finset.sum_erase_add _ _ (by simp)]
  change (∑ w, (coordinate (rotateVector i j θ x) w) ^ 2) = ∑ w, (coordinate x w) ^ 2
  rw [hcut, hcut (fun w => (coordinate x w) ^ 2)]
  have hsum :
      (∑ w ∈ (Finset.univ.erase i).erase j, (coordinate (rotateVector i j θ x) w) ^ 2) =
        ∑ w ∈ (Finset.univ.erase i).erase j, (coordinate x w) ^ 2 := by
    apply Finset.sum_congr rfl
    intro w hw
    have hn := Finset.mem_erase.mp hw
    simp [rotateVector_coordinate hij, hn.1, (Finset.mem_erase.mp hn.2).1]
  rw [hsum]
  simp [rotateVector_coordinate hij, hij.symm]
  linear_combination ((coordinate x i) ^ 2 + (coordinate x j) ^ 2) * (Real.sin_sq_add_cos_sq θ)

noncomputable def planeRotation {i j : Fin 3} (hij : i ≠ j) (θ : ℝ) : Space ≃ₗᵢ[ℝ] Space where
  toLinearEquiv :=
    { toFun := rotateVector i j θ
      invFun := rotateVector i j (-θ)
      left_inv := rotateVector_inverse hij θ
      right_inv := by intro x; simpa only [neg_neg] using rotateVector_inverse hij (-θ) x
      map_add' := by
        intro x y
        ext k
        change coordinate (rotateVector i j θ (x + y)) k =
          coordinate (rotateVector i j θ x) k + coordinate (rotateVector i j θ y) k
        simp only [rotateVector_coordinate hij]
        split_ifs <;> simp only [coordinate, PiLp.add_apply] <;> ring
      map_smul' := by
        intro a x
        ext k
        change coordinate (rotateVector i j θ (a • x)) k =
          a * coordinate (rotateVector i j θ x) k
        simp only [rotateVector_coordinate hij]
        split_ifs <;> simp only [coordinate, PiLp.smul_apply, smul_eq_mul] <;> ring }
  norm_map' := rotateVector_norm hij θ

end OMA.MO490408

namespace OMA.MO490408
open OMA.S_mo_490408

abbrev coord3 (w : Space) (i : Fin 3) := w i

noncomputable def coordAxis (i : Fin 3) : Space := EuclideanSpace.single i 1

noncomputable def angularVelocity (i j : Fin 3) (w : Space) : Space :=
  (-coord3 w j) • coordAxis i + coord3 w i • coordAxis j

noncomputable def angularAcceleration (i j : Fin 3) (w : Space) : Space :=
  (-coord3 w i) • coordAxis i + (-coord3 w j) • coordAxis j

theorem coord3_expansion (w : Space) :
    w = coord3 w 0 • coordAxis 0 + coord3 w 1 • coordAxis 1 + coord3 w 2 • coordAxis 2 := by
  ext i
  fin_cases i <;> simp [coord3, coordAxis, PiLp.single_apply]

theorem angular_trace_algebra (B : Space →L[ℝ] Space →L[ℝ] ℝ) (L : Space →L[ℝ] ℝ)
    (w : Space) (hw : ‖w‖ = 1) :
    (B (angularVelocity 0 1 w) (angularVelocity 0 1 w) + L (angularAcceleration 0 1 w)) +
    (B (angularVelocity 0 2 w) (angularVelocity 0 2 w) + L (angularAcceleration 0 2 w)) +
    (B (angularVelocity 1 2 w) (angularVelocity 1 2 w) + L (angularAcceleration 1 2 w)) =
    B (coordAxis 0) (coordAxis 0) + B (coordAxis 1) (coordAxis 1) + B (coordAxis 2) (coordAxis 2) -
      B w w - 2 * L w := by
  let a := coord3 w 0
  let b := coord3 w 1
  let c := coord3 w 2
  let p := coordAxis 0
  let q := coordAxis 1
  let r := coordAxis 2
  have hsum : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
    have he := EuclideanSpace.real_norm_sq_eq w
    rw [hw, one_pow, Fin.sum_univ_three] at he
    exact he.symm
  have hdecomp : w = a • p + b • q + c • r := coord3_expansion w
  have hL : L w = L (a • p + b • q + c • r) := congrArg L hdecomp
  have hB : B w w = B (a • p + b • q + c • r) (a • p + b • q + c • r) :=
    congrArg₂ (fun x y => B x y) hdecomp hdecomp
  change (B ((-b) • p + a • q) ((-b) • p + a • q) + L ((-a) • p + (-b) • q)) +
    (B ((-c) • p + a • r) ((-c) • p + a • r) + L ((-a) • p + (-c) • r)) +
    (B ((-c) • q + b • r) ((-c) • q + b • r) + L ((-b) • q + (-c) • r)) =
    B p p + B q q + B r r - B w w - 2 * L w
  rw [hL, hB]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  linear_combination (B p p + B q q + B r r) * hsum

end OMA.MO490408

namespace OMA.MO490408
open OMA.S_mo_490408

noncomputable def rotateVectorD (i j : Fin 3) (θ : ℝ) (w : Space) : Space :=
  ((-Real.sin θ) * coordinate w i - Real.cos θ * coordinate w j) • axis i +
    (Real.cos θ * coordinate w i - Real.sin θ * coordinate w j) • axis j

noncomputable def rotateVectorDD (i j : Fin 3) (θ : ℝ) (w : Space) : Space :=
  ((-Real.cos θ) * coordinate w i + Real.sin θ * coordinate w j) • axis i +
    ((-Real.sin θ) * coordinate w i - Real.cos θ * coordinate w j) • axis j

theorem hasDerivAt_rotateVector (i j : Fin 3) (θ : ℝ) (w : Space) :
    HasDerivAt (fun s => rotateVector i j s w) (rotateVectorD i j θ w) θ := by
  have hcos := ((Real.hasDerivAt_cos θ).sub_const 1)
  have hsin := Real.hasDerivAt_sin θ
  have h₁ := ((hcos.mul_const (coordinate w i)).sub (hsin.mul_const (coordinate w j))).smul_const (axis i)
  have h₂ := ((hsin.mul_const (coordinate w i)).add (hcos.mul_const (coordinate w j))).smul_const (axis j)
  convert ((hasDerivAt_const θ w).fun_add h₁).fun_add h₂ using 1 <;>
    first | rfl | simp [rotateVector, rotateVectorD, sub_eq_add_neg]

theorem hasDerivAt_rotateVectorD (i j : Fin 3) (θ : ℝ) (w : Space) :
    HasDerivAt (fun s => rotateVectorD i j s w) (rotateVectorDD i j θ w) θ := by
  have hcos := Real.hasDerivAt_cos θ
  have hsin := Real.hasDerivAt_sin θ
  have h₁ := ((hsin.neg.mul_const (coordinate w i)).sub (hcos.mul_const (coordinate w j))).smul_const (axis i)
  have h₂ := ((hcos.mul_const (coordinate w i)).sub (hsin.mul_const (coordinate w j))).smul_const (axis j)
  convert h₁.fun_add h₂ using 1 <;>
    first | rfl | simp [rotateVectorD, rotateVectorDD, sub_eq_add_neg]

theorem rotateVector_zero (i j : Fin 3) (w : Space) : rotateVector i j 0 w = w := by
  simp [rotateVector]

theorem rotateVectorD_zero (i j : Fin 3) (w : Space) :
    rotateVectorD i j 0 w = angularVelocity i j w := by
  simp [rotateVectorD, angularVelocity, axis, coordAxis]

theorem rotateVectorDD_zero (i j : Fin 3) (w : Space) :
    rotateVectorDD i j 0 w = angularAcceleration i j w := by
  simp [rotateVectorDD, angularAcceleration, axis, coordAxis]

end OMA.MO490408

namespace OMA.MO490408
open OMA.S_mo_490408 MeasureTheory Set
open scoped Topology BigOperators

set_option maxHeartbeats 1500000 in
theorem integral_angular_second_eq_zero (f : Space → ℝ) (hf : ContDiff ℝ 2 f)
    (x : Space) (r : ℝ) {i j : Fin 3} (hij : i ≠ j) :
    (∫ w : Directions,
      fderiv ℝ (fderiv ℝ f) (x + r • w.val)
        (r • angularVelocity i j w.val) (r • angularVelocity i j w.val) +
      fderiv ℝ f (x + r • w.val) (r • angularAcceleration i j w.val) ∂directionProbability) = 0 := by
  let ν := directionProbability
  let X (s : ℝ) (w : Directions) := x + r • rotateVector i j s w.val
  let X' (s : ℝ) (w : Directions) := r • rotateVectorD i j s w.val
  let X'' (s : ℝ) (w : Directions) := r • rotateVectorDD i j s w.val
  let F (s : ℝ) (w : Directions) := f (X s w)
  let F' (s : ℝ) (w : Directions) := fderiv ℝ f (X s w) (X' s w)
  let F'' (s : ℝ) (w : Directions) :=
    fderiv ℝ (fderiv ℝ f) (X s w) (X' s w) (X' s w) + fderiv ℝ f (X s w) (X'' s w)
  have hderivX (s : ℝ) (w : Directions) : HasDerivAt (X · w) (X' s w) s := by
    convert (hasDerivAt_const s x).fun_add
      ((hasDerivAt_rotateVector i j s w.val).const_smul r) using 1 <;>
      first | rfl | simp [X, X']
  have hderivX' (s : ℝ) (w : Directions) : HasDerivAt (X' · w) (X'' s w) s :=
    (hasDerivAt_rotateVectorD i j s w.val).const_smul r
  have hDF (s : ℝ) (w : Directions) : HasDerivAt (F · w) (F' s w) s := by
    have hdf : DifferentiableAt ℝ f (X s w) := (hf.differentiable (by decide)) _
    exact hdf.hasFDerivAt.comp_hasDerivAt s (hderivX s w)
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hDF' (s : ℝ) (w : Directions) : HasDerivAt (F' · w) (F'' s w) s := by
    have hdf' : DifferentiableAt ℝ (fderiv ℝ f) (X s w) := (hf'.differentiable (by decide)) _
    have hd₁ : HasDerivAt (fun t => fderiv ℝ f (X t w))
        (fderiv ℝ (fderiv ℝ f) (X s w) (X' s w)) s :=
      hdf'.hasFDerivAt.comp_hasDerivAt s (hderivX s w)
    convert hd₁.clm_apply (hderivX' s w) using 1 <;> simp [F', F'', add_comm]
  have hcoord (k : Fin 3) : Continuous (fun z : ℝ × Directions => coordinate z.2.val k) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).comp
      (continuous_subtype_val.comp continuous_snd)
  have hX : Continuous (fun z : ℝ × Directions => X z.1 z.2) := by
    dsimp only [X, rotateVector]
    fun_prop
  have hX' : Continuous (fun z : ℝ × Directions => X' z.1 z.2) := by
    dsimp only [X', rotateVectorD]
    fun_prop
  have hX'' : Continuous (fun z : ℝ × Directions => X'' z.1 z.2) := by
    dsimp only [X'', rotateVectorDD]
    fun_prop
  have hCF : Continuous (fun z : ℝ × Directions => F z.1 z.2) := hf.continuous.comp hX
  have hcfder : Continuous (fun z : ℝ × Directions => fderiv ℝ f (X z.1 z.2)) :=
    (hf.continuous_fderiv (by decide)).comp hX
  have hCF' : Continuous (fun z : ℝ × Directions => F' z.1 z.2) := hcfder.clm_apply hX'
  have hCF'' : Continuous (fun z : ℝ × Directions => F'' z.1 z.2) :=
    ((((hf'.continuous_fderiv (by decide)).comp hX).clm_apply hX').clm_apply hX').add
      (hcfder.clm_apply hX'')
  have hconst (s : ℝ) : (∫ w, F s w ∂ν) = ∫ w : Directions, f (x + r • w.val) ∂ν :=
    integral_transform_direction (planeRotation hij s) (fun w => f (x + r • w.val))
  have hfirst (s : ℝ) : (∫ w, F' s w ∂ν) = 0 := by
    have hh := hasDerivAt_integral_of_compact_parameter ν (s := s) (a := s - 1) (b := s + 1)
      (by linarith) (by linarith) hCF.continuousOn hCF'.continuousOn (fun y _ w => hDF y w)
    have hzero : HasDerivAt (fun y => ∫ w, F y w ∂ν) 0 s := by
      simp_rw [hconst]
      exact hasDerivAt_const _ _
    exact hh.unique hzero
  have hh := hasDerivAt_integral_of_compact_parameter ν (s := (0 : ℝ)) (a := -1) (b := 1)
    (by norm_num) (by norm_num) hCF'.continuousOn hCF''.continuousOn (fun s _ w => hDF' s w)
  have hz : HasDerivAt (fun y => ∫ w, F' y w ∂ν) 0 0 := by
    simp_rw [hfirst]
    exact hasDerivAt_const _ _
  simpa only [ν, F'', X, X', X'', rotateVector_zero, rotateVectorD_zero, rotateVectorDD_zero] using
    hh.unique hz

end OMA.MO490408

namespace OMA.MO490408
open OMA.S_mo_490408 MeasureTheory Set
open scoped BigOperators

/-- The angular terms integrate to zero. The formula is written without
division by the radius, so it is also meaningful at the cone tip. -/
theorem integral_radial_trace_eq_zero (f : Space → ℝ) (hf : ContDiff ℝ 2 f)
    (x : Space) (r : ℝ) :
    (∫ w : Directions,
      r ^ 2 * ((∑ i : Fin 3, fderiv ℝ (fderiv ℝ f) (x + r • w.val)
        (coordAxis i) (coordAxis i)) -
        fderiv ℝ (fderiv ℝ f) (x + r • w.val) w.val w.val) -
      2 * r * fderiv ℝ f (x + r • w.val) w.val ∂directionProbability) = 0 := by
  let X (w : Directions) := x + r • w.val
  let B (w : Directions) := fderiv ℝ (fderiv ℝ f) (X w)
  let L (w : Directions) := fderiv ℝ f (X w)
  let A (i j : Fin 3) (w : Directions) :=
    B w (r • angularVelocity i j w.val) (r • angularVelocity i j w.val) +
    L w (r • angularAcceleration i j w.val)
  have hcont (i j : Fin 3) : Continuous (A i j) := by
    have hx : Continuous X := continuous_const.add (continuous_subtype_val.const_smul r)
    have hb : Continuous B :=
      (((hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).comp hx)
    have hl : Continuous L := (hf.continuous_fderiv (by norm_num)).comp hx
    have hk (k : Fin 3) : Continuous (fun w : Directions => coord3 w.val k) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).comp continuous_subtype_val
    have hv : Continuous (fun w : Directions => r • angularVelocity i j w.val) :=
      (((hk j).neg.smul continuous_const).add ((hk i).smul continuous_const)).const_smul r
    have ha : Continuous (fun w : Directions => r • angularAcceleration i j w.val) :=
      (((hk i).neg.smul continuous_const).add ((hk j).neg.smul continuous_const)).const_smul r
    exact ((hb.clm_apply hv).clm_apply hv).add (hl.clm_apply ha)
  have hi (i j : Fin 3) : Integrable (A i j) directionProbability :=
    (hcont i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt (w : Directions) : A 0 1 w + A 0 2 w + A 1 2 w =
      r ^ 2 * ((∑ i : Fin 3, B w (coordAxis i) (coordAxis i)) - B w w.val w.val) -
      2 * r * L w w.val := by
    have hnorm : ‖w.val‖ = 1 := by simpa [Directions, Metric.mem_sphere, dist_zero_right] using w.property
    have h := angular_trace_algebra (r ^ 2 • B w) (r • L w) w.val hnorm
    simp only [Fin.sum_univ_three, A, map_smul, smul_apply, smul_eq_mul] at h ⊢
    linear_combination h
  change (∫ w : Directions, r ^ 2 * ((∑ i : Fin 3, B w (coordAxis i) (coordAxis i)) -
    B w w.val w.val) - 2 * r * L w w.val ∂directionProbability) = 0
  simp_rw [← hpt]
  have hsum : (∫ w, A 0 1 w + A 0 2 w + A 1 2 w ∂directionProbability) =
      (∫ w, A 0 1 w ∂directionProbability) + (∫ w, A 0 2 w ∂directionProbability) +
        (∫ w, A 1 2 w ∂directionProbability) := by
    calc
      _ = (∫ w, A 0 1 w + A 0 2 w ∂directionProbability) +
          (∫ w, A 1 2 w ∂directionProbability) := integral_add ((hi 0 1).add (hi 0 2)) (hi 1 2)
      _ = _ := congrArg (· + (∫ w, A 1 2 w ∂directionProbability)) (integral_add (hi 0 1) (hi 0 2))
  have h₀₁ : (∫ w, A 0 1 w ∂directionProbability) = 0 := integral_angular_second_eq_zero f hf x r (by decide)
  have h₀₂ : (∫ w, A 0 2 w ∂directionProbability) = 0 := integral_angular_second_eq_zero f hf x r (by decide)
  have h₁₂ : (∫ w, A 1 2 w ∂directionProbability) = 0 := integral_angular_second_eq_zero f hf x r (by decide)
  linarith

end OMA.MO490408

namespace OMA.MO490408
open Filter Set OMA.S_mo_490408
open scoped Topology

theorem hasDerivAt_affineLine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) (s : ℝ) : HasDerivAt (fun q : ℝ => a + q • b) b s := by
  simpa [id_eq] using (hasDerivAt_const s a).fun_add ((hasDerivAt_id s).smul_const b)

theorem deriv_deriv_affineLine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (a b : E) (s : ℝ) (hf : ContDiffAt ℝ 2 f (a + s • b)) :
    deriv (deriv fun q : ℝ => f (a + q • b)) s =
      fderiv ℝ (fderiv ℝ f) (a + s • b) b b := by
  have hnear : ∀ᶠ p in 𝓝 (a + s • b), DifferentiableAt ℝ f p :=
    hf.eventually (by norm_num) |>.mono fun _ h => h.differentiableAt (by norm_num)
  have hpath := (hasDerivAt_affineLine a b s).continuousAt
  have heq : deriv (fun q : ℝ => f (a + q • b)) =ᶠ[𝓝 s]
      fun q => fderiv ℝ f (a + q • b) b := by
    filter_upwards [hpath.tendsto.eventually hnear] with q hq
    exact (hq.hasFDerivAt.comp_hasDerivAt q (hasDerivAt_affineLine a b q)).deriv
  rw [heq.deriv_eq]
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) (a + s • b) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hc := hdf.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_affineLine a b s)
  exact ((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp_hasDerivAt s hc).deriv

theorem laplacian_eq_trace {f : Space → ℝ} {x : Space} (hf : ContDiffAt ℝ 2 f x) :
    laplacian f x = ∑ i : Fin 3, fderiv ℝ (fderiv ℝ f) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) := by
  unfold laplacian
  apply Finset.sum_congr rfl
  intro i _
  simpa using deriv_deriv_affineLine f x (EuclideanSpace.single i (1 : ℝ)) 0 (by simpa using hf)

end OMA.MO490408

namespace OMA.MO490408
open OMA.S_mo_490408 Set
open scoped Topology

abbrev TimeSpace := ℝ × Space

def spacetime (u : ℝ → Space → ℝ) (z : TimeSpace) : ℝ := u z.1 z.2

def forwardDomain (T : ℝ) : Set TimeSpace := Ico (0 : ℝ) T ×ˢ univ

theorem forwardDomain_mem_nhds {T s : ℝ} (hs : 0 < s) (hT : s < T) (y : Space) :
    forwardDomain T ∈ 𝓝 (s, y) := by
  apply Filter.mem_of_superset
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds (show (s, y) ∈ Ioo 0 T ×ˢ (univ : Set Space) from
      ⟨⟨hs, hT⟩, trivial⟩))
  exact prod_mono Ioo_subset_Ico_self subset_rfl

theorem classical_step_contDiffAt {T : ℝ} {u : ℝ → Space → ℝ}
    (hu : IsClassicalSolution T u) {s : ℝ} (hs : 0 < s) (hT : s < T) (y : Space) :
    ContDiffAt ℝ 2 (spacetime u) (s, y) :=
  hu.1.contDiffAt (forwardDomain_mem_nhds hs hT y)

theorem classical_step_spatial_contDiff {T : ℝ} {u : ℝ → Space → ℝ}
    (hu : IsClassicalSolution T u) {s : ℝ} (hs : 0 < s) (hT : s < T) : ContDiff ℝ 2 (u s) := by
  have hmap : ContDiff ℝ 2 (fun y : Space => (s, y)) := contDiff_const.prodMk contDiff_id
  exact hu.1.comp_contDiff hmap (fun _ => ⟨⟨hs.le, hT⟩, trivial⟩)

theorem fderiv_space_eq {u : ℝ → Space → ℝ} {s : ℝ} {y : Space}
    (hu : ContDiffAt ℝ 2 (spacetime u) (s, y)) (w : Space) :
    fderiv ℝ (spacetime u) (s, y) (0, w) = fderiv ℝ (u s) y w := by
  have hs : ContDiffAt ℝ 2 (u s) y := by
    exact hu.comp y (contDiff_const.prodMk contDiff_id).contDiffAt
  have hp := hasDerivAt_affineLine ((s, y) : TimeSpace) (0, w) 0
  have hq := hasDerivAt_affineLine y w 0
  have hd : DifferentiableAt ℝ (spacetime u) ((s, y) + (0 : ℝ) • ((0, w) : TimeSpace)) :=
    hu.differentiableAt (by norm_num) |> fun h => by simpa using h
  have hd' : DifferentiableAt ℝ (u s) (y + (0 : ℝ) • w) := by
    simpa using hs.differentiableAt (by norm_num)
  have h₁ := (hd.hasFDerivAt.comp_hasDerivAt 0 hp).deriv
  have h₂ := (hd'.hasFDerivAt.comp_hasDerivAt 0 hq).deriv
  have he : (fun q : ℝ => spacetime u ((s, y) + q • (0, w))) = (fun q => u s (y + q • w)) := by
    funext q
    simp [spacetime]
  simp only [Function.comp_def] at h₁ h₂
  rw [he] at h₁
  simpa using h₁.symm.trans h₂

theorem hessian_space_eq {u : ℝ → Space → ℝ} {s : ℝ} {y : Space}
    (hu : ContDiffAt ℝ 2 (spacetime u) (s, y)) (w : Space) :
    fderiv ℝ (fderiv ℝ (spacetime u)) (s, y) (0, w) (0, w) =
      fderiv ℝ (fderiv ℝ (u s)) y w w := by
  have hs : ContDiffAt ℝ 2 (u s) y := by
    exact hu.comp y (contDiff_const.prodMk contDiff_id).contDiffAt
  have h₁ := deriv_deriv_affineLine (spacetime u) (s, y) (0, w) 0 (by simpa using hu)
  have h₂ := deriv_deriv_affineLine (u s) y w 0 (by simpa using hs)
  have he : (fun q : ℝ => spacetime u ((s, y) + q • (0, w))) = (fun q => u s (y + q • w)) := by
    funext q
    simp [spacetime]
  rw [he] at h₁
  simpa using h₁.symm.trans h₂

theorem hessian_time_eq {u : ℝ → Space → ℝ} {s : ℝ} {y : Space}
    (hu : ContDiffAt ℝ 2 (spacetime u) (s, y)) :
    fderiv ℝ (fderiv ℝ (spacetime u)) (s, y) (1, 0) (1, 0) = acceleration u s y := by
  have h₁ := deriv_deriv_affineLine (spacetime u) (0, y) (1, 0) s (by simpa using hu)
  have he : (fun q : ℝ => spacetime u ((0, y) + q • (1, 0))) = (fun q => u q y) := by
    funext q
    simp [spacetime]
  rw [he] at h₁
  simpa [acceleration] using h₁.symm

end OMA.MO490408

namespace OMA.MO490408
open OMA.S_mo_490408 Set Filter
open scoped Topology

def conePoint (t : ℝ) (x w : Space) (s : ℝ) : TimeSpace := (s, x + (t - s) • w)

theorem hasDerivAt_conePoint (t : ℝ) (x w : Space) (s : ℝ) :
    HasDerivAt (conePoint t x w) (1, -w) s := by
  have h : HasDerivAt (fun r : ℝ => t - r) (-1) s := by
    simpa using (hasDerivAt_const s t).fun_sub (hasDerivAt_id s)
  have hx : HasDerivAt (fun q : ℝ => x + (t - q) • w) (-w) s := by
    simpa only [zero_add, neg_one_smul] using (hasDerivAt_const s x).fun_add (h.smul_const w)
  have hid : HasDerivAt (fun q : ℝ => q) 1 s := hasDerivAt_id s
  change HasDerivAt (fun q : ℝ => (q, x + (t - q) • w)) (1, -w) s
  exact hid.prodMk hx

noncomputable def boundaryTrace (T : ℝ) (u : ℝ → Space → ℝ) (t : ℝ) (x w : Space) (s : ℝ) : ℝ :=
  let z := conePoint t x w s
  spacetime u z + (t - s) * fderivWithin ℝ (spacetime u) (forwardDomain T) z (1, w)

theorem hasDerivAt_boundaryTrace {T : ℝ} {u : ℝ → Space → ℝ} {t s : ℝ} {x w : Space}
    (hu : IsClassicalSolution T u) (hs : 0 < s) (hT : s < T) :
    HasDerivAt (boundaryTrace T u t x w)
      ((t - s) * (acceleration u s (x + (t - s) • w) -
        fderiv ℝ (fderiv ℝ (u s)) (x + (t - s) • w) w w) -
        2 * fderiv ℝ (u s) (x + (t - s) • w) w) s := by
  let z := conePoint t x w s
  let e₁ : TimeSpace := (1, 0)
  let e₂ : TimeSpace := (0, w)
  let B := fderiv ℝ (fderiv ℝ (spacetime u)) z
  let L := fderiv ℝ (spacetime u) z
  have hU : ContDiffAt ℝ 2 (spacetime u) z := classical_step_contDiffAt hu hs hT _
  have hd := (hU.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_conePoint t x w s)
  have hdL : DifferentiableAt ℝ (fderiv ℝ (spacetime u)) z :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he := (ContinuousLinearMap.apply ℝ ℝ ((1, w) : TimeSpace)).hasFDerivAt.comp_hasDerivAt s
    (hdL.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_conePoint t x w s))
  have hr : HasDerivAt (fun q : ℝ => t - q) (-1) s := by
    simpa using (hasDerivAt_const s t).fun_sub (hasDerivAt_id s)
  have hfull := hd.fun_add (hr.fun_mul he)
  have hminus : ((1, -w) : TimeSpace) = e₁ - e₂ := by simp [e₁, e₂]
  have hplus : ((1, w) : TimeSpace) = e₁ + e₂ := by simp [e₁, e₂]
  have hsym : B e₁ e₂ = B e₂ e₁ := (hU.isSymmSndFDerivAt (by simp)).eq e₁ e₂
  have hB : B (1, -w) (1, w) = B e₁ e₁ - B e₂ e₂ := by
    rw [hminus, hplus, map_sub]
    simp only [sub_apply, map_add, hsym]
    ring
  have hL : L (1, -w) - L (1, w) = -2 * L e₂ := by
    rw [hminus, hplus, map_sub, map_add]
    ring
  have hcalc : L (1, -w) + ((-1) * L (1, w) + (t - s) * B (1, -w) (1, w)) =
      (t - s) * (B e₁ e₁ - B e₂ e₂) - 2 * L e₂ := by
    rw [hB]
    linarith only [hL]
  have htemp : B e₁ e₁ = acceleration u s (x + (t - s) • w) := hessian_time_eq hU
  have hspace : B e₂ e₂ = fderiv ℝ (fderiv ℝ (u s)) (x + (t - s) • w) w w := hessian_space_eq hU w
  have hgradient : L e₂ = fderiv ℝ (u s) (x + (t - s) • w) w := fderiv_space_eq hU w
  change HasDerivAt (fun q => spacetime u (conePoint t x w q) +
    (t - q) * fderiv ℝ (spacetime u) (conePoint t x w q) (1, w))
      (L (1, -w) + ((-1) * L (1, w) + (t - s) * B (1, -w) (1, w))) s at hfull
  rw [hcalc, htemp, hspace, hgradient] at hfull
  apply hfull.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show s ∈ Ioo 0 T from ⟨hs, hT⟩)] with q hq
  simp only [boundaryTrace, conePoint]
  rw [fderivWithin_of_mem_nhds (forwardDomain_mem_nhds hq.1 hq.2 (x + (t - q) • w))]

end OMA.MO490408

namespace OMA.MO490408
open OMA.S_mo_490408 Set Filter MeasureTheory
open scoped Topology Interval

theorem uniqueDiffOn_forwardDomain (T : ℝ) : UniqueDiffOn ℝ (forwardDomain T) :=
  (uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ

theorem continuousOn_compact_sphere_integral {F : ℝ → Directions → ℝ} {a b : ℝ}
    (hF : ContinuousOn (fun z : ℝ × Directions => F z.1 z.2) (Icc a b ×ˢ univ)) :
    ContinuousOn (fun s => ∫ w, F s w ∂directionProbability) (Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let G (s : Icc a b) (w : Directions) := F s.val w
  have hG : Continuous G.uncurry :=
    hF.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨z.1.property, trivial⟩)
  change Continuous (fun s : Icc a b => ∫ w, G s w ∂directionProbability)
  simpa only [setIntegral_univ] using
    continuous_parametric_integral_of_continuous (μ := directionProbability) hG
      (isCompact_univ : IsCompact (univ : Set Directions))

theorem continuous_conePoint (t : ℝ) (x : Space) :
    Continuous (fun z : ℝ × Directions => conePoint t x z.2.val z.1) := by
  unfold conePoint
  fun_prop

theorem mapsTo_conePoint {T t : ℝ} (ht : t < T) (x : Space) :
    MapsTo (fun z : ℝ × Directions => conePoint t x z.2.val z.1)
      (Icc 0 t ×ˢ univ) (forwardDomain T) := fun _ hz => ⟨⟨hz.1.1, hz.1.2.trans_lt ht⟩, trivial⟩

theorem continuousOn_boundaryTrace {T : ℝ} {u : ℝ → Space → ℝ} {t : ℝ}
    (hu : IsClassicalSolution T u) (ht : t < T) (x : Space) :
    ContinuousOn (fun z : ℝ × Directions => boundaryTrace T u t x z.2.val z.1) (Icc 0 t ×ˢ univ) := by
  have hc := continuous_conePoint t x
  have hm := mapsTo_conePoint ht x
  have hU : ContinuousOn (spacetime u) (forwardDomain T) := hu.1.continuousOn
  have hD : ContinuousOn (fderivWithin ℝ (spacetime u) (forwardDomain T)) (forwardDomain T) :=
    hu.1.continuousOn_fderivWithin (uniqueDiffOn_forwardDomain T) (by norm_num)
  have hv : Continuous (fun z : ℝ × Directions => ((1 : ℝ), z.2.val)) :=
    continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)
  exact (hU.comp hc.continuousOn hm).add
    ((continuous_const.sub continuous_fst).continuousOn.mul ((hD.comp hc.continuousOn hm).clm_apply hv.continuousOn))

theorem initial_gradient {T : ℝ} {u : ℝ → Space → ℝ} {v : Space → ℝ}
    (hT : 0 < T) (hu : IsClassicalSolution T u)
    (hinit : ∀ y, u 0 y = 0 ∧ derivWithin (fun s => u s y) (Ici 0) 0 = v y)
    (y w : Space) : fderivWithin ℝ (spacetime u) (forwardDomain T) (0, y) (1, w) = v y := by
  let D := fderivWithin ℝ (spacetime u) (forwardDomain T) (0, y)
  have hdiff : DifferentiableWithinAt ℝ (spacetime u) (forwardDomain T) (0, y) :=
    (hu.1.differentiableOn (by norm_num)) (0, y) ⟨⟨le_rfl, hT⟩, trivial⟩
  have hgrad : HasFDerivWithinAt (spacetime u) D (forwardDomain T) (0, y) := hdiff.hasFDerivWithinAt
  have htime : D (1, 0) = v y := by
    have hpath : HasDerivWithinAt (fun q : ℝ => (q, y)) (1, 0) (Ico 0 T) 0 :=
      ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 y)).hasDerivWithinAt
    have hm : MapsTo (fun q : ℝ => (q, y)) (Ico 0 T) (forwardDomain T) := fun _ h => ⟨h, trivial⟩
    have hD : HasDerivWithinAt (fun q => u q y) (D (1, 0)) (Ico 0 T) 0 :=
      hgrad.comp_hasDerivWithinAt_of_eq 0 hpath hm rfl
    have heq : Ico (0 : ℝ) T =ᶠ[𝓝 (0 : ℝ)] Ici 0 := by
      filter_upwards [Iio_mem_nhds hT] with q hq
      exact propext ⟨fun h => h.1, fun h => ⟨h, hq⟩⟩
    rw [← hD.derivWithin ((uniqueDiffOn_Ico 0 T) 0 ⟨le_rfl, hT⟩), derivWithin_congr_set heq]
    exact (hinit y).2
  have hspace : D (0, w) = 0 := by
    have hpath : HasDerivWithinAt (fun q : ℝ => ((0 : ℝ), y + q • w)) (0, w) univ 0 :=
      ((hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_affineLine y w 0)).hasDerivWithinAt
    have hm : MapsTo (fun q : ℝ => ((0 : ℝ), y + q • w)) univ (forwardDomain T) :=
      fun _ _ => ⟨⟨le_rfl, hT⟩, trivial⟩
    have hD : HasDerivWithinAt (fun q : ℝ => u 0 (y + q • w)) (D (0, w)) univ 0 :=
      hgrad.comp_hasDerivWithinAt_of_eq 0 hpath hm (by simp)
    have hzero : HasDerivWithinAt (fun q : ℝ => u 0 (y + q • w)) 0 univ 0 := by
      simp_rw [fun q => (hinit (y + q • w)).1]
      exact (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt
    have huniq : UniqueDiffWithinAt ℝ (univ : Set ℝ) 0 := uniqueDiffOn_univ _ trivial
    exact (hD.derivWithin huniq).symm.trans (hzero.derivWithin huniq)
  change D (1, w) = v y
  rw [show ((1, w) : TimeSpace) = (1, 0) + (0, w) by simp, map_add, htime, hspace, add_zero]

end OMA.MO490408

namespace OMA.MO490408
open OMA.S_mo_490408 Set Filter MeasureTheory
open scoped Topology Interval

noncomputable def traceDerivative (u : ℝ → Space → ℝ) (t : ℝ) (x w : Space) (s : ℝ) : ℝ :=
  let z := conePoint t x w s
  let B := fderiv ℝ (fderiv ℝ (spacetime u)) z
  let L := fderiv ℝ (spacetime u) z
  (t - s) * (B (1, 0) (1, 0) - B (0, w) (0, w)) - 2 * L (0, w)

theorem traceDerivative_eq {T : ℝ} {u : ℝ → Space → ℝ} {t s : ℝ} {x w : Space}
    (hu : IsClassicalSolution T u) (hs : 0 < s) (hT : s < T) :
    traceDerivative u t x w s =
      (t - s) * (acceleration u s (x + (t - s) • w) -
        fderiv ℝ (fderiv ℝ (u s)) (x + (t - s) • w) w w) -
        2 * fderiv ℝ (u s) (x + (t - s) • w) w := by
  have h := classical_step_contDiffAt hu hs hT (x + (t - s) • w)
  simp only [traceDerivative, conePoint, hessian_time_eq h, hessian_space_eq h, fderiv_space_eq h]

theorem continuousOn_traceDerivative {T : ℝ} {u : ℝ → Space → ℝ} {t : ℝ}
    (hu : IsClassicalSolution T u) (x : Space) :
    ContinuousOn (fun z : ℝ × Directions => traceDerivative u t x z.2.val z.1) (Ioo 0 T ×ˢ univ) := by
  let D := Ioo (0 : ℝ) T ×ˢ (univ : Set Space)
  let S := Ioo (0 : ℝ) T ×ˢ (univ : Set Directions)
  have hD : IsOpen D := isOpen_Ioo.prod isOpen_univ
  have huD : ContDiffOn ℝ 2 (spacetime u) D := hu.1.mono (prod_mono Ioo_subset_Ico_self subset_rfl)
  have hD₁ : ContDiffOn ℝ 1 (fderiv ℝ (spacetime u)) D := huD.fderiv_of_isOpen hD (by norm_num)
  have hc := (continuous_conePoint t x).continuousOn (s := S)
  have hm : MapsTo (fun z : ℝ × Directions => conePoint t x z.2.val z.1) S D :=
    fun _ hz => ⟨hz.1, trivial⟩
  have hL := (huD.continuousOn_fderiv_of_isOpen hD (by norm_num)).comp hc hm
  have hB := (hD₁.continuousOn_fderiv_of_isOpen hD (by norm_num)).comp hc hm
  have ht : ContinuousOn (fun _ : ℝ × Directions => ((1, 0) : TimeSpace)) S := continuousOn_const
  have hw : ContinuousOn (fun z : ℝ × Directions => ((0, z.2.val) : TimeSpace)) S :=
    (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
  exact ((continuous_const.sub continuous_fst).continuousOn.mul
    (((hB.clm_apply ht).clm_apply ht).sub ((hB.clm_apply hw).clm_apply hw))).sub
    (continuousOn_const.mul (hL.clm_apply hw))

theorem continuousOn_waveSource {T : ℝ} {u : ℝ → Space → ℝ} {t : ℝ}
    (hu : IsClassicalSolution T u) (ht : t < T) (x : Space) :
    ContinuousOn (waveSource directionProbability u (t, x)) (Icc 0 t) := by
  have hU : ContinuousOn (spacetime u) (forwardDomain T) := hu.1.continuousOn
  have h := (hU.comp (continuous_conePoint t x).continuousOn (mapsTo_conePoint ht x)).pow 5
  exact (continuous_const.sub continuous_id).continuousOn.mul (continuousOn_compact_sphere_integral h)

theorem integral_traceDerivative_eq_source {T : ℝ} {u : ℝ → Space → ℝ} {t s : ℝ} {x : Space}
    (hu : IsClassicalSolution T u) (hs : 0 < s) (hst : s < t) (ht : t < T) :
    (∫ w : Directions, traceDerivative u t x w.val s ∂directionProbability) =
      waveSource directionProbability u (t, x) s := by
  let r := t - s
  let f := u s
  let Y (w : Directions) := x + r • w.val
  let E (w : Directions) := r * (laplacian f (Y w) -
        fderiv ℝ (fderiv ℝ f) (Y w) w.val w.val) - 2 * fderiv ℝ f (Y w) w.val
  let G (w : Directions) := r * (f (Y w)) ^ 5
  have hsT := hst.trans ht
  have hf := classical_step_spatial_contDiff hu hs hsT
  have heq (w : Directions) : traceDerivative u t x w.val s = G w + E w := by
    rw [traceDerivative_eq hu hs hsT]
    have hpde := hu.2 s hs hsT (Y w)
    change r * (acceleration u s (Y w) - fderiv ℝ (fderiv ℝ f) (Y w) w.val w.val) -
      2 * fderiv ℝ f (Y w) w.val = G w + E w
    dsimp only [G, E, f]
    linear_combination r * hpde
  have hy : Continuous Y := continuous_const.add (continuous_subtype_val.const_smul r)
  have hw : Continuous (fun w : Directions => w.val) := continuous_subtype_val
  have hL := (hf.continuous_fderiv (by norm_num)).comp hy
  have hB := ((hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).comp hy
  have hlap : Continuous (fun w : Directions => laplacian f (Y w)) := by
    have hsum (w : Directions) := laplacian_eq_trace (f := f) (hf.contDiffAt (x := Y w))
    simp_rw [hsum]
    exact continuous_finset_sum _ fun i _ => (hB.clm_apply continuous_const).clm_apply continuous_const
  have hE : Continuous E := (continuous_const.mul (hlap.sub ((hB.clm_apply hw).clm_apply hw))).sub
    (continuous_const.mul (hL.clm_apply hw))
  have hG : Continuous G := continuous_const.mul ((hf.continuous.comp hy).pow 5)
  have hiE := hE.integrable_of_hasCompactSupport (μ := directionProbability) (HasCompactSupport.of_compactSpace _)
  have hiG := hG.integrable_of_hasCompactSupport (μ := directionProbability) (HasCompactSupport.of_compactSpace _)
  have hzero : (∫ w, r * E w ∂directionProbability) = 0 := by
    have hpt (w : Directions) : r * E w =
      r ^ 2 * ((∑ i : Fin 3, fderiv ℝ (fderiv ℝ f) (Y w) (coordAxis i) (coordAxis i)) -
        fderiv ℝ (fderiv ℝ f) (Y w) w.val w.val) - 2 * r * fderiv ℝ f (Y w) w.val := by
      dsimp only [E]
      rw [laplacian_eq_trace (f := f) (hf.contDiffAt (x := Y w))]
      simp only [coordAxis]
      ring
    simp_rw [hpt]
    exact integral_radial_trace_eq_zero f hf x r
  rw [integral_const_mul] at hzero
  have hr : r ≠ 0 := sub_ne_zero.mpr hst.ne'
  have hzeroE : (∫ w, E w ∂directionProbability) = 0 := (mul_eq_zero.mp hzero).resolve_left hr
  simp_rw [heq]
  calc
    _ = (∫ w, G w ∂directionProbability) + (∫ w, E w ∂directionProbability) := integral_add hiG hiE
    _ = _ := by rw [hzeroE, add_zero]; exact integral_const_mul _ _

end OMA.MO490408

namespace OMA.MO490408
open OMA.S_mo_490408 Set MeasureTheory
open scoped Topology Interval

theorem classical_wave_representation_at {T : ℝ} {u : ℝ → Space → ℝ} {v : Space → ℝ}
    (hT : 0 < T) (hu : IsClassicalSolution T u)
    (hinit : ∀ y, u 0 y = 0 ∧ derivWithin (fun s => u s y) (Ici 0) 0 = v y)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht : t < T) (x : Space) :
    IntervalIntegrable (waveSource directionProbability u (t, x)) volume 0 t ∧
      u t x = t * sphericalMean directionProbability v x t +
        ∫ s in (0 : ℝ)..t, waveSource directionProbability u (t, x) s := by
  let F (s : ℝ) (w : Directions) := boundaryTrace T u t x w.val s
  let χ (s : ℝ) := ∫ w, F s w ∂directionProbability
  have hF : ContinuousOn (fun z : ℝ × Directions => F z.1 z.2) (Icc 0 t ×ˢ univ) :=
    continuousOn_boundaryTrace hu ht x
  have hχ : ContinuousOn χ (Icc 0 t) := continuousOn_compact_sphere_integral hF
  have hI : IntervalIntegrable (waveSource directionProbability u (t, x)) volume 0 t := by
    have hc := continuousOn_waveSource hu ht x
    have hc' : ContinuousOn (waveSource directionProbability u (t, x)) [[0, t]] := by
      simpa only [uIcc_of_le ht₀] using hc
    exact hc'.intervalIntegrable
  have hχ' (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt χ (waveSource directionProbability u (t, x) s) s := by
    have hA : Icc (s / 2) ((s + t) / 2) ⊆ Icc 0 t := by
      intro q hq
      exact ⟨by linarith [hq.1, hs.1], by linarith [hq.2, hs.2]⟩
    have hB : Icc (s / 2) ((s + t) / 2) ⊆ Ioo 0 T := by
      intro q hq
      exact ⟨by linarith [hq.1, hs.1], by linarith [hq.2, hs.2]⟩
    have hcont := (continuousOn_traceDerivative (t := t) hu x).mono (prod_mono hB subset_rfl)
    have hd (q : ℝ) (hq : q ∈ Ioo (s / 2) ((s + t) / 2)) (w : Directions) :
        HasDerivAt (fun y => F y w) (traceDerivative u t x w.val q) q := by
      have hq' := hB (Ioo_subset_Icc_self hq)
      rw [traceDerivative_eq hu hq'.1 hq'.2]
      exact hasDerivAt_boundaryTrace hu hq'.1 hq'.2
    have hderiv := hasDerivAt_integral_of_compact_parameter directionProbability (s := s)
      (a := s / 2) (b := (s + t) / 2) (by linarith [hs.1]) (by linarith [hs.2])
      (hF.mono (prod_mono hA subset_rfl)) hcont hd
    rw [integral_traceDerivative_eq_source hu hs.1 hs.2 ht] at hderiv
    exact hderiv
  have htip : χ t = u t x := by
    have hi (w : Directions) : F t w = u t x := by simp [F, boundaryTrace, conePoint, spacetime]
    simp only [χ, hi, integral_const, probReal_univ, one_smul]
  have hbase : χ 0 = t * sphericalMean directionProbability v x t := by
    have h0 (w : Directions) : F 0 w = t * v (x + t • w.val) := by
      simp only [F, boundaryTrace, conePoint, spacetime, sub_zero]
      rw [(hinit (x + t • w.val)).1, zero_add]
      exact congrArg (t * ·) (initial_gradient hT hu hinit _ _)
    simp only [χ, h0, sphericalMean, integral_const_mul]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₀ hχ hχ' hI
  refine ⟨hI, ?_⟩
  rw [htip, hbase] at he
  linarith

end OMA.MO490408

theorem OMA.solution : type_of% @OMA.S_mo_490408.main := by
  intro T u v hT hu _ _ hv hinit t ht₀ ht x
  have hcont : ContinuousOn (fun z : OMA.MO490408.TimeSpace => u z.1 z.2) (OMA.MO490408.backwardCone t x) := by
    apply hu.1.continuousOn.mono
    intro z hz
    exact ⟨⟨hz.1, hz.2.1.trans_lt ht⟩, trivial⟩
  have hrep : OMA.MO490408.HasWaveRepresentation OMA.MO490408.directionProbability u v t x := by
    intro z hz
    exact OMA.MO490408.classical_wave_representation_at hT hu hinit hz.1 (hz.2.1.trans_lt ht) z.2
  exact OMA.MO490408.nonnegative_of_wave_representation OMA.MO490408.directionProbability ht₀ hcont hv hrep
