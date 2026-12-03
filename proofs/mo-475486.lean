import OMAStatements.S_mo_475486

/-!
The compactly supported averaging kernel in the weak claim cannot exist.
For each y ≥ 1 we construct smooth eigenfunctions equal to one at identity.
Their amplitudes decay away from a triangular subgroup, and dominated
convergence makes their convolutions tend to zero at identity.
-/


open Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise

namespace CasimirMeanValue

open OMA.S_mo_475486 (SL2)

def col (M : Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2) : ℂ :=
  (M 0 j : ℂ) + (M 1 j : ℂ) * Complex.I

theorem col_ne_zero (g : SL2) (j : Fin 2) : col g.val j ≠ 0 := by
  intro h
  have hx := congrArg Complex.re h
  have hy := congrArg Complex.im h
  simp [col, Complex.mul_re, Complex.mul_im] at hx hy
  have he : Matrix.det g.val = 1 := g.property
  rw [Matrix.det_fin_two] at he
  fin_cases j
  · change g.val 0 0 = 0 at hx
    change g.val 1 0 = 0 at hy
    simp [hx, hy] at he
  · change g.val 0 1 = 0 at hx
    change g.val 1 1 = 0 at hy
    simp [hx, hy] at he

theorem col_smooth (j : Fin 2) :
    ContDiff ℝ ∞ (fun M : Matrix (Fin 2) (Fin 2) ℝ => col M j) := by
  have h₀ : ContDiff ℝ ∞ (fun M : Matrix (Fin 2) (Fin 2) ℝ => (M 0 j : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (by fun_prop)
  have h₁ : ContDiff ℝ ∞ (fun M : Matrix (Fin 2) (Fin 2) ℝ => (M 1 j : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (by fun_prop)
  exact h₀.add (h₁.mul contDiff_const)

noncomputable def exponent (r : ℝ) : ℂ := -1 + (r : ℂ) * Complex.I

noncomputable def angular (z : ℂ) : ℂ := (1 + z / (‖z‖ : ℂ)) / 2

noncomputable def profile (r : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (exponent r * (Real.log ‖z‖ : ℂ)) * angular z ^ n

noncomputable def eigen (r : ℝ) (n : ℕ) (g : SL2) : ℂ :=
  profile r n (col g.val 0)

theorem eigen_at_one (r : ℝ) (n : ℕ) : eigen r n 1 = 1 := by
  have h : col ((1 : SL2).val) 0 = 1 := by norm_num [col, Matrix.one_apply]
  rw [eigen, h]
  norm_num [profile, angular]

theorem profile_homogeneous {s : ℝ} (hs : 0 < s) (r : ℝ) (n : ℕ)
    {z : ℂ} (hz : z ≠ 0) :
    profile r n ((s : ℂ) * z) =
      Complex.exp (exponent r * (Real.log s : ℂ)) * profile r n z := by
  have hsz : ‖(s : ℂ) * z‖ = s * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hz' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  have hang : angular ((s : ℂ) * z) = angular z := by
    unfold angular
    rw [hsz, Complex.ofReal_mul, mul_div_mul_left _ _ hs']
  rw [profile, profile, hsz, hang, Real.log_mul hs.ne' (norm_ne_zero_iff.mpr hz),
    Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]

theorem angular_norm_le (z : ℂ) : ‖angular z‖ ≤ 1 := by
  have h : ‖z / (‖z‖ : ℂ)‖ ≤ 1 := by
    by_cases hz : z = 0
    · simp [hz]
    · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz)]
  rw [angular, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  have hsum := norm_add_le (1 : ℂ) (z / (‖z‖ : ℂ))
  rw [norm_one] at hsum
  exact hsum.trans (by linarith)

theorem angular_norm_lt {z : ℂ} (hz : z.im ≠ 0) : ‖angular z‖ < 1 := by
  have hn : z ≠ 0 := fun he => hz (by simp [he])
  let w := z / (‖z‖ : ℂ)
  have hw : ‖w‖ = 1 := by
    simp [w, Complex.norm_real, norm_ne_zero_iff.mpr hn]
  have hwim : w.im ≠ 0 := by
    rw [show w.im = z.im / ‖z‖ by simp [w, Complex.div_ofReal]]
    exact div_ne_zero hz (norm_ne_zero_iff.mpr hn)
  have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have hh : ‖w‖ ^ 2 = (1 : ℝ) := by rw [hw]; norm_num
    rw [Complex.sq_norm] at hh
    simpa only [Complex.normSq_apply, pow_two] using hh
  have hre : w.re < 1 := by
    have hpos : 0 < w.im ^ 2 := sq_pos_of_ne_zero hwim
    nlinarith [sq_nonneg (w.re - 1)]
  have hsum : ‖1 + w‖ ^ 2 < 4 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, ← pow_two]
    nlinarith
  change ‖((1 + w) / 2 : ℂ)‖ < 1
  rw [norm_div]
  rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
  rw [div_lt_one (by norm_num : (0 : ℝ) < 2)]
  nlinarith [norm_nonneg (1 + w)]

theorem profile_bound (r : ℝ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ‖profile r n z‖ ≤ ‖z‖⁻¹ := by
  have hrad : ‖Complex.exp (exponent r * (Real.log ‖z‖ : ℂ))‖ = ‖z‖⁻¹ := by
    rw [Complex.norm_exp]
    simp [exponent, Complex.mul_re, Real.exp_neg,
      Real.exp_log (norm_pos_iff.mpr hz)]
  rw [profile, norm_mul, norm_pow, hrad]
  exact mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (norm_nonneg _) (angular_norm_le z))

theorem profile_tendsto_zero (r : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n => profile r n z) atTop (𝓝 0) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (angular_norm_lt hz)
  simpa only [profile, mul_zero] using tendsto_const_nhds.mul hp

private noncomputable def positiveClamp (r u : ℝ) : ℝ :=
  r + (u - r) * Real.smoothTransition ((u - r) / r)

private theorem positiveClamp_pos {r : ℝ} (hr : 0 < r) (u : ℝ) :
    0 < positiveClamp r u := by
  unfold positiveClamp
  by_cases hu : u ≤ r
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hr.le)]
    simpa using hr
  · have h := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hu)) (Real.smoothTransition.nonneg ((u - r) / r))
    linarith

private theorem positiveClamp_eq {r : ℝ} (hr : 0 < r) {u : ℝ} (hu : 2 * r ≤ u) :
    positiveClamp r u = u := by
  unfold positiveClamp
  rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hr]; linarith)]
  ring

private theorem positiveClamp_smooth (r : ℝ) :
    ContDiff ℝ ∞ (positiveClamp r) := by
  unfold positiveClamp
  fun_prop

noncomputable def extendedProfile (r : ℝ) (n : ℕ) (δ : ℝ) (z : ℂ) : ℂ :=
  let q := Real.sqrt (positiveClamp δ (Complex.normSq z))
  Complex.exp (exponent r * (Real.log q : ℂ)) * (((1 + z / (q : ℂ)) / 2)^n)

theorem extendedProfile_smooth (r : ℝ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (extendedProfile r n δ) := by
  have hsq : ContDiff ℝ ∞ (Complex.normSq : ℂ → ℝ) := by
    have hre := Complex.reCLM.contDiff (n := ∞)
    have him := Complex.imCLM.contDiff (n := ∞)
    change ContDiff ℝ ∞ (fun z : ℂ => z.re * z.re + z.im * z.im)
    exact (hre.mul hre).add (him.mul him)
  have hs : ContDiff ℝ ∞ (fun z => positiveClamp δ (Complex.normSq z)) :=
    (positiveClamp_smooth δ).comp hsq
  have hpos (z : ℂ) : 0 < Real.sqrt (positiveClamp δ (Complex.normSq z)) :=
    Real.sqrt_pos.2 (positiveClamp_pos hδ _)
  have hq := hs.sqrt (fun z => (positiveClamp_pos hδ _).ne')
  have hlog := hq.log (fun z => (hpos z).ne')
  have hlogComplex : ContDiff ℝ ∞ (fun z => (Real.log (Real.sqrt (positiveClamp δ (Complex.normSq z))) : ℂ)) := by
    exact Complex.ofRealCLM.contDiff.comp hlog
  have hrad : ContDiff ℝ ∞
      (fun z => Complex.exp (exponent r * (Real.log (Real.sqrt (positiveClamp δ (Complex.normSq z))) : ℂ))) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp (contDiff_const.mul hlogComplex)
  have hqInv := hq.inv (fun z => (hpos z).ne')
  have hqInvC : ContDiff ℝ ∞ (fun z => (↑((Real.sqrt (positiveClamp δ (Complex.normSq z)))⁻¹) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hqInv
  have hquot : ContDiff ℝ ∞ (fun z : ℂ => z / (Real.sqrt (positiveClamp δ (Complex.normSq z)) : ℂ)) := by
    simpa only [id_eq, div_eq_mul_inv, Complex.ofReal_inv] using (contDiff_id.mul hqInvC)
  have hang : ContDiff ℝ ∞ (fun z : ℂ => ((1 + z / (Real.sqrt (positiveClamp δ (Complex.normSq z)) : ℂ)) / 2) ^ n) :=
    ((contDiff_const.add hquot).div_const (2 : ℂ)).pow n
  exact hrad.mul hang

theorem extendedProfile_eq (r : ℝ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : 2 * δ ≤ Complex.normSq z) : extendedProfile r n δ z = profile r n z := by
  unfold extendedProfile profile angular
  rw [positiveClamp_eq hδ hz, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg z)]

theorem eigen_smooth (r : ℝ) (n : ℕ) : OMA.S_mo_475486.Smooth (eigen r n) := by
  intro g
  let δ := Complex.normSq (col g.val 0) / 4
  have hpos : 0 < Complex.normSq (col g.val 0) := Complex.normSq_pos.2 (col_ne_zero g 0)
  have hδ : 0 < δ := by positivity
  refine ⟨fun M => extendedProfile r n δ (col M 0),
    (extendedProfile_smooth r n hδ).comp (col_smooth 0), ?_⟩
  have hcont : Continuous (fun g : SL2 => Complex.normSq (col g.val 0)) :=
    Complex.continuous_normSq.comp ((col_smooth 0).continuous.comp continuous_subtype_val)
  have hnear : {h : SL2 | 2 * δ < Complex.normSq (col h.val 0)} ∈ 𝓝 g :=
    (isOpen_lt continuous_const hcont).mem_nhds (by change 2 * δ < _; dsimp [δ]; linarith)
  filter_upwards [hnear] with h hh
  exact (extendedProfile_eq r n hδ hh.le).symm

end CasimirMeanValue

open Set MeasureTheory
open scoped Pointwise Matrix.Norms.Elementwise ENNReal Function

namespace CasimirMeanValue

open OMA.S_mo_475486 (SL2)

local instance : MeasurableSpace SL2 := borel SL2
local instance : BorelSpace SL2 := ⟨rfl⟩

def triangular : Set SL2 := {g | g.val 1 0 = 0}

theorem triangular_closed : IsClosed triangular := by
  have h : Continuous (fun g : SL2 => g.val 1 0) := by fun_prop
  exact isClosed_eq h continuous_const

def lowerShift (t : ℝ) : SL2 :=
  ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩

private theorem lowerShift_continuous : Continuous lowerShift := by
  unfold lowerShift
  apply Continuous.subtype_mk
  fun_prop

private theorem lowerShift00 (t : ℝ) (g : SL2) :
    ((lowerShift t) * g).val 0 0 = g.val 0 0 := by
  change (!![1, 0; t, 1] * g.val) 0 0 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem lowerShift10 (t : ℝ) (g : SL2) :
    ((lowerShift t) * g).val 1 0 = t * g.val 0 0 + g.val 1 0 := by
  change (!![1, 0; t, 1] * g.val) 1 0 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem triangular_pivot {g : SL2} (hg : g ∈ triangular) :
    g.val 0 0 ≠ 0 := by
  intro h
  have hd : Matrix.det g.val = 1 := g.property
  have hg' : g.val 1 0 = 0 := hg
  simp only [Matrix.det_fin_two, h, hg', zero_mul, mul_zero, sub_zero, zero_ne_one] at hd

private noncomputable def shifts (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem shifts_injective : Function.Injective shifts := by
  intro n m h
  have he : (n : ℝ) + 1 = (m : ℝ) + 1 := inv_injective h
  exact_mod_cast add_right_cancel he

private theorem shifts_mem (n : ℕ) : shifts n ∈ Icc (0 : ℝ) 1 := by
  unfold shifts
  refine ⟨by positivity, ?_⟩
  rw [inv_le_one₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem triangular_inter_compact_null (μ : Measure SL2) [μ.IsHaarMeasure]
    {K : Set SL2} (hK : IsCompact K) :
    μ (K ∩ triangular) = 0 := by
  let S := K ∩ triangular
  let T (n : ℕ) := (fun g => lowerShift (shifts n) * g) '' S
  have hS : MeasurableSet S := hK.isClosed.measurableSet.inter triangular_closed.measurableSet
  have hmeas (n : ℕ) : MeasurableSet (T n) := by
    simpa only [T, Set.image_mul_left] using
      (measurable_const_mul (lowerShift (shifts n))⁻¹) hS
  have hmass (n : ℕ) : μ (T n) = μ S := by
    rw [show T n = (fun g => (lowerShift (shifts n))⁻¹ * g) ⁻¹' S by exact Set.image_mul_left]
    exact measure_preimage_mul _ _ _
  have hpair : Pairwise (Disjoint on T) := by
    intro i j hij
    change Disjoint (T i) (T j)
    rw [Set.disjoint_left]
    rintro g ⟨a, ⟨haK, haT⟩, rfl⟩ ⟨b, ⟨hbK, hbT⟩, heq⟩
    have h₀ := congrArg (fun M : SL2 => M.val 0 0) heq
    have h₁ := congrArg (fun M : SL2 => M.val 1 0) heq
    change a.val 1 0 = 0 at haT
    change b.val 1 0 = 0 at hbT
    simp only [lowerShift00] at h₀
    simp only [lowerShift10, haT, hbT, add_zero, h₀] at h₁
    exact hij (shifts_injective (mul_right_cancel₀ (triangular_pivot haT) h₁.symm))
  let B := lowerShift '' Icc (0 : ℝ) 1
  have hB : IsCompact B := isCompact_Icc.image lowerShift_continuous
  have hsub : (⋃ n, T n) ⊆ B * K := by
    rintro g hg
    obtain ⟨n, a, ha, rfl⟩ := Set.mem_iUnion.1 hg
    exact Set.mem_mul.2 ⟨_, ⟨shifts n, shifts_mem n, rfl⟩, _, ha.1, rfl⟩
  by_contra hn
  apply lt_irrefl (∞ : ℝ≥0∞)
  calc
    (⊤ : ℝ≥0∞) = ∑' _ : ℕ, μ S := (ENNReal.tsum_const_eq_top_of_ne_zero hn).symm
    _ = ∑' n, μ (T n) := tsum_congr fun n => (hmass n).symm
    _ = μ (⋃ n, T n) := (measure_iUnion hpair hmeas).symm
    _ ≤ μ (B * K) := measure_mono hsub
    _ < ⊤ := (hB.mul hK).measure_lt_top

end CasimirMeanValue

open Filter Set MeasureTheory
open scoped Topology Matrix.Norms.Elementwise

namespace CasimirMeanValue

open OMA.S_mo_475486 (SL2 Kernel convolve)

local instance : MeasurableSpace SL2 := borel SL2
local instance : BorelSpace SL2 := ⟨rfl⟩

theorem eigen_continuous (r : ℝ) (n : ℕ) : Continuous (eigen r n) := by
  apply continuous_iff_continuousAt.2
  intro g
  obtain ⟨f, hf, heq⟩ := eigen_smooth r n g
  exact (hf.continuous.comp continuous_subtype_val).continuousAt.congr_of_eventuallyEq heq

private theorem col_inv_im (g : SL2) : (col g⁻¹.val 0).im = -g.val 1 0 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [col, Complex.mul_im]

theorem convolution_tendsto_zero (μ : Measure SL2) [μ.IsHaarMeasure]
    {V : SL2 → ℂ} (hV : Kernel V) (r : ℝ) :
    Tendsto (fun n => convolve μ V (eigen r n) 1) atTop (𝓝 0) := by
  obtain ⟨hVm, hVc, C, hC⟩ := hV
  let K := tsupport V
  have hK : IsCompact K := hVc
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  let L (h : SL2) := ‖col (h⁻¹ : SL2).val 0‖⁻¹
  have hL : Continuous L := by
    have hcont : Continuous (fun h : SL2 => col (h⁻¹ : SL2).val 0) :=
      (col_smooth 0).continuous.comp (continuous_subtype_val.comp continuous_inv)
    exact hcont.norm.inv₀ (fun h => norm_ne_zero_iff.mpr (col_ne_zero (h⁻¹) 0))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hL.continuousOn
  have hC₀ : 0 ≤ C := (norm_nonneg (V 1)).trans (hC 1)
  have hzero : ∀ h ∉ K, V h = 0 := by
    intro h hh
    by_contra hv
    exact hh (subset_tsupport V hv)
  let bound : SL2 → ℝ := K.indicator (fun _ => C * max M 0)
  have hbound : Integrable bound μ := by
    apply (integrable_indicator_iff hKm).2
    let : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := μ)⟩
    exact integrable_const _
  have hnull : ∀ᵐ h ∂μ, h ∉ K ∩ triangular :=
    ae_iff.2 (by simpa using triangular_inter_compact_null μ hK)
  have hlim := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n h => V h * eigen r n h⁻¹) (f := fun _ => (0 : ℂ)) bound
    (fun n => (hVm.mul ((eigen_continuous r n).comp continuous_inv).measurable).aestronglyMeasurable)
    hbound ?_ ?_
  · simpa only [convolve, mul_one, integral_zero] using hlim
  · intro n
    refine Eventually.of_forall fun h => ?_
    by_cases hh : h ∈ K
    · change ‖V h * eigen r n h⁻¹‖ ≤ K.indicator (fun _ => C * max M 0) h
      rw [indicator_of_mem hh, norm_mul]
      have he := profile_bound r n (col_ne_zero (h⁻¹) 0)
      have hM' : L h ≤ max M 0 := (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM h hh).trans (le_max_left _ _))
      exact mul_le_mul (hC h) (he.trans hM') (norm_nonneg _) hC₀
    · simp [bound, hh, hzero h hh]
  · filter_upwards [hnull] with h hh
    by_cases hv : V h = 0
    · simp [hv]
    · have hK' : h ∈ K := subset_tsupport V hv
      have hinv : (col (h⁻¹ : SL2).val 0).im ≠ 0 := by
        rw [col_inv_im, neg_ne_zero]
        exact fun he => hh ⟨hK', he⟩
      simpa only [eigen, mul_zero] using tendsto_const_nhds.mul (profile_tendsto_zero r hinv)

end CasimirMeanValue

open Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise

namespace CasimirMeanValue

open OMA.S_mo_475486 (SL2 along aCurve bCurve kCurve)

theorem aCurve_add (s t : ℝ) : aCurve (s + t) = aCurve s * aCurve t := by
  apply Subtype.ext
  change (aCurve (s + t)).val = (aCurve s).val * (aCurve t).val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [aCurve, Matrix.mul_apply, Fin.sum_univ_two, Real.exp_add, neg_add_rev, mul_comm]

theorem bCurve_add (s t : ℝ) : bCurve (s + t) = bCurve s * bCurve t := by
  apply Subtype.ext
  change (bCurve (s + t)).val = (bCurve s).val * (bCurve t).val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bCurve, Matrix.mul_apply, Fin.sum_univ_two, Real.cosh_add, Real.sinh_add] <;> ring

theorem kCurve_add (s t : ℝ) : kCurve (s + t) = kCurve s * kCurve t := by
  apply Subtype.ext
  change (kCurve (s + t)).val = (kCurve s).val * (kCurve t).val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kCurve, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

theorem alongAlong {γ : ℝ → SL2} (hγ : ∀ s t, γ (s + t) = γ s * γ t) (ψ : SL2 → ℂ) (g : SL2) :
    along γ (along γ ψ) g = deriv (deriv (fun t => ψ (g * γ t))) 0 := by
  have heq : (fun t => along γ ψ (g * γ t)) = deriv (fun t => ψ (g * γ t)) := by
    funext t
    unfold along
    have hmul : (fun s => ψ ((g * γ t) * γ s)) = fun s => ψ (g * γ (s + t)) := by
      funext s
      rw [mul_assoc, ← hγ, add_comm t s]
    rw [hmul]
    simpa only [zero_add] using deriv_comp_add_const (fun t => ψ (g * γ t)) t 0
  unfold along
  change deriv (fun t => along γ ψ (g * γ t)) 0 = _
  rw [heq]

theorem alongColA (g : SL2) (t : ℝ) :
    col (g * aCurve t).val 0 = (Real.exp t : ℂ) * col g.val 0 := by
  change col (g.val * (aCurve t).val) 0 = _
  simp [col, aCurve, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem alongColB (g : SL2) (t : ℝ) :
    col (g * bCurve t).val 0 =
      (Real.cosh t : ℂ) * col g.val 0 + (Real.sinh t : ℂ) * col g.val 1 := by
  change col (g.val * (bCurve t).val) 0 = _
  simp [col, bCurve, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem alongColK (g : SL2) (t : ℝ) :
    col (g * kCurve t).val 0 =
      (Real.cos t : ℂ) * col g.val 0 - (Real.sin t : ℂ) * col g.val 1 := by
  change col (g.val * (kCurve t).val) 0 = _
  simp [col, kCurve, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem secondJet {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f)
    {γ γ' : ℝ → ℂ} {z v a : ℂ} (hz : γ 0 = z) (hv : γ' 0 = v)
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : HasDerivAt γ' a 0) :
    deriv (deriv (fun t => f (γ t))) 0 =
      fderiv ℝ (fderiv ℝ f) z v v + fderiv ℝ f z a := by
  have hf₁ := hf.differentiable (by norm_num)
  have hf₂ : DifferentiableAt ℝ (fderiv ℝ f) (γ 0) :=
    (hf.contDiffAt.fderiv_right_succ (n := 1)).differentiableAt (by norm_num)
  have heq : deriv (fun t => f (γ t)) = fun t => fderiv ℝ f (γ t) (γ' t) := by
    funext t
    exact (((hf₁ (γ t)).hasFDerivAt).comp_hasDerivAt t (hγ t)).deriv
  rw [heq]
  have hc := hf₂.hasFDerivAt.comp_hasDerivAt 0 (hγ 0)
  simpa only [Function.comp_apply, hz, hv] using (hc.clm_apply hγ').deriv

theorem secondHyperbolic {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f) (z w : ℂ) :
    deriv (deriv (fun t : ℝ => f ((Real.cosh t : ℂ) * z + (Real.sinh t : ℂ) * w))) 0 =
      fderiv ℝ (fderiv ℝ f) z w w + fderiv ℝ f z z := by
  let γ (t : ℝ) := (Real.cosh t : ℂ) * z + (Real.sinh t : ℂ) * w
  let γ' (t : ℝ) := (Real.sinh t : ℂ) * z + (Real.cosh t : ℂ) * w
  have hγ (t : ℝ) : HasDerivAt γ (γ' t) t :=
    ((Real.hasDerivAt_cosh t).ofReal_comp.mul_const z).add
      ((Real.hasDerivAt_sinh t).ofReal_comp.mul_const w)
  have hγ' : HasDerivAt γ' z 0 := by
    simpa only [γ', Pi.add_def, Real.cosh_zero, Real.sinh_zero, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero] using (((Real.hasDerivAt_sinh 0).ofReal_comp.mul_const z).add
      ((Real.hasDerivAt_cosh 0).ofReal_comp.mul_const w))
  exact secondJet hf (by simp) (by simp [γ']) hγ hγ'

theorem secondCircular {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f) (z w : ℂ) :
    deriv (deriv (fun t : ℝ => f ((Real.cos t : ℂ) * z - (Real.sin t : ℂ) * w))) 0 =
      fderiv ℝ (fderiv ℝ f) z w w - fderiv ℝ f z z := by
  let γ (t : ℝ) := (Real.cos t : ℂ) * z - (Real.sin t : ℂ) * w
  let γ' (t : ℝ) := -(Real.sin t : ℂ) * z - (Real.cos t : ℂ) * w
  have hγ (t : ℝ) : HasDerivAt γ (γ' t) t := by
    simpa only [γ, γ', Pi.sub_def, Complex.ofReal_neg] using (((Real.hasDerivAt_cos t).ofReal_comp.mul_const z).sub
      ((Real.hasDerivAt_sin t).ofReal_comp.mul_const w))
  have hγ' : HasDerivAt γ' (-z) 0 := by
    simpa only [γ', Pi.sub_def, Pi.neg_def, neg_mul, Real.sin_zero, Real.cos_zero, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul, neg_zero, sub_zero] using (((Real.hasDerivAt_sin 0).ofReal_comp.neg.mul_const z).sub
      ((Real.hasDerivAt_cos 0).ofReal_comp.mul_const w))
  have h := secondJet hf (γ := γ) (γ' := γ') (z := z) (v := -w) (a := -z)
    (by simp [γ]) (by simp [γ']) hγ hγ'
  simpa only [γ, map_neg, neg_apply, neg_neg, sub_eq_add_neg] using h

theorem secondAlong_sub {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f) (g : SL2) :
    along bCurve (along bCurve (fun h => f (col h.val 0))) g -
      along kCurve (along kCurve (fun h => f (col h.val 0))) g =
        2 * fderiv ℝ f (col g.val 0) (col g.val 0) := by
  rw [alongAlong bCurve_add, alongAlong kCurve_add]
  simp only [alongColB, alongColK]
  rw [secondHyperbolic hf, secondCircular hf]
  ring

end CasimirMeanValue

open Filter Set MeasureTheory
open scoped ContDiff Topology Matrix.Norms.Elementwise

namespace CasimirMeanValue

open OMA.S_mo_475486 (SL2 along aCurve bCurve kCurve casimir Eigenfunction Weak Strong)

local instance : MeasurableSpace SL2 := borel SL2
local instance : BorelSpace SL2 := ⟨rfl⟩

private theorem profile_local (r : ℝ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧ profile r n =ᶠ[𝓝 z] f := by
  let δ := Complex.normSq z / 4
  have ht : 0 < Complex.normSq z := Complex.normSq_pos.2 hz
  have hδ : 0 < δ := by positivity
  refine ⟨extendedProfile r n δ, extendedProfile_smooth r n hδ, ?_⟩
  have hnear : {w : ℂ | 2 * δ < Complex.normSq w} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_normSq).mem_nhds (by dsimp [δ]; linarith)
  filter_upwards [hnear] with w hw
  exact (extendedProfile_eq r n hδ hw.le).symm

private theorem second_deriv_congr {f g : ℝ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    deriv (deriv f) 0 = deriv (deriv g) 0 := by
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), f =ᶠ[𝓝 t] g := eventually_eventually_nhds.2 h
  have he : deriv f =ᶠ[𝓝 (0 : ℝ)] deriv g :=
    hnear.mono fun _ ht => Filter.EventuallyEq.deriv_eq ht
  exact he.deriv_eq

private theorem radialFormula (r : ℝ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) (t : ℝ) :
    profile r n ((Real.exp t : ℂ) * z) =
      Complex.exp (exponent r * (t : ℂ)) * profile r n z := by
  rw [profile_homogeneous (Real.exp_pos t) r n hz, Real.log_exp]

private theorem radialDerivative (r : ℝ) (v : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (exponent r * (s : ℂ)) * v)
      (Complex.exp (exponent r * (t : ℂ)) * (exponent r * v)) t := by
  have hs : HasDerivAt (fun s : ℝ => exponent r * (s : ℂ)) (exponent r) t := by
    simpa only [id_eq, Complex.ofReal_one, mul_one] using
      ((hasDerivAt_id t).ofReal_comp.const_mul (exponent r))
  simpa only [mul_assoc] using (hs.cexp.mul_const v)

private theorem radialSecond (r : ℝ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    deriv (deriv (fun t : ℝ => profile r n ((Real.exp t : ℂ) * z))) 0 =
      exponent r * (exponent r * profile r n z) := by
  simp_rw [radialFormula r n hz]
  have hderiv : deriv (fun s : ℝ => Complex.exp (exponent r * (s : ℂ)) * profile r n z) =
      fun s : ℝ => Complex.exp (exponent r * (s : ℂ)) * (exponent r * profile r n z) :=
    funext fun s => (radialDerivative r (profile r n z) s).deriv
  rw [hderiv]
  simpa using (radialDerivative r (exponent r * profile r n z) 0).deriv

private theorem radialFrechet (r : ℝ) (n : ℕ) {z : ℂ} (hz : z ≠ 0)
    {f : ℂ → ℂ} (hf : DifferentiableAt ℝ f z) (he : profile r n =ᶠ[𝓝 z] f) :
    fderiv ℝ f z z = exponent r * profile r n z := by
  have hcurve : HasDerivAt (fun t : ℝ => (Real.exp t : ℂ) * z) z 0 := by
    simpa only [Real.exp_zero, Complex.ofReal_one, one_mul] using
      ((Real.hasDerivAt_exp 0).ofReal_comp.mul_const z)
  have ht : Tendsto (fun t : ℝ => (Real.exp t : ℂ) * z) (𝓝 0) (𝓝 z) := by
    simpa only [ContinuousAt, Real.exp_zero, Complex.ofReal_one, one_mul] using hcurve.continuousAt
  have hc := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve (by simp)
  rw [← hc.deriv]
  change deriv (fun t : ℝ => f ((Real.exp t : ℂ) * z)) 0 = _
  have hstep :
      (fun t : ℝ => profile r n ((Real.exp t : ℂ) * z)) =ᶠ[𝓝 0]
        fun t => f ((Real.exp t : ℂ) * z) := he.comp_tendsto ht
  rw [← hstep.deriv_eq]
  simp_rw [radialFormula r n hz]
  simpa using (radialDerivative r (profile r n z) 0).deriv

private theorem profileCasimir (r : ℝ) (n : ℕ) (g : SL2) :
    casimir (eigen r n) g = (exponent r * exponent r + 2 * exponent r) * eigen r n g := by
  let z := col g.val 0
  let w := col g.val 1
  have hz : z ≠ 0 := col_ne_zero g 0
  obtain ⟨f, hf, he⟩ := profile_local r n hz
  have hB : Tendsto (fun t : ℝ => (Real.cosh t : ℂ) * z + (Real.sinh t : ℂ) * w) (𝓝 0) (𝓝 z) := by
    have hc : Continuous (fun t : ℝ => (Real.cosh t : ℂ) * z + (Real.sinh t : ℂ) * w) := by fun_prop
    simpa [ContinuousAt] using hc.continuousAt (x := (0 : ℝ))
  have hK : Tendsto (fun t : ℝ => (Real.cos t : ℂ) * z - (Real.sin t : ℂ) * w) (𝓝 0) (𝓝 z) := by
    have hc : Continuous (fun t : ℝ => (Real.cos t : ℂ) * z - (Real.sin t : ℂ) * w) := by fun_prop
    simpa [ContinuousAt] using hc.continuousAt (x := (0 : ℝ))
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by
    change (↑(2 : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞)
    exact WithTop.coe_le_coe.2 le_top)
  have hD := radialFrechet r n hz (hf.differentiable (by norm_num) z) he
  rw [casimir, alongAlong aCurve_add, alongAlong bCurve_add, alongAlong kCurve_add]
  simp only [eigen, alongColA, alongColB, alongColK]
  change deriv (deriv (fun t : ℝ => profile r n ((Real.exp t : ℂ) * z))) 0 +
      deriv (deriv (fun t : ℝ => profile r n ((Real.cosh t : ℂ) * z + (Real.sinh t : ℂ) * w))) 0 -
      deriv (deriv (fun t : ℝ => profile r n ((Real.cos t : ℂ) * z - (Real.sin t : ℂ) * w))) 0 = _
  have hb' : deriv (deriv (fun t : ℝ => profile r n ((Real.cosh t : ℂ) * z + (Real.sinh t : ℂ) * w))) 0 =
      deriv (deriv (fun t : ℝ => f ((Real.cosh t : ℂ) * z + (Real.sinh t : ℂ) * w))) 0 :=
    second_deriv_congr (he.comp_tendsto hB)
  have hk' : deriv (deriv (fun t : ℝ => profile r n ((Real.cos t : ℂ) * z - (Real.sin t : ℂ) * w))) 0 =
      deriv (deriv (fun t : ℝ => f ((Real.cos t : ℂ) * z - (Real.sin t : ℂ) * w))) 0 :=
    second_deriv_congr (he.comp_tendsto hK)
  rw [radialSecond r n hz, hb', hk', secondHyperbolic hf₂, secondCircular hf₂, hD]
  change exponent r * (exponent r * profile r n z) + _ - _ =
    (exponent r * exponent r + 2 * exponent r) * profile r n z
  ring

theorem isEigen (y : ℝ) (hy : 1 ≤ y) (n : ℕ) :
    Eigenfunction y (eigen (Real.sqrt (y - 1)) n) := by
  let r := Real.sqrt (y - 1)
  have hr : (r : ℂ) ^ 2 = (y : ℂ) - 1 := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hy)
  have hexp : exponent r * exponent r + 2 * exponent r = -(y : ℂ) := by
    unfold exponent
    linear_combination -hr + (r : ℂ)^2 * Complex.I_sq
  exact ⟨eigen_smooth r n, fun g => (profileCasimir r n g).trans (by rw [hexp])⟩

theorem weak_false (μ : Measure SL2) [μ.IsHaarMeasure] : ¬ Weak μ := by
  rintro ⟨V, y, β, hV, hy, hβ, C⟩
  let r := Real.sqrt (y - 1)
  have he (n : ℕ) : OMA.S_mo_475486.convolve μ V (eigen r n) 1 = β := by
    rw [C (eigen r n) (isEigen y hy n) 1, eigen_at_one, mul_one]
  have h := convolution_tendsto_zero μ hV r
  simp only [he] at h
  exact hβ (tendsto_nhds_unique tendsto_const_nhds h)

theorem casimir_refutation : ¬ (∀ (μ : Measure SL2), μ.IsHaarMeasure → Weak μ ∧ Strong μ) := by
  intro h
  let : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  let : LocallyCompactSpace SL2 := Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
  exact weak_false (Measure.haar : Measure SL2) (h _ inferInstance).1

end CasimirMeanValue

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_475486.main) :=
  CasimirMeanValue.casimir_refutation
