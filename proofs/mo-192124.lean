import OMAStatements.S_mo_192124
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
The trapezoid error is the integral of the second derivative against a
bounded quadratic kernel. A second difference relates the symmetric
series to the trapezoid series. For Hasse's series, the binomial sum is
a Mellin transform. Bounding the sum of the positive integral kernels
gives locally uniform convergence, and the identity theorem extends the
Dirichlet-series calculation.
-/

namespace OMA.S_mo_192124

open Complex MeasureTheory Filter Set

noncomputable def sample (s : ℂ) (n : ℕ) : ℂ := invPower s ((n : ℝ) + 1)

noncomputable def forwardDiff (s : ℂ) (n : ℕ) : ℂ :=
  sample s (n+1) - sample s n

noncomputable def secondDiff (s : ℂ) (n : ℕ) : ℂ :=
  forwardDiff s (n+1) - forwardDiff s n

theorem interval_power_value {s : ℂ} (hs : s ≠ 1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in a..b, invPower s x) =
      ((b : ℂ) * invPower s b - (a : ℂ) * invPower s a) / (1-s) := by
  have hab : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [uIcc,mem_Icc]
    exact fun h => (lt_min ha hb).not_ge h.1
  have hneg : -s ≠ -1 := fun h => hs (neg_injective h)
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  unfold invPower
  rw [integral_cpow (r := -s) (Or.inr ⟨hneg,hab⟩), cpow_add _ _ ha', cpow_add _ _ hb']
  simp only [cpow_one]
  rw [show -s + 1 = 1-s by ring]
  ring

theorem scaled_trapezoid {s : ℂ} (hs : s ≠ 1) (n : ℕ) :
    2 * (s-1) * trapezoidTerm s n =
      (2 * (n : ℂ) + s + 3) * sample s (n+1) +
      (s - 2 * (n : ℂ) - 3) * sample s n := by
  have h₁ : 0 < (n : ℝ) + 1 := by positivity
  have h₂ : 0 < (n : ℝ) + 1 + 1 := by positivity
  have hs₁ : 1 - s ≠ 0 := sub_ne_zero.mpr hs.symm
  unfold trapezoidTerm
  dsimp only
  rw [interval_power_value hs h₁ h₂]
  unfold sample
  push_cast
  field_simp [hs₁]
  ring

theorem symmetric_samples (s : ℂ) (n : ℕ) :
    symmetricTerm s n =
      ((n : ℂ) + 2 + s) * sample s (n+2) -
      ((n : ℂ) + 2 - s) * sample s n := by
  unfold symmetricTerm sample invPower
  dsimp only
  push_cast
  have h₁ : ((n : ℂ) + 2 - 1) = (n : ℂ) + 1 := by ring
  have h₂ : ((n : ℂ) + 2 + 1) = (n : ℂ) + 2 + 1 := rfl
  rw [h₁,cpow_neg,cpow_neg,div_eq_mul_inv,div_eq_mul_inv]

theorem symmetric_from_trapezoids {s : ℂ} (hs : s ≠ 1) (n : ℕ) :
    symmetricTerm s n =
      (s-1) * (trapezoidTerm s n + trapezoidTerm s (n+1)) +
      ((s-1)/2) * secondDiff s n := by
  have h₀ := scaled_trapezoid hs n
  have h₁ := scaled_trapezoid hs (n+1)
  push_cast at h₁
  rw [symmetric_samples]
  unfold secondDiff forwardDiff
  linear_combination -(1/2 : ℂ) * h₀ - (1/2 : ℂ) * h₁

theorem sum_secondDiff_range (s : ℂ) (n : ℕ) :
    ∑ i ∈ Finset.range n, secondDiff s i = forwardDiff s n - forwardDiff s 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih,secondDiff]; ring

theorem sample_zero (s : ℂ) : sample s 0 = 1 := by simp [sample,invPower]

theorem sample_one (s : ℂ) : sample s 1 = ((2 : ℂ)^s)⁻¹ := by
  norm_num [sample,invPower,cpow_neg]


end OMA.S_mo_192124

namespace OMA.S_mo_192124

open Complex Filter Set MeasureTheory intervalIntegral

noncomputable def firstDeriv (s : ℂ) (x : ℝ) : ℂ :=
  (-s) * (x : ℂ) ^ (-s-1)

noncomputable def secondDeriv (s : ℂ) (x : ℝ) : ℂ :=
  ((-s) * (-s-1)) * (x : ℂ) ^ (-s-2)

theorem deriv_invPower (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (invPower s) (firstDeriv s x) x := by
  by_cases hs : s = 0
  · subst s
    have hF : invPower 0 = fun _ : ℝ => (1 : ℂ) := by
      funext y
      simp [invPower]
    simpa only [hF,firstDeriv,neg_zero,zero_mul] using (hasDerivAt_const x (1 : ℂ))
  · exact hasDerivAt_ofReal_cpow_const hx.ne' (neg_ne_zero.mpr hs)

theorem deriv_firstDeriv (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (firstDeriv s) (secondDeriv s x) x := by
  by_cases hs : -s-1 = 0
  · have hfunc : firstDeriv s = fun _ : ℝ => -s := by
      funext y
      simp [firstDeriv,hs]
    simpa [hfunc,secondDeriv,hs] using (hasDerivAt_const x (-s))
  · have h := (hasDerivAt_ofReal_cpow_const hx.ne' hs).const_mul (-s)
    have he : secondDeriv s x = (-s)*((-s-1)*(x:ℂ)^(-s-1-1)) := by
      unfold secondDeriv
      rw [mul_assoc, show -s - 2 = -s - 1 - 1 by ring]
    rw [he]
    exact h

theorem norm_firstDeriv (s : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖firstDeriv s x‖ = ‖s‖ * x ^ (-s.re-1) := by
  rw [firstDeriv,norm_mul,norm_neg,norm_cpow_eq_rpow_re_of_pos hx]
  simp

theorem norm_secondDeriv (s : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖secondDeriv s x‖ = ‖s*(s+1)‖ * x ^ (-s.re-2) := by
  rw [secondDeriv,show -s * (-s-1) = s*(s+1) by ring,norm_mul,
    norm_cpow_eq_rpow_re_of_pos hx]
  simp

noncomputable def trapKernel (a x : ℝ) : ℂ := (((x-a)*(a+1-x)/2 : ℝ) : ℂ)

noncomputable def trapKernelDeriv (a x : ℝ) : ℂ := ((a+1/2-x : ℝ) : ℂ)

theorem trapKernel_hasDeriv (a x : ℝ) :
    HasDerivAt (trapKernel a) (trapKernelDeriv a x) x := by
  have h₁ : HasDerivAt (fun y : ℝ => y-a) 1 x := by
    change HasDerivAt ((id : ℝ → ℝ) - (fun _ => a)) 1 x
    simpa only [sub_zero] using! (hasDerivAt_id x).sub (hasDerivAt_const x a)
  have h₂ : HasDerivAt (fun y : ℝ => a+1-y) (-1) x := by
    change HasDerivAt ((fun _ => a+1) - (id : ℝ → ℝ)) (-1) x
    simpa only [zero_sub] using! (hasDerivAt_const x (a+1)).sub (hasDerivAt_id x)
  have h := ((h₁.mul h₂).div_const 2).ofReal_comp
  have he : trapKernelDeriv a x =
      ((((1 : ℝ) * (a+1-x) + (x-a) * (-1)) / 2 : ℝ) : ℂ) := by
    unfold trapKernelDeriv
    congr 1
    ring
  rw [he]
  exact h

theorem trapKernelDeriv_hasDeriv (a x : ℝ) :
    HasDerivAt (trapKernelDeriv a) (-1 : ℂ) x := by
  have h : HasDerivAt (fun y : ℝ => a+1/2-y) (-1) x := by
    change HasDerivAt ((fun _ => a+1/2) - (id : ℝ → ℝ)) (-1) x
    simpa only [zero_sub] using! (hasDerivAt_const x (a+1/2)).sub (hasDerivAt_id x)
  change HasDerivAt (fun y : ℝ => ((a+1/2-y : ℝ) : ℂ)) (-1 : ℂ) x
  simpa only [ofReal_neg,ofReal_one] using! h.ofReal_comp

theorem trap_as_weighted_integral (s : ℂ) {a : ℝ} (ha : 0 < a) :
    (invPower s a + invPower s (a+1)) / 2 - ∫ x in a..(a+1), invPower s x =
      ∫ x in a..(a+1), trapKernel a x * secondDeriv s x := by
  have hab : a ≤ a+1 := by linarith
  have hpos : ∀ x ∈ Set.uIcc a (a+1), 0 < x := by
    rw [uIcc_of_le hab]
    exact fun _ h => ha.trans_le h.1
  have hpow : ContinuousOn (invPower s) (Set.uIcc a (a+1)) :=
    fun x hx => (deriv_invPower s (hpos x hx)).continuousAt.continuousWithinAt
  have hf₁ : ContinuousOn (firstDeriv s) (Set.uIcc a (a+1)) :=
    fun x hx => (deriv_firstDeriv s (hpos x hx)).continuousAt.continuousWithinAt
  have hf₂ : ContinuousOn (secondDeriv s) (Set.uIcc a (a+1)) := by
    intro x hx
    exact ((continuousAt_ofReal_cpow_const x _ (Or.inr (hpos x hx).ne')).const_mul _).continuousWithinAt
  have hw : Continuous (trapKernel a) := continuous_iff_continuousAt.mpr
    (fun x => (trapKernel_hasDeriv a x).continuousAt)
  have hw' : Continuous (trapKernelDeriv a) := continuous_iff_continuousAt.mpr
    (fun x => (trapKernelDeriv_hasDeriv a x).continuousAt)
  have hmid (x : ℝ) (hx : x ∈ Set.Ioo (min a (a+1)) (max a (a+1))) : 0 < x :=
    (lt_min ha (by linarith)).trans hx.1
  have h₁ := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := a) (b := a+1) hw.continuousOn hf₁
    (fun x _ => trapKernel_hasDeriv a x)
    (fun x hx => deriv_firstDeriv s (hmid x hx))
    (hw'.intervalIntegrable _ _) hf₂.intervalIntegrable
  have h₂ := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := a) (b := a+1) hw'.continuousOn hpow
    (fun x _ => trapKernelDeriv_hasDeriv a x)
    (fun x hx => deriv_invPower s (hmid x hx))
    (continuous_const.intervalIntegrable _ _) hf₁.intervalIntegrable
  rw [h₁,h₂]
  simp only [neg_one_mul,intervalIntegral.integral_neg,trapKernel,trapKernelDeriv]
  push_cast
  ring

theorem norm_trapKernel {a x : ℝ} (hx : x ∈ Set.Icc a (a+1)) : ‖trapKernel a x‖ ≤ 1 := by
  have h₁ : 0 ≤ x-a := sub_nonneg.mpr hx.1
  have h₂ : 0 ≤ a+1-x := sub_nonneg.mpr hx.2
  rw [trapKernel,norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hBound : (x-a)*(a+1-x) ≤ 1*1 :=
    mul_le_mul (by linarith) (by linarith) h₂ zero_le_one
  linarith

theorem trap_norm_bound (s : ℂ) (hs : -1 < s.re) (n : ℕ) :
    ‖trapezoidTerm s n‖ ≤ ‖s*(s+1)‖ * ((n : ℝ)+1)^(-s.re-2) := by
  let a := (n : ℝ)+1
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ a+1 := by linarith
  change ‖(invPower s a + invPower s (a+1)) / 2 - ∫ x in a..a+1, invPower s x‖ ≤ _
  rw [trap_as_weighted_integral s ha]
  have hbound := norm_integral_le_of_norm_le_const
    (a := a) (b := a+1) (C := ‖s*(s+1)‖ * a^(-s.re-2))
    (f := fun x => trapKernel a x * secondDeriv s x) ?_
  · simpa using hbound
  · intro x hx
    rw [uIoc_of_le hab] at hx
    have hx' : x ∈ Set.Icc a (a+1) := ⟨hx.1.le,hx.2⟩
    have hh : x^(-s.re-2) ≤ a^(-s.re-2) :=
      Real.rpow_le_rpow_of_nonpos ha hx'.1 (by linarith)
    rw [norm_mul,norm_secondDeriv s (ha.trans_le hx'.1)]
    calc
      ‖trapKernel a x‖ * (‖s*(s+1)‖ * x^(-s.re-2)) ≤
          1 * (‖s*(s+1)‖ * x^(-s.re-2)) :=
        mul_le_mul_of_nonneg_right (norm_trapKernel hx')
          (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (ha.trans_le hx'.1).le _))
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)


end OMA.S_mo_192124

namespace OMA.S_mo_192124

open Complex Filter Set MeasureTheory intervalIntegral Topology

theorem shifted_rpow_summable {r : ℝ} (hr : r < -1) :
    Summable (fun n : ℕ => ((n : ℝ)+1)^r) := by
  simpa only [Nat.cast_add,Nat.cast_one] using
    (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ)^r) 1).2
      (Real.summable_nat_rpow.mpr hr)

theorem bound_forwardDiff (s : ℂ) (hs : -1 < s.re) (n : ℕ) :
    ‖forwardDiff s n‖ ≤ ‖s‖ * ((n : ℝ)+1)^(-s.re-1) := by
  let a := (n : ℝ)+1
  have ha : 0 < a := by dsimp [a]; positivity
  have hpos (x : ℝ) (hx : x ∈ Set.Icc a (a+1)) := ha.trans_le hx.1
  have hder (x : ℝ) (hx : x ∈ Set.Icc a (a+1)) :
      HasDerivWithinAt (invPower s) (firstDeriv s x) (Set.Icc a (a+1)) x :=
    (deriv_invPower s (hpos x hx)).hasDerivWithinAt
  have hb (x : ℝ) (hx : x ∈ Set.Ico a (a+1)) :
      ‖firstDeriv s x‖ ≤ ‖s‖ * a^(-s.re-1) := by
    rw [norm_firstDeriv s (ha.trans_le hx.1)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha hx.1 (by linarith)) (norm_nonneg s)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hder hb (a+1)
    (right_mem_Icc.mpr (by linarith) : a+1 ∈ Set.Icc a (a+1))
  have h₁ : ((n+1 : ℕ) : ℝ)+1 = a+1 := by simp [a]
  simpa only [forwardDiff,sample,h₁,show a+1-a=1 by ring,mul_one] using h

theorem bound_firstDeriv_difference (s : ℂ) (hs : -1 < s.re) {a x : ℝ}
    (ha : 0 < a) (hax : a ≤ x) :
    ‖firstDeriv s (x+1) - firstDeriv s x‖ ≤ ‖s*(s+1)‖ * a^(-s.re-2) := by
  have hder (y : ℝ) (hy : y ∈ Set.Icc x (x+1)) :
      HasDerivWithinAt (firstDeriv s) (secondDeriv s y) (Set.Icc x (x+1)) y :=
    (deriv_firstDeriv s (ha.trans_le (hax.trans hy.1))).hasDerivWithinAt
  have hb (y : ℝ) (hy : y ∈ Set.Ico x (x+1)) :
      ‖secondDeriv s y‖ ≤ ‖s*(s+1)‖ * a^(-s.re-2) := by
    rw [norm_secondDeriv s (ha.trans_le (hax.trans hy.1))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha (hax.trans hy.1) (by linarith)) (norm_nonneg _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hder hb (x+1)
    (right_mem_Icc.mpr (by linarith) : x+1 ∈ Set.Icc x (x+1))
  simpa only [show x+1-x=1 by ring,mul_one] using h

theorem interval_firstDeriv (s : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, firstDeriv s x) = invPower s b - invPower s a := by
  have hpos (x : ℝ) (hx : x ∈ Set.uIcc a b) : 0 < x :=
    ha.trans_le ((uIcc_of_le hab ▸ hx).1)
  have hc : ContinuousOn (firstDeriv s) (Set.uIcc a b) :=
    fun x hx => (deriv_firstDeriv s (hpos x hx)).continuousAt.continuousWithinAt
  exact integral_eq_sub_of_hasDerivAt
    (fun x hx => deriv_invPower s (hpos x hx)) hc.intervalIntegrable

theorem secondDiff_integral (s : ℂ) (n : ℕ) :
    secondDiff s n =
      ∫ x in (n : ℝ)+1..(n : ℝ)+2, (firstDeriv s (x+1) - firstDeriv s x) := by
  let a := (n : ℝ)+1
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ a+1 := by linarith
  have hf : ContinuousOn (firstDeriv s) (Set.uIcc a (a+1)) := by
    rw [uIcc_of_le hab]
    exact fun x hx => (deriv_firstDeriv s (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  have hf' : ContinuousOn (fun x => firstDeriv s (x+1)) (Set.uIcc a (a+1)) := by
    rw [uIcc_of_le hab]
    intro x hx
    have htrans : ContinuousAt (fun y : ℝ => y+1) x :=
      (continuous_id.add continuous_const).continuousAt
    have hAt : ContinuousAt (firstDeriv s) ((fun y : ℝ => y+1) x) :=
      (deriv_firstDeriv s (show 0 < x+1 by have := hx.1; linarith)).continuousAt
    exact (ContinuousAt.comp' (f := fun y : ℝ => y+1) (x := x) hAt htrans).continuousWithinAt
  have h_end : (n : ℝ)+2 = a+1 := by dsimp [a]; ring
  rw [h_end,integral_sub hf'.intervalIntegrable hf.intervalIntegrable,
    integral_comp_add_right,
    interval_firstDeriv s (show 0 < a+1 by linarith) (by linarith),
    interval_firstDeriv s ha hab]
  unfold secondDiff forwardDiff sample
  push_cast
  have hsteps₁ : (n : ℝ)+1+1 = a+1 := rfl
  have hsteps₂ : (n : ℝ)+1+1+1 = a+1+1 := rfl
  rw [hsteps₁,hsteps₂]

theorem norm_secondDiff_bound (s : ℂ) (hs : -1 < s.re) (n : ℕ) :
    ‖secondDiff s n‖ ≤ ‖s*(s+1)‖ * ((n : ℝ)+1)^(-s.re-2) := by
  let a := (n : ℝ)+1
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ a+1 := by linarith
  have he : (n : ℝ)+2 = a+1 := by dsimp [a]; ring
  rw [secondDiff_integral,he]
  have h := norm_integral_le_of_norm_le_const
    (a := a) (b := a+1) (C := ‖s*(s+1)‖ * a^(-s.re-2))
    (f := fun x => firstDeriv s (x+1) - firstDeriv s x)
    (fun x hx => bound_firstDeriv_difference s hs ha (by rw [uIoc_of_le hab] at hx; exact hx.1.le))
  simpa using h

theorem summable_trapezoid_norm (s : ℂ) (hs : -1 < s.re) :
    Summable (fun n => ‖trapezoidTerm s n‖) :=
  ((shifted_rpow_summable (r := -s.re-2) (by linarith)).mul_left ‖s*(s+1)‖).of_nonneg_of_le
    (fun _ => norm_nonneg _) (trap_norm_bound s hs)

theorem summable_secondDiff_norm (s : ℂ) (hs : -1 < s.re) :
    Summable (fun n => ‖secondDiff s n‖) :=
  ((shifted_rpow_summable (r := -s.re-2) (by linarith)).mul_left ‖s*(s+1)‖).of_nonneg_of_le
    (fun _ => norm_nonneg _) (norm_secondDiff_bound s hs)

theorem summable_symmetric_norm (s : ℂ) (hs : -1 < s.re) (hne : s ≠ 1) :
    Summable (fun n => ‖symmetricTerm s n‖) := by
  have ht := (summable_trapezoid_norm s hs).of_norm
  have ht' := (summable_nat_add_iff (f := trapezoidTerm s) 1).2 ht
  have hd := (summable_secondDiff_norm s hs).of_norm
  exact ((ht.add ht').mul_left (s-1) |>.add (hd.mul_left ((s-1)/2))).norm.congr
    (fun n => congrArg norm (symmetric_from_trapezoids hne n).symm)

theorem shifted_nat_tendsto : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop := by
  exact tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop

theorem forwardDiff_tendsto_zero (s : ℂ) (hs : -1 < s.re) :
    Tendsto (forwardDiff s) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (tendsto_rpow_neg_atTop (show 0 < s.re+1 by linarith)).comp shifted_nat_tendsto
  have hmul := h.const_mul ‖s‖
  simp only [mul_zero,Function.comp_apply] at hmul
  rw [show -(s.re+1) = -s.re-1 by ring] at hmul
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
    (fun _ => norm_nonneg _) (bound_forwardDiff s hs)

theorem tsum_secondDiff (s : ℂ) (hs : -1 < s.re) :
    ∑' n, secondDiff s n = sample s 0 - sample s 1 := by
  apply HasSum.tsum_eq
  apply (hasSum_iff_tendsto_nat_of_summable_norm (summable_secondDiff_norm s hs)).2
  have h := (forwardDiff_tendsto_zero s hs).sub_const (forwardDiff s 0)
  refine (show Tendsto (fun n => forwardDiff s n - forwardDiff s 0) atTop
      (𝓝 (sample s 0 - sample s 1)) from ?_).congr' ?_
  · simpa [forwardDiff] using h
  · exact Eventually.of_forall (fun n => (sum_secondDiff_range s n).symm)


end OMA.S_mo_192124

namespace OMA.S_mo_192124

open Complex Filter Set Topology Finset

noncomputable def primitiveNumerator (s : ℂ) (n : ℕ) : ℂ :=
  ((n : ℂ)+1) * sample s n

theorem trap_samples {s : ℂ} (hs : s ≠ 1) (n : ℕ) :
    trapezoidTerm s n = (sample s n + sample s (n+1))/2 -
      (primitiveNumerator s (n+1) - primitiveNumerator s n)/(1-s) := by
  unfold trapezoidTerm primitiveNumerator sample
  dsimp only
  rw [interval_power_value hs (by positivity) (by positivity)]
  push_cast
  rfl

theorem trapezoid_partial_sum {s : ℂ} (hs : s ≠ 1) (n : ℕ) :
    ∑ j ∈ range n, trapezoidTerm s j =
      (∑ j ∈ range n, sample s j) + (sample s n - sample s 0)/2 -
        (primitiveNumerator s n - primitiveNumerator s 0)/(1-s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ,trap_samples hs]
    ring

theorem sample_gt_one_summable {s : ℂ} (hs : 1 < s.re) :
    Summable (sample s) := by
  have h := (Complex.summable_one_div_nat_cpow (p := s)).2 hs
  change Summable (fun n : ℕ => invPower s ((n : ℝ)+1))
  simpa only [invPower,cpow_neg,one_div,Nat.cast_add,Nat.cast_one,ofReal_add,
    ofReal_one,ofReal_natCast] using (summable_nat_add_iff 1).2 h

theorem sample_gt_one_tsum {s : ℂ} (hs : 1 < s.re) :
    ∑' n, sample s n = riemannZeta s := by
  simpa only [sample,invPower,cpow_neg,one_div,ofReal_add,ofReal_one,ofReal_natCast]
    using (zeta_eq_tsum_one_div_nat_add_one_cpow hs).symm

theorem sample_tendsto_zero {s : ℂ} (hs : 0 < s.re) :
    Tendsto (sample s) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine ((tendsto_rpow_neg_atTop hs).comp shifted_nat_tendsto).congr' ?_
  exact Eventually.of_forall fun n => by
    change ((n:ℝ)+1)^(-s.re) = ‖(((n:ℝ)+1 : ℝ) : ℂ)^(-s)‖
    rw [norm_cpow_eq_rpow_re_of_pos (by positivity),neg_re]

theorem primitiveNumerator_tendsto_zero {s : ℂ} (hs : 1 < s.re) :
    Tendsto (primitiveNumerator s) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine ((tendsto_rpow_neg_atTop (y := s.re-1) (by linarith)).comp shifted_nat_tendsto).congr' ?_
  exact Eventually.of_forall fun n => by
    let a : ℝ := (n : ℝ)+1
    have ha : 0 < a := by dsimp [a]; positivity
    change a ^ (-(s.re-1)) = ‖primitiveNumerator s n‖
    have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
    have he : primitiveNumerator s n = (a : ℂ) ^ (1-s) := by
      rw [primitiveNumerator,sample,invPower,sub_eq_add_neg,cpow_add _ _ ha',cpow_one]
      simp [a]
    rw [he,norm_cpow_eq_rpow_re_of_pos ha,sub_re,one_re]
    congr 1
    ring

theorem trapezoid_tsum_right {s : ℂ} (hs : 1 < s.re) :
    ∑' n, trapezoidTerm s n = riemannZeta s - 1 / (s-1) - 1 / 2 := by
  have hne : s ≠ 1 := by intro he; simp [he] at hs
  have ht := ((summable_trapezoid_norm s (by linarith)).of_norm).hasSum.tendsto_sum_nat
  have hsample := (sample_gt_one_summable hs).hasSum.tendsto_sum_nat
  rw [sample_gt_one_tsum hs] at hsample
  have h₁ := (sample_tendsto_zero (by linarith : 0<s.re)).sub_const (sample s 0)
  have h₂ := (primitiveNumerator_tendsto_zero hs).sub_const (primitiveNumerator s 0)
  have he : primitiveNumerator s 0 = 1 := by simp [primitiveNumerator,sample_zero]
  have hFinal := (hsample.add (h₁.div_const 2)).sub (h₂.div_const (1-s))
  have hh := tendsto_nhds_unique ht
    (hFinal.congr' (Eventually.of_forall fun n => (trapezoid_partial_sum hne n).symm))
  rw [hh,sample_zero,he]
  have hn₁ : s - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hn₂ : 1 - s ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp [hn₁,hn₂]
  <;> ring

noncomputable def scaledTrap (s : ℂ) (n : ℕ) : ℂ :=
  (s-1) * trapezoidTerm s n

theorem scaledTrap_as_cpow (s : ℂ) (n : ℕ) :
    scaledTrap s n =
      ((2*(n:ℂ)+s+3) * sample s (n+1) + (s-2*(n:ℂ)-3) * sample s n)/2 := by
  by_cases hs : s = 1
  · subst s
    unfold scaledTrap sample invPower
    simp only [sub_self,zero_mul,cpow_neg,cpow_one]
    push_cast
    have hn : (n : ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    have hn₂ : (n : ℂ)+1+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n+1))
    field_simp [hn,hn₂]
    <;> ring
  · have h := scaled_trapezoid hs n
    unfold scaledTrap
    linear_combination (1/2 : ℂ) * h

theorem differentiable_sample (n : ℕ) : Differentiable ℂ (fun s => sample s n) := by
  have h : ((n : ℂ)+1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  letI : NeZero ((n : ℂ)+1) := ⟨h⟩
  have hd := (differentiable_const_cpow_of_neZero ((n : ℂ)+1)).comp
    (differentiable_id.neg : Differentiable ℂ (fun z : ℂ => -z))
  simpa only [sample,invPower,ofReal_add,ofReal_one,ofReal_natCast,Function.comp_apply]
    using! hd

theorem differentiable_scaledTrap (n : ℕ) : Differentiable ℂ (fun s => scaledTrap s n) := by
  have he (s : ℂ) := scaledTrap_as_cpow s n
  simp_rw [he]
  have h₁ := differentiable_sample (n+1)
  have h₂ := differentiable_sample n
  fun_prop

theorem norm_near_center {s z : ℂ} (hz : z ∈ Metric.ball s 1) : ‖z‖ ≤ ‖s‖+1 := by
  have hz' : ‖z-s‖ < 1 := by simpa [Metric.mem_ball,dist_eq_norm] using hz
  calc
    ‖z‖ = ‖(z-s)+s‖ := by rw [sub_add_cancel]
    _ ≤ ‖z-s‖+‖s‖ := norm_add_le _ _
    _ ≤ ‖s‖+1 := by linarith

theorem scaledTrap_tsum_diffOn :
    DifferentiableOn ℂ (fun s => ∑' n, scaledTrap s n) {s : ℂ | -1 < s.re} := by
  intro s hs
  change -1 < s.re at hs
  let r := (-1+s.re)/2
  have hr : -1 < r := by dsimp [r]; linarith
  let U := {z : ℂ | r < z.re} ∩ Metric.ball s 1
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_re).inter Metric.isOpen_ball
  have hsU : s ∈ U := ⟨by change r < s.re; dsimp [r]; linarith,Metric.mem_ball_self zero_lt_one⟩
  let C := ‖s‖+2
  have hsC : 0 ≤ C := by dsimp [C]; positivity
  have hMaj := (shifted_rpow_summable (r := -r-2) (by linarith)).mul_left (C*C*C)
  have hD := differentiableOn_tsum_of_summable_norm (F := fun n z => scaledTrap z n)
    hMaj (fun n => (differentiable_scaledTrap n).differentiableOn) hU
    (fun n z hz => by
      have hzNorm := norm_near_center (s := s) hz.2
      have hzRe : r < z.re := hz.1
      have hz₁ : ‖z-1‖ ≤ C := by
        have hh := norm_sub_le z (1 : ℂ)
        dsimp [C]
        simp at hh
        linarith
      have hz₂ : ‖z*(z+1)‖ ≤ C*C := by
        rw [norm_mul]
        apply mul_le_mul ?_ ?_ (norm_nonneg _) hsC
        · dsimp [C]; linarith
        · have hh := norm_add_le z (1 : ℂ)
          dsimp [C]
          simp at hh
          linarith
      have hb := trap_norm_bound z (hr.trans hzRe) n
      have hp : ((n:ℝ)+1)^(-z.re-2) ≤ ((n:ℝ)+1)^(-r-2) :=
        Real.rpow_le_rpow_of_exponent_le (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
          (by linarith)
      have hn : 0 ≤ ((n:ℝ)+1)^(-z.re-2) := by positivity
      unfold scaledTrap
      rw [norm_mul]
      calc
        _ ≤ C * (‖z*(z+1)‖ * ((n:ℝ)+1)^(-z.re-2)) :=
          mul_le_mul hz₁ hb (norm_nonneg _) hsC
        _ ≤ C * ((C*C) * ((n:ℝ)+1)^(-r-2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hz₂ hp hn (mul_nonneg hsC hsC)) hsC
        _ = _ := by ring)
  exact ((hD s hsU).differentiableAt (hU.mem_nhds hsU)).differentiableWithinAt

noncomputable def trapezoidContinuation (s : ℂ) : ℂ :=
  1 + (s-1)/2 + ∑' n, scaledTrap s n

theorem trapezoidContinuation_eq {s : ℂ} (hs : -1 < s.re) :
    trapezoidContinuation s = riemannZeta₁ s := by
  let U : Set ℂ := {s | -1 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hD : DifferentiableOn ℂ trapezoidContinuation U := by
    unfold trapezoidContinuation
    have hl : Differentiable ℂ (fun z : ℂ => 1 + (z-1)/2) := by fun_prop
    exact hl.differentiableOn.add scaledTrap_tsum_diffOn
  have hA := hD.analyticOnNhd hU
  have hB := differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hU
  have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  have heq : trapezoidContinuation =ᶠ[𝓝 (2 : ℂ)] riemannZeta₁ := by
    filter_upwards [hV] with z hz
    have hz' : 1 < z.re := hz
    have hn : z ≠ 1 := by intro he; simp [he] at hz'
    have hzeta := riemannZeta_eq_inv_sub_mul hn
    have hmul : (z-1) * riemannZeta z = riemannZeta₁ z := by
      rw [hzeta,← mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr hn),one_mul]
    unfold trapezoidContinuation scaledTrap
    rw [tsum_mul_left,trapezoid_tsum_right hz',←hmul]
    field_simp [sub_ne_zero.mpr hn]
    <;> ring
  exact hA.eqOn_of_preconnected_of_eventuallyEq hB (convex_halfSpace_re_gt _).isPreconnected
    (show (2 : ℂ) ∈ U by norm_num [U]) heq hs

theorem zeta_trapezoid {s : ℂ} (hs : -1 < s.re) (hne : s ≠ 1) :
    riemannZeta s = 1/(s-1) + 1/2 + ∑' n, trapezoidTerm s n := by
  have h := trapezoidContinuation_eq hs
  unfold trapezoidContinuation scaledTrap at h
  rw [tsum_mul_left] at h
  rw [riemannZeta_eq_inv_sub_mul hne,← h]
  field_simp [sub_ne_zero.mpr hne]
  <;> ring

theorem zeta_symmetric {s : ℂ} (hs : -1 < s.re) (hne : s ≠ 1) :
    riemannZeta s =
      (s + (s+1)/(2 : ℂ)^s + ∑' n, symmetricTerm s n) / (2*(s-1)) := by
  have ht := (summable_trapezoid_norm s hs).of_norm
  have ht' := (summable_nat_add_iff (f := trapezoidTerm s) 1).2 ht
  have hd := (summable_secondDiff_norm s hs).of_norm
  have hShift : (∑' n, trapezoidTerm s (n+1)) =
      (∑' n, trapezoidTerm s n) - trapezoidTerm s 0 := by
    rw [ht.tsum_eq_zero_add]
    abel
  have hSym : (∑' n, symmetricTerm s n) =
      (s-1) * ((∑' n, trapezoidTerm s n) + ∑' n, trapezoidTerm s (n+1)) +
        ((s-1)/2) * ∑' n, secondDiff s n := by
    simp_rw [symmetric_from_trapezoids hne]
    rw [((ht.add ht').mul_left _).tsum_add (hd.mul_left _),tsum_mul_left,tsum_mul_left,
      ht.tsum_add ht']
  have h₀ := scaled_trapezoid hne 0
  simp only [Nat.cast_zero,mul_zero,zero_add,sub_zero,Nat.zero_add] at h₀
  rw [hSym,hShift,tsum_secondDiff s hs,zeta_trapezoid hs hne]
  simp only [sample_zero,sample_one] at h₀ ⊢
  have h₁ : (s-1) * trapezoidTerm s 0 =
      ((s+3)*((2 : ℂ)^s)⁻¹+(s-3))/2 := by
    linear_combination (1/2 : ℂ)*h₀
  have hSplit (X T : ℂ) : (s-1)*(X+(X-T)) = (s-1)*(2*X) - (s-1)*T := by ring
  rw [hSplit,h₁]
  field_simp [sub_ne_zero.mpr hne,natCast_add_one_cpow_ne_zero 1 s]
  <;> ring


end OMA.S_mo_192124

namespace OMA.S_mo_192124

open Complex MeasureTheory Filter Set Topology Asymptotics Finset

noncomputable def expDecay (t : ℝ) : ℝ := Real.exp (-t)

noncomputable def expGap (t : ℝ) : ℝ := 1 - expDecay t

noncomputable def kernel (n : ℕ) (t : ℝ) : ℂ := ↑(expDecay t * expGap t ^ n)

theorem expDecay_pos (t : ℝ) : 0 < expDecay t := Real.exp_pos _

theorem expDecay_lt_one {t : ℝ} (ht : 0 < t) : expDecay t < 1 :=
  (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))

theorem expGap_pos {t : ℝ} (ht : 0 < t) : 0 < expGap t :=
  sub_pos.mpr (expDecay_lt_one ht)

theorem expGap_lt_one (t : ℝ) : expGap t < 1 := by
  unfold expGap
  linarith [expDecay_pos t]

theorem expGap_le_self (t : ℝ) : expGap t ≤ t := by
  unfold expGap expDecay
  linarith [Real.add_one_le_exp (-t)]

theorem norm_kernel {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ‖kernel n t‖ = expDecay t * expGap t ^ n := by
  rw [kernel,norm_real,Real.norm_eq_abs]
  exact abs_of_nonneg (mul_nonneg (expDecay_pos t).le (pow_nonneg (expGap_pos ht).le n))

theorem kernel_continuous (n : ℕ) : Continuous (kernel n) := by
  change Continuous (fun t : ℝ => ((Real.exp (-t) * (1-Real.exp (-t))^n : ℝ) : ℂ))
  fun_prop

theorem kernel_exp_decay (n : ℕ) :
    kernel n =O[atTop] (fun t : ℝ => Real.exp (-1 * t)) := by
  apply IsBigO.of_bound'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [norm_kernel ht,neg_one_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hq : expGap t ^ n ≤ (1 : ℝ) := pow_le_one₀ (expGap_pos ht).le (expGap_lt_one t).le
  exact mul_le_of_le_one_right (expDecay_pos t).le hq

theorem kernel_vanishes (n : ℕ) :
    kernel n =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-(n : ℝ)))) := by
  apply IsBigO.of_bound'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [norm_kernel ht',neg_neg,Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (pow_nonneg (expGap_pos ht').le n) (expDecay_lt_one ht').le).trans
    (pow_le_pow_left₀ (expGap_pos ht').le (expGap_le_self t) n)

theorem kernel_mellin_convergent {n : ℕ} {s : ℂ} (hs : 1-(n : ℝ) < s.re) :
    MellinConvergent (kernel n) (s-1) :=
  mellinConvergent_of_isBigO_rpow_exp one_pos
    ((kernel_continuous n).locallyIntegrable.locallyIntegrableOn (Ioi 0))
    (kernel_exp_decay n) (kernel_vanishes n) (by simp; linarith)

theorem kernel_mellin_diffAt {n : ℕ} {s : ℂ} (hs : 1-(n : ℝ) < s.re) :
    DifferentiableAt ℂ (fun z => mellin (kernel n) (z-1)) s := by
  have h := mellin_differentiableAt_of_isBigO_rpow_exp
    (s := s-1) one_pos ((kernel_continuous n).locallyIntegrable.locallyIntegrableOn (Ioi 0))
    (kernel_exp_decay n) (kernel_vanishes n) (by simp; linarith)
  have ht : DifferentiableAt ℂ (fun z : ℂ => z-1) s :=
    differentiableAt_id.sub_const (1 : ℂ)
  change DifferentiableAt ℂ (mellin (kernel n) ∘ (fun z : ℂ => z-1)) s
  exact h.comp s ht

theorem kernel_expansion (n : ℕ) (t : ℝ) :
    kernel n t =
      ∑ j ∈ range (n+1),
        ((-1 : ℂ)^j * (n.choose j : ℂ)) * Complex.exp (-(((j : ℂ)+1)*(t : ℂ))) := by
  unfold kernel expGap expDecay
  push_cast
  rw [sub_eq_add_neg,add_comm (1 : ℂ),add_pow,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [one_pow,mul_one]
  rw [neg_pow,← exp_nat_mul]
  have h : -(((j : ℂ)+1)*(t : ℂ)) = - (t : ℂ) + (j : ℂ) * -(t : ℂ) := by ring
  rw [h,exp_add]
  ring

theorem scaled_exp_integrable {s : ℂ} (hs : 1 < s.re) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => (t : ℂ)^(s-1-1) * Complex.exp (-(r*t))) (Set.Ioi 0) := by
  let F (t : ℝ) : ℂ := ↑(Real.exp (-(r*t)))
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hTop : F =O[atTop] (fun t : ℝ => Real.exp (-r*t)) := by
    apply IsBigO.of_bound'
    exact Eventually.of_forall fun t => by
      rw [show F t = (Real.exp (-(r*t)) : ℂ) by rfl,norm_real,
        Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      simpa only [neg_mul] using (le_rfl : Real.exp (-(r*t)) ≤ _)
  have hBot : F =O[𝓝[>] 0] (fun t : ℝ => t^(-(0 : ℝ))) := by
    apply IsBigO.of_bound'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [neg_zero,Real.rpow_zero,norm_one]
    have hl : -(r*t) ≤ 0 := neg_nonpos.mpr (mul_nonneg hr.le ht'.le)
    rw [show F t = (Real.exp (-(r*t)) : ℂ) by rfl,norm_real,
      Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr hl
  have h := mellinConvergent_of_isBigO_rpow_exp (s := s-1) hr
    (hc.locallyIntegrable.locallyIntegrableOn (Ioi 0)) hTop hBot (by simp; linarith)
  simpa [MellinConvergent,F,smul_eq_mul] using h

theorem hasse_mellin_right {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    mellin (kernel n) (s-1) = (n+1 : ℂ) * hasseTerm s n * Gamma (s-1) := by
  have hSum : ∀ j : ℕ, IntegrableOn
      (fun t : ℝ => (-1 : ℂ)^j * (n.choose j : ℂ) *
        ((t : ℂ)^(s-1-1) * Complex.exp (-(((j : ℂ)+1)*(t : ℂ))))) (Set.Ioi 0) :=
    fun j => by
      simpa only [IntegrableOn,ofReal_add,ofReal_natCast,ofReal_one] using!
        ((scaled_exp_integrable hs (show 0 < (j : ℝ)+1 by positivity)).const_mul
          ((-1 : ℂ)^j * (n.choose j : ℂ)))
  unfold mellin
  simp_rw [kernel_expansion,smul_eq_mul,mul_sum]
  have hrhs (t : ℝ) : (∑ j ∈ range (n+1),
      (t : ℂ)^(s-1-1) * (((-1 : ℂ)^j * (n.choose j : ℂ)) *
        Complex.exp (-(((j : ℂ)+1)*(t : ℂ))))) =
      ∑ j ∈ range (n+1), (-1 : ℂ)^j * (n.choose j : ℂ) *
        ((t : ℂ)^(s-1-1) * Complex.exp (-(((j : ℂ)+1)*(t : ℂ)))) := by
    refine sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hrhs]
  rw [integral_finsetSum _ (fun j _ => hSum j)]
  unfold hasseTerm
  have hn : (n+1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  rw [mul_div_cancel₀ _ hn,Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have hΓ := integral_cpow_mul_exp_neg_mul_Ioi (a := s-1) (by simp; linarith : 0 < (s-1).re)
      (show 0 < (j:ℝ)+1 by positivity)
  rw [MeasureTheory.integral_const_mul]
  simp only [ofReal_add,ofReal_natCast,ofReal_one] at hΓ
  rw [hΓ]
  have hInv : ((j:ℂ)+1)⁻¹ ^ (s-1) = (((j:ℂ)+1) ^ (s-1))⁻¹ := by
    simpa only [ofReal_add,ofReal_natCast,ofReal_one] using
      inv_cpow_ofReal_nonneg (a := (j:ℝ)+1) (by positivity) (s-1)
  rw [one_div,hInv,← cpow_neg,neg_sub]
  ring

theorem differentiable_hasseTerm (n : ℕ) : Differentiable ℂ (fun s => hasseTerm s n) := by
  unfold hasseTerm
  apply Differentiable.div_const
  apply Differentiable.fun_sum
  intro j hj
  have h : (j+1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
  letI : NeZero (j+1 : ℂ) := ⟨h⟩
  exact ((differentiable_const_cpow_of_neZero (j+1 : ℂ)).comp
    ((differentiable_const (c := (1 : ℂ))).sub differentiable_id)).const_mul _

theorem hasse_mellin {s : ℂ} {n : ℕ} (hs : 1-(n : ℝ) < s.re) :
    hasseTerm s n = mellin (kernel n) (s-1) / (n+1 : ℂ) / Gamma (s-1) := by
  let U : Set ℂ := {z | 1-(n : ℝ) < z.re}
  let F (z : ℂ) : ℂ := mellin (kernel n) (z-1) / (n+1 : ℂ) / Gamma (z-1)
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hA : AnalyticOnNhd ℂ (fun z => hasseTerm z n) U :=
    (differentiable_hasseTerm n).differentiableOn.analyticOnNhd hU
  have hB : AnalyticOnNhd ℂ F U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hm := kernel_mellin_diffAt (n := n) hz
    have hg := differentiable_one_div_Gamma.differentiableAt (x := z-1)
    have hg' : DifferentiableAt ℂ (fun w => (Gamma (w-1))⁻¹) z := by
      have hshift : DifferentiableAt ℂ (fun w : ℂ => w-1) z :=
        differentiableAt_id.sub_const (1 : ℂ)
      simpa only [one_div] using! hg.comp z hshift
    simpa only [F,div_eq_mul_inv,Pi.mul_apply] using!
      ((hm.div_const (n+1 : ℂ)).mul hg').differentiableWithinAt
  have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  have hEq : (fun z => hasseTerm z n) =ᶠ[𝓝 (2 : ℂ)] F := by
    filter_upwards [hV] with z hz
    have hz' : 1 < z.re := hz
    have hΓ : Gamma (z-1) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hn : (n+1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    dsimp [F]
    rw [hasse_mellin_right hz' n]
    field_simp [hΓ,hn]
    <;> ring
  exact hA.eqOn_of_preconnected_of_eventuallyEq hB (convex_halfSpace_re_gt _).isPreconnected
    (show (2 : ℂ) ∈ U by
      change 1-(n : ℝ) < (2 : ℂ).re
      norm_num
      linarith [Nat.cast_nonneg (α := ℝ) n]) hEq hs


end OMA.S_mo_192124

namespace OMA.S_mo_192124

open Complex MeasureTheory Filter Set Topology Finset

noncomputable def kernelWeight (n : ℕ) (t : ℝ) : ℝ :=
  expDecay t * expGap t ^ n / ((n : ℝ)+1)

noncomputable def positivePowerKernel (r : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  t^r * kernelWeight n t

noncomputable def hasseIntegrand (s : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  (t : ℂ)^(s-1-1) * kernel n t / ((n : ℂ)+1)

theorem hasSum_kernelWeight {t : ℝ} (ht : 0 < t) :
    HasSum (fun n => kernelWeight n t) (expDecay t * t / expGap t) := by
  have hq := expGap_pos ht
  have hq' : |expGap t| < 1 := by rw [abs_of_pos hq]; exact expGap_lt_one t
  have hs := (Real.hasSum_pow_div_log_of_abs_lt_one hq').mul_left (expDecay t / expGap t)
  have hlog : Real.log (1 - expGap t) = -t := by
    rw [show 1-expGap t = expDecay t by unfold expGap; ring,expDecay,Real.log_exp]
  rw [hlog,neg_neg,div_mul_eq_mul_div] at hs
  have he : (fun n : ℕ => expDecay t / expGap t * (expGap t^(n+1) / ((n:ℝ)+1))) =
      fun n => kernelWeight n t := by
    funext n
    unfold kernelWeight
    rw [pow_succ]
    field_simp [hq.ne']
  rwa [he] at hs

theorem weightSum_le_exp_mul {t : ℝ} (ht : 0 < t) :
    expDecay t * t / expGap t ≤ (1+t) * expDecay t := by
  have hq := expGap_pos ht
  have he := expDecay_pos t
  have hExp := Real.add_one_le_exp t
  have hProd : (1+t) * expDecay t ≤ 1 := by
    calc
      (1+t) * expDecay t ≤ Real.exp t * expDecay t :=
        mul_le_mul_of_nonneg_right (by linarith) he.le
      _ = 1 := by rw [expDecay,← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hr : t ≤ (1+t) * expGap t := by
    unfold expGap
    nlinarith
  apply (div_le_iff₀ hq).2
  calc
    expDecay t * t ≤ expDecay t * ((1+t) * expGap t) := mul_le_mul_of_nonneg_left hr he.le
    _ = _ := by ring

theorem kernelWeight_nonneg {t : ℝ} (ht : 0 < t) (n : ℕ) : 0 ≤ kernelWeight n t := by
  unfold kernelWeight
  exact div_nonneg (mul_nonneg (expDecay_pos t).le (pow_nonneg (expGap_pos ht).le _)) (by positivity)

theorem shifted_weight_le {t : ℝ} (ht : 0 < t) (N n : ℕ) :
    kernelWeight (n+N) t ≤ expGap t ^ N * kernelWeight n t := by
  have hq := (expGap_pos ht).le
  have hNum : 0 ≤ expDecay t * expGap t^n * expGap t^N :=
    mul_nonneg (mul_nonneg (expDecay_pos t).le (pow_nonneg hq _)) (pow_nonneg hq _)
  unfold kernelWeight
  rw [pow_add,Nat.cast_add,← mul_assoc,← mul_div_assoc, mul_comm (expGap t ^ N)]
  exact div_le_div_of_nonneg_left hNum (by positivity)
    (by have := Nat.cast_nonneg (α := ℝ) N; linarith)

theorem power_kernel_summable_at {t : ℝ} (ht : 0 < t) (r : ℝ) (N : ℕ) :
    Summable (fun n => positivePowerKernel r (n+N) t) := by
  have hs := (hasSum_kernelWeight ht).summable.mul_left (t^r * expGap t^N)
  apply hs.of_nonneg_of_le
  · intro n
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (kernelWeight_nonneg ht _)
  · intro n
    simpa only [positivePowerKernel,mul_assoc] using
      mul_le_mul_of_nonneg_left (shifted_weight_le ht N n) (Real.rpow_nonneg ht.le r)

theorem power_kernel_tsum_bound {t : ℝ} (ht : 0 < t) (r : ℝ) (N : ℕ) :
    ∑' n, positivePowerKernel r (n+N) t ≤ (t^(r+(N : ℝ))) * ((1+t) * expDecay t) := by
  have hq := (expGap_pos ht).le
  have htPow : 0 ≤ t^r := Real.rpow_nonneg ht.le r
  have hQpow : 0 ≤ expGap t^N := pow_nonneg hq _
  have hs := (hasSum_kernelWeight ht).mul_left (t^r * expGap t^N)
  calc
    ∑' n, positivePowerKernel r (n+N) t ≤ ∑' n, (t^r * expGap t^N) * kernelWeight n t := by
      refine (power_kernel_summable_at ht r N).tsum_le_tsum ?_ hs.summable
      intro n
      simpa only [positivePowerKernel,mul_assoc] using
        mul_le_mul_of_nonneg_left (shifted_weight_le ht N n) htPow
    _ = (t^r * expGap t^N) * (expDecay t * t / expGap t) := hs.tsum_eq
    _ ≤ (t^r * expGap t^N) * ((1+t) * expDecay t) :=
      mul_le_mul_of_nonneg_left (weightSum_le_exp_mul ht) (mul_nonneg htPow hQpow)
    _ ≤ (t^r * t^N) * ((1+t) * expDecay t) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq (expGap_le_self t) N) htPow)
        (by have := expDecay_pos t; positivity)
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_add ht]

theorem positivePowerKernel_integrable {n : ℕ} {r : ℝ} (hr : -1-(n : ℝ) < r) :
    IntegrableOn (positivePowerKernel r n) (Ioi 0) := by
  have hc := kernel_mellin_convergent (n := n) (s := ((r+2 : ℝ) : ℂ)) (by simp; linarith)
  rw [MellinConvergent,mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi
    (kernel_continuous n).aestronglyMeasurable] at hc
  have hscaled := hc.div_const ((n : ℝ)+1)
  apply hscaled.congr
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
  dsimp [positivePowerKernel, kernelWeight]
  rw [norm_kernel (show 0 < t from ht)]
  rw [show r+2-1-1=r by ring]
  ring

theorem gamma_majorant_integrable {a : ℝ} (ha : -1 < a) :
    IntegrableOn (fun t : ℝ => t^a * ((1+t) * expDecay t)) (Ioi 0) := by
  have h₁ := Real.GammaIntegral_convergent (s := a+1) (by linarith)
  have h₂ := Real.GammaIntegral_convergent (s := a+2) (by linarith)
  have h := h₁.add h₂
  apply h.congr
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
  change Real.exp (-t) * t^(a+1-1) + Real.exp (-t) * t^(a+2-1) =
    t^a * ((1+t) * expDecay t)
  rw [show a+1-1 = a by ring,show a+2-1 = a+1 by ring,
    Real.rpow_add (show 0 < t from ht),Real.rpow_one,expDecay]
  ring

theorem summable_integrals_of_pointwise_sum {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, IntegrableOn (f n) (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (hNonneg : ∀ n t, 0 < t → 0 ≤ f n t)
    (hSum : ∀ t, 0 < t → Summable (fun n => f n t))
    (hBound : ∀ t, 0 < t → ∑' n, f n t ≤ g t) :
    Summable (fun n => ∫ t in Ioi 0, f n t) := by
  refine summable_of_sum_range_le (c := ∫ t in Ioi 0, g t)
    (fun n => setIntegral_nonneg measurableSet_Ioi (hNonneg n)) ?_
  intro n
  rw [← integral_finsetSum (range n) (fun i _ => hf i)]
  apply setIntegral_mono_on (integrable_finsetSum (range n) (fun i _ => hf i)) hg measurableSet_Ioi
  intro t ht
  exact ((hSum t ht).sum_le_tsum _ (fun i _ => hNonneg i t ht)).trans (hBound t ht)

theorem summable_integrals_positiveKernel {N : ℕ} {r : ℝ} (hr : -1-(N : ℝ) < r) :
    Summable (fun n => ∫ t in Ioi 0, positivePowerKernel r (n+N) t) := by
  apply summable_integrals_of_pointwise_sum
    (fun n => positivePowerKernel_integrable (n := n+N) (by push_cast; have := Nat.cast_nonneg (α := ℝ) n; linarith))
    (gamma_majorant_integrable (a := r+(N : ℝ)) (by linarith))
  · intro n t ht
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (kernelWeight_nonneg ht _)
  · exact fun t ht => power_kernel_summable_at ht r N
  · exact fun t ht => power_kernel_tsum_bound ht r N

theorem norm_hasseIntegrand {t : ℝ} (ht : 0 < t) (s : ℂ) (n : ℕ) :
    ‖hasseIntegrand s n t‖ = positivePowerKernel (s.re-2) n t := by
  have hn : 0 ≤ (n:ℝ)+1 := by positivity
  unfold hasseIntegrand positivePowerKernel kernelWeight
  rw [norm_div,norm_mul,norm_cpow_eq_rpow_re_of_pos ht,norm_kernel ht,
    ← ofReal_natCast,← ofReal_one,← ofReal_add,norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
  change t^(s.re-1-1) * (expDecay t * expGap t^n) / ((n:ℝ)+1) = _
  rw [show s.re-1-1 = s.re-2 by ring]
  exact mul_div_assoc _ _ _

theorem hasseIntegrand_integrable {s : ℂ} {n : ℕ} (hs : 1-(n : ℝ) < s.re) :
    IntegrableOn (hasseIntegrand s n) (Ioi 0) := by
  have hc := kernel_mellin_convergent hs
  have hc' : Integrable (fun t : ℝ => (t : ℂ)^(s-1-1) * kernel n t)
      (volume.restrict (Ioi 0)) := by
    simpa only [MellinConvergent,smul_eq_mul,IntegrableOn] using hc
  exact hc'.div_const (n+1 : ℂ)

theorem integral_hasseIntegrand (s : ℂ) (n : ℕ) :
    ∫ t in Ioi 0, hasseIntegrand s n t = mellin (kernel n) (s-1) / (n+1 : ℂ) := by
  unfold hasseIntegrand mellin
  simp only [smul_eq_mul,MeasureTheory.integral_div]

theorem summable_norm_hasse (s : ℂ) : Summable (fun n => ‖hasseTerm s n‖) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1-s.re)
  apply (summable_nat_add_iff N).1
  have hNorm := summable_integrals_positiveKernel (N := N) (r := s.re-2) (by linarith)
  apply (hNorm.mul_left ‖(Gamma (s-1))⁻¹‖).of_nonneg_of_le (fun _ => norm_nonneg _) 
  intro n
  have hn : 1-((n+N : ℕ):ℝ) < s.re := by push_cast; have := Nat.cast_nonneg (α := ℝ) n; linarith
  rw [hasse_mellin hn,← integral_hasseIntegrand,div_eq_mul_inv,norm_mul,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    ‖∫ t in Ioi 0, hasseIntegrand s (n+N) t‖ ≤ ∫ t in Ioi 0, ‖hasseIntegrand s (n+N) t‖ :=
      norm_integral_le_integral_norm _
    _ = _ := setIntegral_congr_fun measurableSet_Ioi (fun t ht => norm_hasseIntegrand ht _ _)


end OMA.S_mo_192124

namespace OMA.S_mo_192124

open Complex MeasureTheory Filter Set Topology

noncomputable def dirichletIntegrand (s : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  (t : ℂ)^(s-1) * Complex.exp (-(((n : ℂ)+1)*(t : ℂ)))

theorem hasSum_expDecay_shift {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => expDecay t^(n+1)) (expDecay t / expGap t) := by
  have h := (hasSum_geometric_of_lt_one (expDecay_pos t).le
    (expDecay_lt_one ht)).mul_right (expDecay t)
  simpa only [pow_succ,expGap,mul_comm,div_eq_mul_inv] using! h

theorem dirichletIntegrand_eq_pow (s : ℂ) (n : ℕ) (t : ℝ) :
    dirichletIntegrand s n t = (t : ℂ)^(s-1) * (expDecay t^(n+1) : ℝ) := by
  unfold dirichletIntegrand expDecay
  push_cast
  congr 1
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem dirichletIntegrand_integrable {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    IntegrableOn (dirichletIntegrand s n) (Ioi 0) := by
  have h := scaled_exp_integrable (s := s+1) (by simp; linarith : 1 < (s+1).re)
    (show 0 < (n:ℝ)+1 by positivity)
  change IntegrableOn (fun t : ℝ => (t : ℂ)^(s-1) * Complex.exp (-(((n:ℂ)+1)*t))) (Ioi 0)
  simpa only [add_sub_cancel_right,ofReal_add,ofReal_natCast,ofReal_one] using h

theorem norm_dirichletIntegrand {t : ℝ} (ht : 0 < t) (s : ℂ) (n : ℕ) :
    ‖dirichletIntegrand s n t‖ = t^(s.re-1) * expDecay t^(n+1) := by
  rw [dirichletIntegrand_eq_pow,norm_mul,norm_cpow_eq_rpow_re_of_pos ht,
    norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (expDecay_pos t).le _)]
  simp

theorem summable_integral_norm_dirichlet {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n => ∫ t in Ioi 0, ‖dirichletIntegrand s n t‖) := by
  apply summable_integrals_of_pointwise_sum (fun n => (dirichletIntegrand_integrable hs n).norm)
    (gamma_majorant_integrable (a := s.re-2) (by linarith))
  · exact fun n t _ => norm_nonneg _
  · intro t ht
    simp_rw [norm_dirichletIntegrand ht]
    exact (hasSum_expDecay_shift ht).summable.mul_left _
  · intro t ht
    simp_rw [norm_dirichletIntegrand ht]
    rw [((hasSum_expDecay_shift ht).mul_left (t^(s.re-1))).tsum_eq]
    have h₁ : t^(s.re-1) = t^(s.re-2)*t := by
      rw [show s.re-1 = (s.re-2)+1 by ring,Real.rpow_add ht,Real.rpow_one]
    rw [h₁]
    calc
      (t^(s.re-2)*t) * (expDecay t / expGap t) =
        t^(s.re-2) * (expDecay t * t / expGap t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (weightSum_le_exp_mul ht) (Real.rpow_nonneg ht.le _)

theorem integral_dirichletIntegrand {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    ∫ t in Ioi 0, dirichletIntegrand s n t = sample s n * Gamma s := by
  have h := integral_cpow_mul_exp_neg_mul_Ioi (a := s) (r := (n:ℝ)+1) (by linarith) (by positivity)
  simp only [ofReal_add,ofReal_natCast,ofReal_one] at h
  unfold dirichletIntegrand
  rw [h]
  have hInv : ((n:ℂ)+1)⁻¹ ^ s = (((n:ℂ)+1)^s)⁻¹ := by
    simpa only [ofReal_add,ofReal_natCast,ofReal_one] using
      inv_cpow_ofReal_nonneg (a := (n:ℝ)+1) (by positivity) s
  simp only [sample,invPower,ofReal_add,ofReal_natCast,ofReal_one,one_div,hInv,cpow_neg]

theorem integral_norm_hasse_right {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n => ∫ t in Ioi 0, ‖hasseIntegrand s n t‖) := by
  have hh := summable_integrals_positiveKernel (N := 0) (r := s.re-2) (by simp; linarith)
  simp only [add_zero] at hh
  apply hh.congr
  intro n
  exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => (norm_hasseIntegrand ht s n).symm)

theorem equal_integrand_sums {t : ℝ} (ht : 0 < t) (s : ℂ) :
    (∑' n, hasseIntegrand s n t) = ∑' n, dirichletIntegrand s n t := by
  have hH := (Complex.hasSum_ofReal.mpr (hasSum_kernelWeight ht)).mul_left ((t:ℂ)^(s-1-1))
  have hD := (Complex.hasSum_ofReal.mpr (hasSum_expDecay_shift ht)).mul_left ((t:ℂ)^(s-1))
  have hh : HasSum (fun n => hasseIntegrand s n t)
      ((t:ℂ)^(s-1-1) * (expDecay t * t / expGap t : ℝ)) := by
    have hh (n : ℕ) : hasseIntegrand s n t = (t:ℂ)^(s-1-1) * (kernelWeight n t : ℝ) := by
      unfold hasseIntegrand kernelWeight kernel
      push_cast
      rw [mul_div_assoc]
    simpa only [hh] using hH
  have hd : HasSum (fun n => dirichletIntegrand s n t)
      ((t:ℂ)^(s-1) * (expDecay t / expGap t : ℝ)) :=
    by simpa only [dirichletIntegrand_eq_pow] using hD
  rw [hh.tsum_eq,hd.tsum_eq]
  have ht₀ : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have he : (t:ℂ)^(s-1) = (t:ℂ)^(s-1-1)*(t:ℂ) := by
    calc
      _ = (t:ℂ)^((s-1-1)+1) := congrArg (fun z : ℂ => (t:ℂ)^z) (by ring)
      _ = _ := by rw [cpow_add _ _ ht₀,cpow_one]
  rw [he]
  push_cast
  ring

theorem hasse_tsum_right {s : ℂ} (hs : 1 < s.re) :
    ∑' n, hasseTerm s n = riemannZeta₁ s := by
  have hs₁ : s ≠ 1 := by intro he; simp [he] at hs
  have hΓ : Gamma (s-1) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hH :
      (∑' n, ∫ t in Ioi 0, hasseIntegrand s n t) =
        ∫ t in Ioi 0, ∑' n, hasseIntegrand s n t :=
    integral_tsum_of_summable_integral_norm
      (fun n => hasseIntegrand_integrable (show 1-(n:ℝ)<s.re by
        have := Nat.cast_nonneg (α := ℝ) n; linarith)) (integral_norm_hasse_right hs)
  have hD :
      (∑' n, ∫ t in Ioi 0, dirichletIntegrand s n t) =
        ∫ t in Ioi 0, ∑' n, dirichletIntegrand s n t :=
    integral_tsum_of_summable_integral_norm (dirichletIntegrand_integrable hs)
      (summable_integral_norm_dirichlet hs)
  have hSums : (∫ t in Ioi 0, ∑' n, hasseIntegrand s n t) =
      ∫ t in Ioi 0, ∑' n, dirichletIntegrand s n t :=
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => equal_integrand_sums ht s)
  calc
    ∑' n, hasseTerm s n =
        (∑' n, ∫ t in Ioi 0, hasseIntegrand s n t) / Gamma (s-1) := by
      rw [← tsum_div_const]
      apply tsum_congr
      intro n
      rw [integral_hasseIntegrand]
      exact hasse_mellin (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    _ = (∑' n, ∫ t in Ioi 0, dirichletIntegrand s n t) / Gamma (s-1) := by
      rw [hH,hD,hSums]
    _ = (riemannZeta s * Gamma s) / Gamma (s-1) := by
      simp_rw [integral_dirichletIntegrand hs]
      rw [tsum_mul_right,sample_gt_one_tsum hs]
    _ = riemannZeta₁ s := by
      have h := Gamma_add_one (s-1) (sub_ne_zero.mpr hs₁)
      rw [sub_add_cancel] at h
      rw [h,riemannZeta_eq_inv_sub_mul hs₁]
      field_simp [hΓ,sub_ne_zero.mpr hs₁]


end OMA.S_mo_192124

namespace OMA.S_mo_192124

open Complex MeasureTheory Filter Set Topology Finset

theorem rpow_le_endpoint_sum {x a b c : ℝ} (hx : 0 < x)
    (hab : a ≤ b) (hbc : b ≤ c) : x^b ≤ x^a + x^c := by
  by_cases h : x ≤ 1
  · exact (Real.rpow_le_rpow_of_exponent_ge hx h hab).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hx.le _))
  · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hbc).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hx.le _))

theorem hasse_tail_integral_bound {a c : ℝ} {s : ℂ} {n : ℕ}
    (hs : 1-(n:ℝ) < s.re) (ha : -1-(n:ℝ) < a) (hc : -1-(n:ℝ) < c)
    (hlo : a ≤ s.re-2) (hhi : s.re-2 ≤ c) :
    ‖hasseTerm s n‖ ≤ ‖(Gamma (s-1))⁻¹‖ *
      ((∫ t in Ioi 0, positivePowerKernel a n t) + ∫ t in Ioi 0, positivePowerKernel c n t) := by
  rw [hasse_mellin hs,← integral_hasseIntegrand,div_eq_mul_inv,norm_mul,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have haInt := positivePowerKernel_integrable (n := n) ha
  have hcInt := positivePowerKernel_integrable (n := n) hc
  calc
    ‖∫ t in Ioi 0, hasseIntegrand s n t‖ ≤ ∫ t in Ioi 0, ‖hasseIntegrand s n t‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi 0, (positivePowerKernel a n t + positivePowerKernel c n t) := by
      apply setIntegral_mono_on (hasseIntegrand_integrable hs).norm (haInt.add hcInt) measurableSet_Ioi
      intro t ht
      rw [norm_hasseIntegrand ht]
      simp only [positivePowerKernel,Pi.add_apply]
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (rpow_le_endpoint_sum ht hlo hhi) (kernelWeight_nonneg ht n)
    _ = _ := integral_add haInt hcInt

theorem differentiable_hasse_tsum : Differentiable ℂ (fun s => ∑' n, hasseTerm s n) := by
  intro s
  let g (z : ℂ) := (Gamma (z-1))⁻¹
  have hg : Differentiable ℂ g := by
    have hArg : Differentiable ℂ (fun z : ℂ => z-1) := differentiable_id.sub_const 1
    simpa only [g,Function.comp_apply,one_div] using! differentiable_one_div_Gamma.comp hArg
  let U := Metric.ball s 1 ∩ g ⁻¹' Metric.ball (g s) 1
  have hU : IsOpen U := Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage hg.continuous)
  have hsU : s ∈ U := ⟨Metric.mem_ball_self zero_lt_one,Metric.mem_ball_self zero_lt_one⟩
  let C := ‖s‖+1
  let G := ‖g s‖+1
  let a := -C-2
  let c := C+2
  obtain ⟨N,hN⟩ := exists_nat_gt (C+3)
  have ha : -1-(N:ℝ) < a := by dsimp [a]; linarith
  have hc : -1-(N:ℝ) < c := by dsimp [c,C] at *; linarith [norm_nonneg s]
  let majorant (n : ℕ) := G *
    ((∫ t in Ioi 0, positivePowerKernel a (n+N) t) + ∫ t in Ioi 0, positivePowerKernel c (n+N) t)
  have hMajorant : Summable majorant :=
    ((summable_integrals_positiveKernel ha).add (summable_integrals_positiveKernel hc)).mul_left G
  have hD := differentiableOn_tsum_of_summable_norm
    (F := fun n z => hasseTerm z (n+N)) hMajorant
    (fun n => (differentiable_hasseTerm (n+N)).differentiableOn) hU
    (fun n z hz => by
      have hzNorm : ‖z‖ ≤ C := norm_near_center hz.1
      have hgBound : ‖g z‖ ≤ G := norm_near_center hz.2
      have hZR : |z.re| ≤ C := (abs_re_le_norm z).trans hzNorm
      have hlo : a ≤ z.re-2 := by dsimp [a]; linarith [(abs_le.mp hZR).1]
      have hhi : z.re-2 ≤ c := by dsimp [c]; linarith [(abs_le.mp hZR).2]
      have hzn : 1-((n+N:ℕ):ℝ) < z.re := by
        push_cast
        linarith [(abs_le.mp hZR).1,Nat.cast_nonneg (α := ℝ) n]
      have hCount : (N:ℝ) ≤ ((n+N:ℕ):ℝ) := by exact_mod_cast (Nat.le_add_left N n)
      have hn₁ : -1-((n+N:ℕ):ℝ) < a := by linarith
      have hn₂ : -1-((n+N:ℕ):ℝ) < c := by linarith
      have hbound := hasse_tail_integral_bound hzn hn₁ hn₂ hlo hhi
      apply hbound.trans
      apply mul_le_mul_of_nonneg_right hgBound
      apply add_nonneg
      · exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
          mul_nonneg (Real.rpow_nonneg ht.le _) (kernelWeight_nonneg ht _)
      · exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
          mul_nonneg (Real.rpow_nonneg ht.le _) (kernelWeight_nonneg ht _))
  have hTail := (hD s hsU).differentiableAt (hU.mem_nhds hsU)
  have hFin : DifferentiableAt ℂ (fun z => ∑ n ∈ range N, hasseTerm z n) s :=
    (Differentiable.fun_sum fun n _ => differentiable_hasseTerm n).differentiableAt
  have hAll : (fun z => ∑' n, hasseTerm z n) =
      fun z => (∑ n ∈ range N, hasseTerm z n) + ∑' n, hasseTerm z (n+N) := by
    funext z
    exact ((summable_norm_hasse z).of_norm.sum_add_tsum_nat_add N).symm
  rw [hAll]
  exact hFin.add hTail

theorem hasse_tsum (s : ℂ) : ∑' n, hasseTerm s n = riemannZeta₁ s := by
  have hA := differentiable_hasse_tsum.differentiableOn.analyticOnNhd (s := univ) isOpen_univ
  have hB := differentiable_riemannZeta₁.differentiableOn.analyticOnNhd (s := univ) isOpen_univ
  have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  have hEq : (fun z => ∑' n, hasseTerm z n) =ᶠ[𝓝 (2 : ℂ)] riemannZeta₁ := by
    filter_upwards [hV] with z hz
    exact hasse_tsum_right hz
  exact congrFun (hA.eq_of_eventuallyEq hB hEq) s

theorem zeta_hasse (s : ℂ) (hs : s ≠ 1) :
    riemannZeta s = (∑' n, hasseTerm s n)/(s-1) := by
  rw [hasse_tsum,riemannZeta_eq_inv_sub_mul hs,div_eq_mul_inv,mul_comm]


end OMA.S_mo_192124

theorem OMA.solution : type_of% @OMA.S_mo_192124.main := by
  constructor
  · intro s hs hne
    exact ⟨OMA.S_mo_192124.summable_symmetric_norm s hs hne,
      OMA.S_mo_192124.summable_trapezoid_norm s hs,
      OMA.S_mo_192124.zeta_symmetric hs hne, OMA.S_mo_192124.zeta_trapezoid hs hne⟩
  · intro s hne
    exact ⟨OMA.S_mo_192124.summable_norm_hasse s, OMA.S_mo_192124.zeta_hasse s hne⟩
