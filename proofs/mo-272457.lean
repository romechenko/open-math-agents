import OMAStatements.S_mo_272457

/-!
The overlap of two shifted noise laws bounds the positive part after
convolution. Integrating that inequality over likelihood-ratio thresholds
gives the relative-entropy bound. Nearly deterministic binary noise makes
the contraction ratio approach one.
-/

open scoped BigOperators

namespace OMA.S_mo_272457

private noncomputable def positivePart (x : ℝ) : ℝ := max x 0

private theorem positivePart_sub_positivePart_neg (x : ℝ) :
    positivePart x - positivePart (-x) = x := by
  by_cases h : 0 ≤ x
  · simp [positivePart, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · have hx : x ≤ 0 := le_of_lt (lt_of_not_ge h)
    simp [positivePart, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]

private theorem positivePart_channel_contraction {I J : Type*} [Fintype I] [Fintype J]
    (K : I → J → ℝ) (hK : ∀ i j, 0 ≤ K i j) (a : ℝ) (ha : a ≤ 1)
    (hover : ∀ i k, ∑ j, positivePart (K i j - K k j) ≤ 1 - a)
    (s : I → ℝ) (hs : ∑ i, s i ≤ 0) :
    (∑ j, positivePart (∑ i, s i * K i j)) ≤ (1 - a) * (∑ i, positivePart (s i)) := by
  classical
  let u := fun i => positivePart (s i)
  let v := fun i => positivePart (-s i)
  let U := ∑ i, u i
  let V := ∑ i, v i
  have hu (i : I) : 0 ≤ u i := le_max_right _ _
  have hv (i : I) : 0 ≤ v i := le_max_right _ _
  have hU : 0 ≤ U := Finset.sum_nonneg fun i _ => hu i
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ => hv i
  have huv (i : I) : u i - v i = s i := positivePart_sub_positivePart_neg _
  have hUV : U ≤ V := by
    have h := Finset.sum_sub_distrib (s := Finset.univ) (f := u) (g := v)
    simp_rw [huv] at h
    change ∑ i, s i = U - V at h
    linarith
  by_cases hV0 : V = 0
  · have hU0 : U = 0 := le_antisymm (hUV.trans hV0.le) hU
    have hu0 (i : I) : u i = 0 := by
      have hi : u i ≤ U := Finset.single_le_sum (fun j _ => hu j) (Finset.mem_univ i)
      exact le_antisymm (hi.trans hU0.le) (hu i)
    have hnonpos (i : I) : s i ≤ 0 := (le_max_left (s i) 0).trans (hu0 i).le
    have hzero (j : J) : positivePart (∑ i, s i * K i j) = 0 :=
      max_eq_right (Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (hnonpos i) (hK i j))
    simp_rw [hzero]
    exact le_trans (by simp) (mul_nonneg (sub_nonneg.mpr ha) hU)
  · have hVpos := lt_of_le_of_ne hV (Ne.symm hV0)
    let v' := fun i => v i / V
    have hv' (i : I) : 0 ≤ v' i := div_nonneg (hv i) hV
    have hv'sum : ∑ i, v' i = 1 := by
      simp only [v', ← Finset.sum_div]
      exact div_self hV0
    have hscale (i : I) : U * v' i ≤ v i := by
      change U * (v i / V) ≤ v i
      rw [← mul_div_assoc, div_le_iff₀ hVpos]
      exact mul_le_mul_of_nonneg_right hUV (hv i) |>.trans_eq (mul_comm _ _)
    let w := fun (i k : I) => u i * v' k
    have hw (i k : I) : 0 ≤ w i k := mul_nonneg (hu i) (hv' k)
    have hrow (i : I) : ∑ k, w i k = u i := by
      simp only [w, ← Finset.mul_sum, hv'sum, mul_one]
    have hcol (k : I) : ∑ i, w i k = U * v' k := by
      simp only [w, ← Finset.sum_mul, U]
    have hpoint (j : J) : positivePart (∑ i, s i * K i j) ≤
        ∑ i, ∑ k, w i k * positivePart (K i j - K k j) := by
      apply max_le
      · have hleft : ∑ i, s i * K i j = (∑ i, u i * K i j) - ∑ i, v i * K i j := by
          simp_rw [← huv, sub_mul, Finset.sum_sub_distrib]
        have hright : ∑ i, ∑ k, w i k * (K i j - K k j) =
            (∑ i, u i * K i j) - ∑ k, (U * v' k) * K k j := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          congr 1
          · simp_rw [← Finset.sum_mul, hrow]
          · rw [Finset.sum_comm]
            simp_rw [← Finset.sum_mul, hcol]
        rw [hleft]
        calc
          _ ≤ (∑ i, u i * K i j) - ∑ k, (U * v' k) * K k j :=
            sub_le_sub_left (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hscale k) (hK k j)) _
          _ = ∑ i, ∑ k, w i k * (K i j - K k j) := hright.symm
          _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (le_max_left _ _) (hw i k)
      · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
          mul_nonneg (hw i k) (le_max_right _ _)
    calc
      _ ≤ ∑ j, ∑ i, ∑ k, w i k * positivePart (K i j - K k j) :=
        Finset.sum_le_sum fun j _ => hpoint j
      _ = ∑ i, ∑ k, w i k * ∑ j, positivePart (K i j - K k j) := by
        rw [Finset.sum_comm]
        congr with i
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      _ ≤ ∑ i, ∑ k, w i k * (1 - a) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hover i k) (hw i k)
      _ = _ := by
        simp_rw [← Finset.sum_mul, hrow, mul_comm (∑ i, u i)]
        rfl

private theorem translated_sum {G : Type*} [Fintype G] [AddCommGroup G]
    (r : G → ℝ) (i : G) : (∑ z, r (z - i)) = ∑ z, r z := by
  simpa only [Equiv.coe_addRight, sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-i)) r

private theorem positivePart_convolution_contraction {G : Type*} [Fintype G] [AddCommGroup G]
    (r : G → ℝ) (hr : IsPMF r) (a : ℝ) (ha : ∀ g, a ≤ overlap r g)
    (s : G → ℝ) (hs : ∑ i, s i ≤ 0) :
    (∑ z, positivePart (convolution s r z)) ≤ (1 - a) * (∑ i, positivePart (s i)) := by
  classical
  have ha1 : a ≤ 1 := by
    simpa [overlap, hr.2] using ha 0
  apply positivePart_channel_contraction (fun i z => r (z - i)) (fun i z => hr.1 _) a ha1
  · intro i k
    have hmin (z : G) :
        positivePart (r (z - i) - r (z - k)) = r (z - i) - min (r (z - i)) (r (z - k)) := by
      unfold positivePart
      rcases le_total (r (z - i)) (r (z - k)) with h | h
      · simp [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
      · simp [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    simp_rw [hmin, Finset.sum_sub_distrib, translated_sum, hr.2]
    have hsum : (∑ z, min (r (z - i)) (r (z - k))) = overlap r (i - k) := by
      unfold overlap
      rw [← translated_sum (fun x => min (r x) (r (x + (i - k)))) i]
      congr 1
      funext z
      congr 2
      abel
    rw [hsum]
    exact sub_le_sub_left (ha _) _
  · exact hs

open MeasureTheory intervalIntegral Set

private noncomputable def lowerKernel (x t : ℝ) : ℝ := positivePart (t - x) / t
private noncomputable def upperKernel (x t : ℝ) : ℝ := positivePart (x - t) / t

private theorem interval_from_agreement {f g : ℝ → ℝ} {l u : ℝ} (hlu : l ≤ u)
    (h : EqOn f g (Icc l u)) (hg : IntervalIntegrable g volume l u) :
    IntervalIntegrable f volume l u ∧ (∫ t in l..u, f t) = ∫ t in l..u, g t := by
  refine ⟨hg.congr ?_, integral_congr ?_⟩
  · rw [uIoc_of_le hlu]
    exact h.symm.mono Ioc_subset_Icc_self
  · rw [uIcc_of_le hlu]
    exact h

private theorem affine_div_integral (A B l u : ℝ) (hl : 0 < l) (hlu : l ≤ u) :
    IntervalIntegrable (fun t => (A + B * t) / t) volume l u ∧
      (∫ t in l..u, (A + B * t) / t) = A * Real.log (u / l) + B * (u - l) := by
  have hinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume l u := by
    apply ContinuousOn.intervalIntegrable_of_Icc hlu
    exact continuousOn_id.inv₀ fun t ht => ne_of_gt (hl.trans_le ht.1)
  have hlin : IntervalIntegrable (fun t : ℝ => A * t⁻¹ + B) volume l u :=
    (hinv.const_mul A).add intervalIntegrable_const
  obtain ⟨hi, heq⟩ := interval_from_agreement hlu
    (f := fun t => (A + B * t) / t) (g := fun t => A * t⁻¹ + B) (by
      intro t ht
      change (A + B * t) / t = _
      field_simp [ne_of_gt (hl.trans_le ht.1)]) hlin
  refine ⟨hi, ?_⟩
  rw [heq, integral_add (hinv.const_mul A) intervalIntegrable_const, intervalIntegral.integral_const_mul,
    integral_inv_of_pos hl (hl.trans_le hlu), intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem upperKernel_tail_zero (x l u : ℝ) (hxl : x ≤ l) (hlu : l ≤ u) :
    IntervalIntegrable (upperKernel x) volume l u ∧ (∫ t in l..u, upperKernel x t) = 0 := by
  simpa only [intervalIntegral.integral_zero] using
    (interval_from_agreement hlu (f := upperKernel x) (g := fun _ => 0) (by
      intro t ht
      simp [upperKernel, positivePart, max_eq_right (sub_nonpos.mpr (hxl.trans ht.1))])
      intervalIntegrable_const)

private theorem lowerKernel_head_zero (x l u : ℝ) (hux : u ≤ x) (hlu : l ≤ u) :
    IntervalIntegrable (lowerKernel x) volume l u ∧ (∫ t in l..u, lowerKernel x t) = 0 := by
  simpa only [intervalIntegral.integral_zero] using
    (interval_from_agreement hlu (f := lowerKernel x) (g := fun _ => 0) (by
      intro t ht
      simp [lowerKernel, positivePart, max_eq_right (sub_nonpos.mpr (ht.2.trans hux))])
      intervalIntegrable_const)

private theorem lowerKernel_zero :
    IntervalIntegrable (lowerKernel 0) volume 0 1 ∧ (∫ t in (0 : ℝ)..1, lowerKernel 0 t) = 1 := by
  have heq : EqOn (fun _ : ℝ => (1 : ℝ)) (lowerKernel 0) (Ioc 0 1) := by
    intro t ht
    simp [lowerKernel, positivePart, max_eq_left ht.1.le, ne_of_gt ht.1]
  have hInt : IntervalIntegrable (lowerKernel 0) volume 0 1 := by
    apply (intervalIntegrable_const (c := (1 : ℝ))).congr
    rwa [uIoc_of_le zero_le_one]
  refine ⟨hInt, ?_⟩
  rw [integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc heq.symm,
    ← integral_of_le zero_le_one]
  simp

private theorem lowerKernel_eval (x : ℝ) (hx : 0 ≤ x) :
    IntervalIntegrable (lowerKernel x) volume 0 1 ∧
      (∫ t in (0 : ℝ)..1, lowerKernel x t) =
        if x ≤ 1 then x * Real.log x - x + 1 else 0 := by
  by_cases hlow : x ≤ 1
  · rw [if_pos hlow]
    rcases eq_or_lt_of_le hx with rfl | hpos
    · simpa using lowerKernel_zero
    obtain ⟨h0, hzero⟩ := lowerKernel_head_zero x 0 x le_rfl hx
    obtain ⟨hlin, hval⟩ := affine_div_integral (-x) 1 x 1 hpos hlow
    obtain ⟨h1, hmatch⟩ := interval_from_agreement hlow
      (f := lowerKernel x) (g := fun t => (-x + 1 * t) / t) (by
        intro t ht
        change positivePart (t - x) / t = (-x + 1 * t) / t
        rw [positivePart, max_eq_left (sub_nonneg.mpr ht.1), one_mul, sub_eq_neg_add]) hlin
    refine ⟨h0.trans h1, ?_⟩
    rw [← integral_add_adjacent_intervals h0 h1, hzero, zero_add, hmatch, hval,
      one_div, Real.log_inv]
    ring
  · rw [if_neg hlow]
    exact lowerKernel_head_zero x 0 1 (le_of_not_ge hlow) zero_le_one

private theorem upperKernel_eval (x b : ℝ) (hb : 1 ≤ b) (hxb : x ≤ b) :
    IntervalIntegrable (upperKernel x) volume 1 b ∧
      (∫ t in (1 : ℝ)..b, upperKernel x t) =
        if 1 ≤ x then x * Real.log x - x + 1 else 0 := by
  by_cases hhigh : 1 ≤ x
  · rw [if_pos hhigh]
    obtain ⟨h1, hval⟩ := affine_div_integral x (-1) 1 x zero_lt_one hhigh
    obtain ⟨hm, hmatch⟩ := interval_from_agreement hhigh
      (f := upperKernel x) (g := fun t => (x + (-1) * t) / t) (by
        intro t ht
        change positivePart (x - t) / t = (x + (-1) * t) / t
        rw [positivePart, max_eq_left (sub_nonneg.mpr ht.2), neg_one_mul, sub_eq_add_neg]) h1
    obtain ⟨h2, htail⟩ := upperKernel_tail_zero x x b le_rfl hxb
    refine ⟨hm.trans h2, ?_⟩
    rw [← integral_add_adjacent_intervals hm h2, hmatch, hval, htail, add_zero, div_one]
    ring
  · rw [if_neg hhigh]
    exact upperKernel_tail_zero x 1 b (le_of_not_ge hhigh) hb

private theorem scalar_kl_integrals (p q b : ℝ) (hp : 0 ≤ p) (hq : 0 < q)
    (hb : 1 ≤ b) (hpb : p / q ≤ b) :
    IntervalIntegrable (fun t => positivePart (t * q - p) / t) volume 0 1 ∧
    IntervalIntegrable (fun t => positivePart (p - t * q) / t) volume 1 b ∧
    (∫ t in (0 : ℝ)..1, positivePart (t * q - p) / t) +
      (∫ t in (1 : ℝ)..b, positivePart (p - t * q) / t) =
        p * Real.log (p / q) - p + q := by
  let x := p / q
  have hx : 0 ≤ x := div_nonneg hp hq.le
  have hex : q * x = p := by
    change q * (p / q) = p
    field_simp
  have hlo (t : ℝ) : positivePart (t * q - p) / t = q * lowerKernel x t := by
    unfold lowerKernel positivePart
    rw [← hex, show t * q - q * x = q * (t - x) by ring, ← mul_zero q, ← mul_max_of_nonneg _ _ hq.le,
      mul_div_assoc, mul_zero]
  have hup (t : ℝ) : positivePart (p - t * q) / t = q * upperKernel x t := by
    unfold upperKernel positivePart
    rw [← hex, show q * x - t * q = q * (x - t) by ring, ← mul_zero q, ← mul_max_of_nonneg _ _ hq.le,
      mul_div_assoc, mul_zero]
  obtain ⟨hL, hlval⟩ := lowerKernel_eval x hx
  obtain ⟨hU, huval⟩ := upperKernel_eval x b hb hpb
  simp_rw [hlo, hup]
  refine ⟨hL.const_mul q, hU.const_mul q, ?_⟩
  have hxq : q * x / q = x := by field_simp
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hlval, huval, ← hex, hxq]
  change q * (if x ≤ 1 then x * Real.log x - x + 1 else 0) +
    q * (if 1 ≤ x then x * Real.log x - x + 1 else 0) = q * x * Real.log x - q * x + q
  rcases lt_trichotomy x 1 with h | h | h
  · rw [if_pos h.le, if_neg (not_le_of_gt h), mul_zero, add_zero]
    ring
  · simp [h]
  · rw [if_neg (not_le_of_gt h), if_pos h.le, mul_zero, zero_add]
    ring

private theorem convolution_pmf {G : Type*} [Fintype G] [AddCommGroup G]
    (p r : G → ℝ) (hp : IsPMF p) (hr : IsPMF r) :
    IsPMF (convolution p r) := by
  refine ⟨fun z => Finset.sum_nonneg (fun i _ => mul_nonneg (hp.1 i) (hr.1 _)), ?_⟩
  unfold convolution
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, translated_sum, hr.2, mul_one]
  exact hp.2

private theorem convolution_pos {G : Type*} [Fintype G] [AddCommGroup G]
    (q r : G → ℝ) (hq : ∀ x, 0 < q x) (hr : IsPMF r) (z : G) :
    0 < convolution q r z := by
  classical
  have hex : ∃ y, 0 < r y := by
    by_contra! h
    have hzero (i : G) : r i = 0 := le_antisymm (h i) (hr.1 i)
    simpa [hzero] using hr.2
  obtain ⟨y, hy⟩ := hex
  have hterm : 0 < q (z - y) * r (z - (z - y)) := by
    rw [sub_sub_cancel]
    exact mul_pos (hq _) hy
  exact hterm.trans_le (Finset.single_le_sum (fun i _ => mul_nonneg (hq i).le (hr.1 _))
    (Finset.mem_univ (z - y)))

private noncomputable def lowerTrace {G : Type*} [Fintype G] (p q : G → ℝ) (t : ℝ) : ℝ :=
  (∑ i, positivePart (t * q i - p i)) / t

private noncomputable def upperTrace {G : Type*} [Fintype G] (p q : G → ℝ) (t : ℝ) : ℝ :=
  (∑ i, positivePart (p i - t * q i)) / t

private theorem kl_eq_trace_integrals {G : Type*} [Fintype G]
    (p q : G → ℝ) (hp : IsPMF p) (hq : IsPMF q) (hqp : ∀ i, 0 < q i)
    (b : ℝ) (hb : 1 ≤ b) (hbound : ∀ i, p i / q i ≤ b) :
    IntervalIntegrable (lowerTrace p q) volume 0 1 ∧
    IntervalIntegrable (upperTrace p q) volume 1 b ∧
      kl p q = (∫ t in (0 : ℝ)..1, lowerTrace p q t) +
        (∫ t in (1 : ℝ)..b, upperTrace p q t) := by
  have h (i : G) := scalar_kl_integrals (p i) (q i) b (hp.1 i) (hqp i) hb (hbound i)
  have hl (i : G) := (h i).1
  have hu (i : G) := (h i).2.1
  have hEL : lowerTrace p q = fun t => ∑ i, positivePart (t * q i - p i) / t :=
    funext fun t => Finset.sum_div _ _ _
  have hEU : upperTrace p q = fun t => ∑ i, positivePart (p i - t * q i) / t :=
    funext fun t => Finset.sum_div _ _ _
  rw [hEL, hEU]
  have heq (f : G → ℝ → ℝ) : (∑ i, f i) = fun t => ∑ i, f i t := by
    funext t
    rw [Finset.sum_apply]
  have hLI := IntervalIntegrable.sum Finset.univ (fun i _ => hl i)
  have hUI := IntervalIntegrable.sum Finset.univ (fun i _ => hu i)
  rw [heq] at hLI hUI
  refine ⟨hLI, hUI, ?_⟩
  rw [integral_finsetSum (fun i _ => hl i), integral_finsetSum (fun i _ => hu i),
    ← Finset.sum_add_distrib]
  simp_rw [fun i => (h i).2.2, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp.2, hq.2]
  unfold kl
  ring

private theorem convolution_sub_scaled {G : Type*} [Fintype G] [AddCommGroup G]
    (p q r : G → ℝ) (t : ℝ) (z : G) :
    convolution (fun i => p i - t * q i) r z = convolution p r z - t * convolution q r z := by
  simp only [convolution, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

private theorem convolution_scaled_sub {G : Type*} [Fintype G] [AddCommGroup G]
    (p q r : G → ℝ) (t : ℝ) (z : G) :
    convolution (fun i => t * q i - p i) r z = t * convolution q r z - convolution p r z := by
  simp only [convolution, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

private theorem kl_convolution_le {G : Type*} [Fintype G] [AddCommGroup G]
    (p q r : G → ℝ) (hp : IsPMF p) (hq : IsPMF q) (hr : IsPMF r)
    (hqp : ∀ x, 0 < q x) (a : ℝ) (ha : ∀ g, a ≤ overlap r g) :
    kl (convolution p r) (convolution q r) ≤ (1 - a) * kl p q := by
  let P := convolution p r
  let Q := convolution q r
  have hP : IsPMF P := convolution_pmf p r hp hr
  have hQ : IsPMF Q := convolution_pmf q r hq hr
  have hQp (z : G) : 0 < Q z := convolution_pos q r hqp hr z
  let b := 1 + (∑ i, p i / q i) + ∑ i, P i / Q i
  have hnonneg (i : G) : 0 ≤ p i / q i := div_nonneg (hp.1 i) (hqp i).le
  have hNonneg (i : G) : 0 ≤ P i / Q i := div_nonneg (hP.1 i) (hQp i).le
  have hs : 0 ≤ ∑ i, p i / q i := Finset.sum_nonneg fun i _ => hnonneg i
  have hS : 0 ≤ ∑ i, P i / Q i := Finset.sum_nonneg fun i _ => hNonneg i
  have hb : 1 ≤ b := by dsimp [b]; linarith
  have hl (i : G) : p i / q i ≤ b := by
    have hi := Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
    dsimp [b]
    linarith
  have hL (i : G) : P i / Q i ≤ b := by
    have hi := Finset.single_le_sum (fun j _ => hNonneg j) (Finset.mem_univ i)
    dsimp [b]
    linarith
  obtain ⟨hpinL, hpinU, hpin⟩ := kl_eq_trace_integrals p q hp hq hqp b hb hl
  obtain ⟨hpoutL, hpoutU, hpout⟩ := kl_eq_trace_integrals P Q hP hQ hQp b hb hL
  have hbelow (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      lowerTrace P Q t ≤ (1 - a) * lowerTrace p q t := by
    have hmass : (∑ i, (t * q i - p i)) ≤ 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hq.2, hp.2, mul_one]
      exact sub_nonpos.mpr ht1
    have h := positivePart_convolution_contraction r hr a ha (fun i => t * q i - p i) hmass
    simp_rw [convolution_scaled_sub] at h
    rw [lowerTrace, lowerTrace, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h ht0
  have habove (t : ℝ) (ht : 1 ≤ t) :
      upperTrace P Q t ≤ (1 - a) * upperTrace p q t := by
    have hmass : (∑ i, (p i - t * q i)) ≤ 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hq.2, hp.2, mul_one]
      exact sub_nonpos.mpr ht
    have h := positivePart_convolution_contraction r hr a ha (fun i => p i - t * q i) hmass
    simp_rw [convolution_sub_scaled] at h
    rw [upperTrace, upperTrace, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h (zero_le_one.trans ht)
  change kl P Q ≤ (1 - a) * kl p q
  rw [hpout, hpin, mul_add, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  exact add_le_add
    (integral_mono_on zero_le_one hpoutL (hpinL.const_mul _) (fun t ht => hbelow t ht.1 ht.2))
    (integral_mono_on hb hpoutU (hpinU.const_mul _) (fun t ht => habove t ht.1))

open Filter
open scoped Topology

private noncomputable def binaryMass (x : ℝ) (i : ZMod 2) : ℝ :=
  if i = 0 then x else 1 - x

private theorem binary_univ : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide

private theorem binary_mass_pmf (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    IsPMF (binaryMass x) := by
  refine ⟨fun i => ?_, ?_⟩
  · unfold binaryMass
    split
    · exact hx0
    · exact sub_nonneg.mpr hx1
  · simp [binaryMass, binary_univ]

private theorem binary_mass_pos (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (i : ZMod 2) :
    0 < binaryMass x i := by
  unfold binaryMass
  split
  · exact hx0
  · exact sub_pos.mpr hx1

private theorem convolution_binary_one (p : ZMod 2 → ℝ) (z : ZMod 2) :
    convolution p (binaryMass 1) z = p z := by
  classical
  unfold convolution
  rw [Finset.sum_eq_single z]
  · simp [binaryMass]
  · intro i _ hi
    simp [binaryMass, sub_ne_zero.mpr hi.symm]
  · simp

private theorem binary_kl_pos : 0 < kl (binaryMass (1 / 4)) (binaryMass (1 / 2)) := by
  have harg : (27 / 16 : ℝ) = (1 / 2) * (3 / 2)^3 := by norm_num
  have hlog : Real.log (27 / 16) = Real.log (1 / 2) + 3 * Real.log (3 / 2) := by
    rw [harg, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hp : 0 < Real.log (27 / 16) := Real.log_pos (by norm_num)
  rw [hlog] at hp
  unfold kl
  simp only [binary_univ, Finset.sum_insert (by decide : (0 : ZMod 2) ∉ ({1} : Finset (ZMod 2))),
    Finset.sum_singleton, binaryMass, if_neg (by decide : (1 : ZMod 2) ≠ 0)]
  norm_num
  linarith

private theorem kl_convolution_sharp (c : ℝ) (hc : c < 1) :
    ∃ p q r : ZMod 2 → ℝ, IsPMF p ∧ IsPMF q ∧ IsPMF r ∧
        (∀ x, 0 < p x ∧ 0 < q x ∧ 0 < r x) ∧
        p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
        c * kl p q < kl (convolution p r) (convolution q r) := by
  let p := binaryMass (1 / 4)
  let q := binaryMass (1 / 2)
  let R := fun t : ℝ => binaryMass (1 - t)
  have hpos : 0 < kl p q := binary_kl_pos
  have hc0 : c * kl p q < kl p q := by
    simpa using mul_lt_mul_of_pos_right hc hpos
  have hom (s : ZMod 2 → ℝ) (i : ZMod 2) : Continuous (fun t => convolution s (R t) i) := by
    unfold convolution
    apply continuous_finsetSum _ fun j _ => ?_
    unfold R binaryMass
    split <;> fun_prop
  let f := fun t => kl (convolution p (R t)) (convolution q (R t))
  have h0 (s : ZMod 2 → ℝ) (i : ZMod 2) : convolution s (R 0) i = s i := by
    simpa [R] using convolution_binary_one s i
  have hf0 : f 0 = kl p q := by
    unfold f kl
    simp_rw [h0]
  have hterm (i : ZMod 2) : ContinuousAt (fun t => convolution p (R t) i *
      Real.log (convolution p (R t) i / convolution q (R t) i)) 0 := by
    have hp0 : 0 < convolution p (R 0) i := by
      rw [h0]
      exact binary_mass_pos _ (by norm_num) (by norm_num) _
    have hq0 : 0 < convolution q (R 0) i := by
      rw [h0]
      exact binary_mass_pos _ (by norm_num) (by norm_num) _
    exact (hom p i).continuousAt.mul (((hom p i).continuousAt.div (hom q i).continuousAt
      (ne_of_gt hq0)).log (ne_of_gt (div_pos hp0 hq0)))
  have hf : ContinuousAt f 0 := by
    simp only [f, kl, binary_univ, Finset.sum_insert (by decide : (0 : ZMod 2) ∉ ({1} : Finset (ZMod 2))),
      Finset.sum_singleton]
    exact (hterm 0).add (hterm 1)
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), c * kl p q < f t :=
    hf.eventually (lt_mem_nhds (hf0.symm ▸ hc0))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1 hnear
  let t : ℝ := min (δ / 2) (1 / 8)
  have htpos : 0 < t := lt_min (by linarith) (by norm_num)
  have htlt : t < δ := (min_le_left _ _).trans_lt (by linarith)
  have httiny : t ≤ 1 / 8 := min_le_right _ _
  have htconv : c * kl p q < f t := hδsub (by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos htpos])
  refine ⟨p, q, R t, binary_mass_pmf _ (by norm_num) (by norm_num),
    binary_mass_pmf _ (by norm_num) (by norm_num), binary_mass_pmf _ (by linarith) (by linarith),
    fun i => ⟨binary_mass_pos _ (by norm_num) (by norm_num) i,
      binary_mass_pos _ (by norm_num) (by norm_num) i,
      binary_mass_pos _ (by linarith) (by linarith) i⟩, ?_, ?_, ?_, htconv⟩
  · intro h
    have h0 := congrFun h 0
    norm_num [p, q, binaryMass] at h0
  · intro h
    have h0 := congrFun h 0
    norm_num [p, R, binaryMass] at h0
    linarith
  · intro h
    have h0 := congrFun h 0
    norm_num [q, R, binaryMass] at h0
    linarith

end OMA.S_mo_272457

theorem OMA.solution : type_of% @OMA.S_mo_272457.main := by
  refine ⟨?_, OMA.S_mo_272457.kl_convolution_sharp⟩
  intro G _ _ p q r hp hq hr hqp a _ ha
  exact OMA.S_mo_272457.kl_convolution_le p q r hp hq hr hqp a ha
