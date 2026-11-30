import OMAStatements.S_mo_300569

namespace OMA.FejerMesh
open Filter OMA.S_mo_300569
open scoped Topology BigOperators

private noncomputable def dirichlet (r : ℕ) (t : ℝ) : ℝ :=
  1 + 2 * ∑ i ∈ Finset.range r, Real.cos (((i : ℝ)+1)*t)

private theorem sin_mul_dirichlet (r : ℕ) (t : ℝ) :
    Real.sin (t/2) * dirichlet r t = Real.sin (((r : ℝ)+1/2)*t) := by
  have key := Real.sin_mul_sum_cos r t t
  have hsum : (∑ i ∈ Finset.range r, Real.cos (t*(i : ℝ)+t)) =
      ∑ i ∈ Finset.range r, Real.cos (((i : ℝ)+1)*t) := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    ring
  rw [hsum] at key
  have hphase : ((r:ℝ)-1)*t/2+t = ((r:ℝ)+1)*t/2 := by ring
  rw [hphase] at key
  have h := Real.sin_add_sin (((r : ℝ)+1/2)*t) (-(t/2))
  rw [Real.sin_neg,
    show ((((r : ℝ)+1/2)*t)+(-(t/2)))/2 = (r:ℝ)*t/2 by ring,
    show ((((r : ℝ)+1/2)*t)-(-(t/2)))/2 = ((r:ℝ)+1)*t/2 by ring] at h
  unfold dirichlet
  rw [mul_add, mul_one, ← mul_left_comm, key]
  linarith

private theorem sum_odd (r : ℕ) :
    (∑ i ∈ Finset.range r, (1+2*(i:ℝ))) = (r:ℝ)^2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

/-- The Fejér kernel is the arithmetic mean of the Dirichlet kernels. -/
theorem fejer_average (N : ℕ) (t : ℝ) (h : t = 0 ∨ Real.sin (t/2) ≠ 0) :
    fejer N t = (∑ r ∈ Finset.range (N+1), dirichlet r t)/((N:ℝ)+1) := by
  by_cases ht : t = 0
  · subst t
    simp only [fejer, if_true, dirichlet, mul_zero, Real.cos_zero, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
    rw [sum_odd, Nat.cast_succ]
    have hn : ((N:ℝ)+1) ≠ 0 := by positivity
    field_simp
  · have hs : Real.sin (t/2) ≠ 0 := h.resolve_left ht
    have hn : ((N:ℝ)+1) ≠ 0 := by positivity
    have hsum : ((Real.sin (t/2))^2)*(∑ r ∈ Finset.range (N+1), dirichlet r t) =
        (Real.sin (((N:ℝ)+1)*t/2))^2 := by
      rw [pow_two, mul_assoc, Finset.mul_sum]
      simp only [sin_mul_dirichlet]
      have hcast : ∀ r : ℕ, ((r:ℝ)+1/2)*t = t*(r:ℝ)+t/2 := by intro r; ring
      simp_rw [hcast]
      have hsin := Real.sin_mul_sum_sin (N+1) t (t/2)
      push_cast at hsin
      rw [show ((N:ℝ)+1-1)*t/2+t/2 = ((N:ℝ)+1)*t/2 by ring] at hsin
      simpa only [pow_two] using hsin
    rw [fejer, if_neg ht]
    calc
      _ = ((Real.sin (t/2))^2 * ∑ r ∈ Finset.range (N+1), dirichlet r t) /
          (((N:ℝ)+1) * Real.sin (t/2)^2) := by rw [hsum]
      _ = (∑ r ∈ Finset.range (N+1), dirichlet r t)/((N:ℝ)+1) := by
        field_simp [hs]

private theorem abs_dirichlet_pi_le_one (r : ℕ) : |dirichlet r Real.pi| ≤ 1 := by
  have h := sin_mul_dirichlet r Real.pi
  rw [Real.sin_pi_div_two, one_mul] at h
  rw [h]
  exact Real.abs_sin_le_one _

private theorem abs_sine_ratio_error {x β : ℝ} (hx : 0 < x) (hx' : x ≤ 1)
    (hβ : |β| ≤ 1) :
    |Real.sin (β*x) / Real.sin x - β| ≤ x := by
  have hsin : x/2 ≤ Real.sin x := by
    have h1 := Real.sin_ge_sub_cube hx.le
    have h2 : x^3 ≤ x := by
      have hsq : x^2 ≤ 1 := by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx')]
      nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hsq)]
    nlinarith
  have hsin₀ : 0 < Real.sin x := by linarith
  have hβx : |β*x| ≤ x := by
    rw [abs_mul, abs_of_pos hx]
    simpa using mul_le_mul_of_nonneg_right hβ hx.le
  have ht₁ := Real.abs_sub_sin_le (β*x)
  have ht₂ := Real.abs_sub_sin_le x
  rw [abs_sub_comm] at ht₁
  rw [abs_of_pos hx] at ht₂
  have hfirst : |Real.sin (β*x) - β*x| ≤ x^3/6 :=
    ht₁.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hβx _) (by norm_num))
  have hsecond : |β*(x-Real.sin x)| ≤ x^3/6 := by
    rw [abs_mul]
    calc
      |β| * |x-Real.sin x| ≤ 1 * |x-Real.sin x| :=
        mul_le_mul_of_nonneg_right hβ (abs_nonneg _)
      _ ≤ x^3/6 := by simpa only [one_mul] using ht₂
  have herror : |Real.sin (β*x) - β*Real.sin x| ≤ x^3/3 := by
    rw [show Real.sin (β*x) - β*Real.sin x =
       (Real.sin (β*x)-β*x)+β*(x-Real.sin x) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  rw [show Real.sin (β*x) / Real.sin x - β =
        (Real.sin (β*x) - β*Real.sin x) / Real.sin x by
          field_simp [hsin₀.ne'],
    abs_div, abs_of_pos hsin₀, div_le_iff₀ hsin₀]
  apply herror.trans
  have hxs : x^3 ≤ x^2 := by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx')]
  have hsx := mul_le_mul_of_nonneg_left hsin hx.le
  nlinarith [sq_nonneg x]

end OMA.FejerMesh


namespace OMA.FejerMesh
open Filter OMA.S_mo_300569
open scoped Topology BigOperators

private noncomputable def meshEnd (n : ℕ) : ℤ := ⌈Real.pi * (n:ℝ)⌉ - 1

private noncomputable def meshSize (n : ℕ) : ℕ := (2*meshEnd n+1).toNat

private noncomputable def meshOffset (n : ℕ) : ℝ := (meshSize n:ℝ)-2*Real.pi*(n:ℝ)

private theorem meshEnd_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ meshEnd n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : (0:ℤ) < ⌈Real.pi * (n:ℝ)⌉ := Int.lt_ceil.mpr (by
    simpa using mul_pos Real.pi_pos hn')
  unfold meshEnd
  omega

private theorem meshSize_cast {n : ℕ} (hn : 0 < n) :
    (meshSize n:ℝ) = 2*(meshEnd n:ℝ)+1 := by
  have h := meshEnd_nonneg hn
  have h' : 0 ≤ (2*meshEnd n+1:ℤ) := by omega
  have he : ((meshSize n:ℕ):ℤ) = 2*meshEnd n+1 := Int.toNat_of_nonneg h'
  exact_mod_cast he

private theorem meshEnd_lims (n : ℕ) :
    (meshEnd n:ℝ) < Real.pi*(n:ℝ) ∧ Real.pi*(n:ℝ) ≤ (meshEnd n:ℝ)+1 := by
  constructor
  · exact Int.lt_ceil.mp (by unfold meshEnd; omega)
  · have h := Int.le_ceil (Real.pi*(n:ℝ))
    unfold meshEnd
    push_cast
    linarith

private theorem abs_meshOffset_le_one {n : ℕ} (hn : 0 < n) : |meshOffset n| ≤ 1 := by
  unfold meshOffset
  rw [meshSize_cast hn, abs_le]
  obtain ⟨h₁,h₂⟩ := meshEnd_lims n
  constructor <;> linarith

private theorem mesh_indices (n : ℕ) :
    ((Finset.Icc (-⌈Real.pi*(n:ℝ)⌉) ⌈Real.pi*(n:ℝ)⌉).filter
      (fun j : ℤ => -(Real.pi*(n:ℝ)) < (j:ℝ) ∧ (j:ℝ) < Real.pi*(n:ℝ))) =
        Finset.Icc (-meshEnd n) (meshEnd n) := by
  classical
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc]
  rw [neg_lt, ← Int.cast_neg, ← Int.lt_ceil, ← Int.lt_ceil]
  unfold meshEnd
  omega

private noncomputable def meshPoint (n i : ℕ) : ℝ := ((i:ℝ)-(meshEnd n:ℝ))/(n:ℝ)

private theorem mesh_remainder (N n : ℕ) :
    remainder N n = 2*Real.pi -
      (∑ i ∈ Finset.range (meshSize n), fejer N (meshPoint n i))/(n:ℝ) := by
  classical
  unfold remainder
  dsimp only
  rw [mesh_indices, Int.Icc_eq_finset_map, Finset.sum_map]
  have hs : (meshEnd n + 1 - -meshEnd n).toNat = meshSize n := by
    unfold meshSize
    congr 1
    omega
  rw [hs]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  simp [meshPoint, Function.Embedding.trans_apply, addLeftEmbedding_apply, sub_eq_add_neg, add_comm]

private theorem meshPoint_abs_lt_pi {n i : ℕ} (hn : 0 < n) (hi : i < meshSize n) :
    |meshPoint n i| < Real.pi := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h₁ : (i:ℝ) ≤ 2*(meshEnd n:ℝ) := by
    have h : ((i:ℝ)+1) ≤ (meshSize n:ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr hi
    rw [meshSize_cast hn] at h
    linarith
  have h₂ : (0:ℝ) ≤ (i:ℝ) := by positivity
  have hb := (meshEnd_lims n).1
  unfold meshPoint
  rw [abs_div, abs_of_pos hn', div_lt_iff₀ hn']
  rw [abs_lt]
  constructor <;> linarith

private theorem sum_mesh_cos_mul_sin {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Real.sin ((k:ℝ)/(2*(n:ℝ))) *
      (∑ i ∈ Finset.range (meshSize n), Real.cos ((k:ℝ)*meshPoint n i)) =
        Real.sin (((meshSize n:ℝ))*(k:ℝ)/(2*(n:ℝ))) := by
  have H := Real.sin_mul_sum_cos (meshSize n) ((k:ℝ)/(n:ℝ)) (-(meshEnd n:ℝ)*(k:ℝ)/(n:ℝ))
  have ht : ((k:ℝ)/(n:ℝ))/2 = (k:ℝ)/(2*(n:ℝ)) := by ring
  rw [ht] at H
  have hphase : (((meshSize n:ℝ)-1)*((k:ℝ)/(n:ℝ))/2 +
      -(meshEnd n:ℝ)*(k:ℝ)/(n:ℝ)) = 0 := by
    rw [meshSize_cast hn]
    ring
  rw [hphase, Real.cos_zero, mul_one] at H
  have hsum : (∑ i ∈ Finset.range (meshSize n),
      Real.cos ((k:ℝ)/(n:ℝ)*(i:ℝ)+ -(meshEnd n:ℝ)*(k:ℝ)/(n:ℝ))) =
        ∑ i ∈ Finset.range (meshSize n), Real.cos ((k:ℝ)*meshPoint n i) := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    unfold meshPoint
    ring
  rw [hsum, show (meshSize n:ℝ)*((k:ℝ)/(n:ℝ))/2 = (meshSize n:ℝ)*(k:ℝ)/(2*(n:ℝ)) by ring] at H
  exact H

private theorem mesh_cos_error {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n) :
    |(∑ i ∈ Finset.range (meshSize n), Real.cos ((k:ℝ)*meshPoint n i)) -
      meshOffset n * Real.cos ((k:ℝ)*Real.pi)| ≤ (k:ℝ)/(2*(n:ℝ)) := by
  let x := (k:ℝ)/(2*(n:ℝ))
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hx : 0 < x := by dsimp [x]; positivity
  have hx' : x ≤ 1 := by
    dsimp [x]
    rw [div_le_iff₀ (by positivity)]
    have : (k:ℝ) ≤ (n:ℝ) := by exact_mod_cast hkn
    linarith
  have hS : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx (hx'.trans_lt (by linarith [Real.pi_gt_three]))
  have hphase : ((meshSize n:ℝ))*(k:ℝ)/(2*(n:ℝ)) =
      (k:ℝ)*Real.pi + meshOffset n*x := by
    unfold meshOffset x
    field_simp [hn'.ne']
    <;> ring
  have h := sum_mesh_cos_mul_sin hn k
  change Real.sin x * _ = _ at h
  rw [hphase, Real.sin_add, Real.sin_nat_mul_pi, zero_mul, zero_add] at h
  have he := (eq_div_iff hS.ne').2 (by simpa only [mul_comm (Real.sin x)] using h)
  have hcos : |Real.cos ((k:ℝ)*Real.pi)| = 1 := by rw [Real.cos_nat_mul_pi, abs_pow]; norm_num
  rw [he, mul_div_assoc, show meshOffset n * Real.cos ((k:ℝ)*Real.pi) =
      Real.cos ((k:ℝ)*Real.pi)*meshOffset n by ring,
    ← mul_sub, abs_mul, hcos, one_mul]
  exact abs_sine_ratio_error hx hx' (abs_meshOffset_le_one hn)

end OMA.FejerMesh


namespace OMA.FejerMesh
open Filter OMA.S_mo_300569
open scoped Topology BigOperators

private noncomputable def mode (n k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (meshSize n), Real.cos ((k:ℝ)*meshPoint n i)

private noncomputable def modeError (n k : ℕ) : ℝ :=
  mode n k - meshOffset n * Real.cos ((k:ℝ)*Real.pi)

private theorem sum_dirichlet_mesh (r n : ℕ) :
    (∑ i ∈ Finset.range (meshSize n), dirichlet r (meshPoint n i)) =
      (meshSize n:ℝ) + 2*∑ k ∈ Finset.range r, mode n (k+1) := by
  unfold dirichlet mode
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Nat.cast_succ]
  rw [Finset.sum_comm]

private theorem dirichlet_error {r N n : ℕ} (hn : 0 < n) (hN : N ≤ n) (hr : r ≤ N) :
    |(∑ i ∈ Finset.range (meshSize n), dirichlet r (meshPoint n i)) -
      2*Real.pi*(n:ℝ)| ≤ 1+(N:ℝ)^2/(n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hpoint (k : ℕ) (hk : k ∈ Finset.range r) :
      |modeError n (k+1)| ≤ (N:ℝ)/(2*(n:ℝ)) := by
    have hkr := Nat.succ_le_iff.mpr (Finset.mem_range.mp hk)
    have hmode := mesh_cos_error hn (Nat.succ_pos k) (hkr.trans (hr.trans hN))
    exact hmode.trans (div_le_div_of_nonneg_right (by exact_mod_cast hkr.trans hr) (by positivity))
  have hs : |∑ k ∈ Finset.range r, modeError n (k+1)| ≤ (r:ℝ)*((N:ℝ)/(2*(n:ℝ))) := by
    calc
      _ ≤ ∑ k ∈ Finset.range r, |modeError n (k+1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range r, (N:ℝ)/(2*(n:ℝ)) := Finset.sum_le_sum hpoint
      _ = _ := by simp [nsmul_eq_mul]
  have hmode : (∑ k ∈ Finset.range r, modeError n (k+1)) =
      (∑ k ∈ Finset.range r, mode n (k+1)) -
      meshOffset n * ∑ k ∈ Finset.range r, Real.cos (((k:ℝ)+1)*Real.pi) := by
    unfold modeError
    simp_rw [Nat.cast_succ]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hdecomp : (∑ i ∈ Finset.range (meshSize n), dirichlet r (meshPoint n i)) -
      2*Real.pi*(n:ℝ) =
      meshOffset n*dirichlet r Real.pi + 2*∑ k ∈ Finset.range r, modeError n (k+1) := by
    rw [sum_dirichlet_mesh, hmode]
    unfold meshOffset dirichlet
    ring
  have hbr : |meshOffset n*dirichlet r Real.pi| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_meshOffset_le_one hn) (abs_dirichlet_pi_le_one r)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hr' : (r:ℝ) ≤ (N:ℝ) := by exact_mod_cast hr
  have hnonneg : 0 ≤ (N:ℝ)/(2*(n:ℝ)) := by positivity
  rw [hdecomp]
  calc
    _ ≤ |meshOffset n*dirichlet r Real.pi| +
        |2*(∑ k ∈ Finset.range r, modeError n (k+1))| := abs_add_le _ _
    _ ≤ 1+2*((N:ℝ)*((N:ℝ)/(2*(n:ℝ)))) := by
      rw [abs_mul (2:ℝ), abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
      exact add_le_add hbr (mul_le_mul_of_nonneg_left
        (hs.trans (mul_le_mul_of_nonneg_right hr' hnonneg)) (by norm_num))
    _ = _ := by ring

private theorem sin_half_ne_zero {t : ℝ} (ht : |t| < Real.pi) (ht₀ : t ≠ 0) :
    Real.sin (t/2) ≠ 0 := by
  rw [abs_lt] at ht
  rcases lt_or_gt_of_ne ht₀ with h | h
  · have hn : 0 < -(t/2) := by linarith
    have hpi : -(t/2) < Real.pi := by linarith [Real.pi_pos]
    have hs := (Real.sin_pos_of_pos_of_lt_pi hn hpi).ne'
    simpa only [Real.sin_neg, neg_ne_zero] using hs
  · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne'

/-- The mesh error is bounded uniformly once the mesh denominator exceeds
the largest Fourier frequency. -/
theorem mesh_error_bound {N n : ℕ} (hn : 0 < n) (hN : N ≤ n) :
    |remainder N n| ≤ (1+(N:ℝ)^2/(n:ℝ))/(n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm : 0 < ((N:ℝ)+1) := by positivity
  let errors (r : ℕ) := (∑ i ∈ Finset.range (meshSize n), dirichlet r (meshPoint n i)) -
    2*Real.pi*(n:ℝ)
  have hsum : (∑ i ∈ Finset.range (meshSize n), fejer N (meshPoint n i)) =
      (∑ r ∈ Finset.range (N+1), ∑ i ∈ Finset.range (meshSize n),
        dirichlet r (meshPoint n i))/((N:ℝ)+1) := by
    rw [← Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    apply fejer_average
    by_cases h : meshPoint n i = 0
    · exact Or.inl h
    · exact Or.inr (sin_half_ne_zero (meshPoint_abs_lt_pi hn (Finset.mem_range.mp hi)) h)
  have herr : |∑ r ∈ Finset.range (N+1), errors r| ≤ ((N:ℝ)+1)*(1+(N:ℝ)^2/(n:ℝ)) := by
    calc
      _ ≤ ∑ r ∈ Finset.range (N+1), |errors r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range (N+1), (1+(N:ℝ)^2/(n:ℝ)) := by
        apply Finset.sum_le_sum
        intro r hr
        exact dirichlet_error hn hN (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
      _ = _ := by simp [nsmul_eq_mul, Nat.cast_succ] <;> ring
  have hrew : remainder N n = -(∑ r ∈ Finset.range (N+1), errors r)/(((N:ℝ)+1)*(n:ℝ)) := by
    rw [mesh_remainder, hsum]
    unfold errors
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
    field_simp [hm.ne', hn'.ne']
    <;> ring
  rw [hrew, abs_div, abs_neg, abs_of_pos (mul_pos hm hn')]
  calc
    _ ≤ (((N:ℝ)+1)*(1+(N:ℝ)^2/(n:ℝ)))/(((N:ℝ)+1)*(n:ℝ)) :=
      div_le_div_of_nonneg_right herr (mul_nonneg hm.le hn'.le)
    _ = _ := by field_simp [hm.ne', hn'.ne']

end OMA.FejerMesh


namespace OMA.FejerMesh
open Filter OMA.S_mo_300569
open scoped Topology

theorem fejer_limit : type_of% @OMA.S_mo_300569.main := by
  intro K hK
  refine ⟨0, ?_⟩
  intro n hn
  let a := K/2
  have ha : 0 < a := by dsimp [a]; linarith
  have haK : a < K := by dsimp [a]; linarith
  have haInv : 0 < a⁻¹ := inv_pos.mpr ha
  have hlow := hn.eventually_const_le haK
  have hNat : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ N : ℕ in atTop, a⁻¹ ≤ (N:ℝ) := (tendsto_atTop.1 hNat) a⁻¹
  have hNpos : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
  let factor := a⁻¹*(1+a⁻¹)
  have hvanish : Tendsto (fun N : ℕ => factor*(N:ℝ)⁻¹) atTop (𝓝 0) := by
    have hzero := tendsto_inv_atTop_zero.comp hNat
    simpa only [Function.comp_apply, mul_zero] using (tendsto_const_nhds (x := factor)).mul hzero
  apply (tendsto_zero_iff_abs_tendsto_zero (fun N : ℕ => (N:ℝ)*remainder N (n N))).2
  change Tendsto (fun N : ℕ => |(N:ℝ)*remainder N (n N)|) atTop (𝓝 0)
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ hvanish
  filter_upwards [hlow, hlarge, hNpos] with N hh hhlarge hhpos
  have hNr : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hx := (le_div_iff₀ (sq_pos_of_pos hNr)).1 hh
  have hlarge' : 1 ≤ a*(N:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hhlarge ha.le
    rwa [mul_inv_cancel₀ ha.ne'] at h
  have hNle' : (N:ℝ) ≤ (n N:ℝ) := by
    calc
      _ = 1*(N:ℝ) := by ring
      _ ≤ (a*(N:ℝ))*(N:ℝ) := mul_le_mul_of_nonneg_right hlarge' hNr.le
      _ = a*(N:ℝ)^2 := by ring
      _ ≤ _ := hx
  have hnpos : 0 < n N := by
    have h := hNr.trans_le hNle'
    exact_mod_cast h
  have hnR : 0 < (n N:ℝ) := by exact_mod_cast hnpos
  have hnN : N ≤ n N := by exact_mod_cast hNle'
  have hb := mesh_error_bound hnpos hnN
  have hA : (N:ℝ)^2/(n N:ℝ) ≤ a⁻¹ := by
    apply (div_le_iff₀ hnR).2
    calc
      (N:ℝ)^2 = a⁻¹*(a*(N:ℝ)^2) := by field_simp [ha.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hx haInv.le
  have hB : (N:ℝ)/(n N:ℝ) ≤ a⁻¹*(N:ℝ)⁻¹ := by
    apply (div_le_iff₀ hnR).2
    calc
      (N:ℝ) = (a⁻¹*(N:ℝ)⁻¹)*(a*(N:ℝ)^2) := by
        field_simp [ha.ne', hNr.ne']
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (mul_nonneg haInv.le (inv_nonneg.mpr hNr.le))
  rw [abs_mul, abs_of_pos hNr]
  calc
    _ ≤ (N:ℝ)*((1+(N:ℝ)^2/(n N:ℝ))/(n N:ℝ)) := mul_le_mul_of_nonneg_left hb hNr.le
    _ = ((N:ℝ)/(n N:ℝ))*(1+(N:ℝ)^2/(n N:ℝ)) := by ring
    _ ≤ (a⁻¹*(N:ℝ)⁻¹)*(1+a⁻¹) := by
      apply mul_le_mul hB (add_le_add (le_refl (1:ℝ)) hA)
      · positivity
      · positivity
    _ = _ := by unfold factor; ring

end OMA.FejerMesh


theorem OMA.solution : type_of% @OMA.S_mo_300569.main := by
  exact OMA.FejerMesh.fejer_limit
