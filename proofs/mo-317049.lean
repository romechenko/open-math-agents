import OMAStatements.S_mo_317049

/-! The doubled hyperbolic half-plane gives a counterexample. A detour
at horizontal offset `s` times its height costs at most `4 * s` on the
connecting segments, and its remaining weighted length is bounded by
`2 * (s + 1) * L / s ^ 2` for endpoints at hyperbolic distance `L`. -/

open OMA.S_mo_317049 Set MeasureTheory
open scoped UpperHalfPlane ComplexConjugate MatrixGroups

namespace MO317049

noncomputable section

private def reflectedDist (z w : ℍ) : ℝ := dist (z : ℂ) (conj (w : ℂ))

private theorem coe_dist_le_reflected (z w : ℍ) : dist (z : ℂ) w ≤ reflectedDist z w := by
  have hs : dist (z : ℂ) w ^ 2 ≤ reflectedDist z w ^ 2 := by
    simp only [reflectedDist, Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    nlinarith [mul_pos z.im_pos w.im_pos]
  exact (sq_le_sq₀ dist_nonneg (by unfold reflectedDist; positivity)).1 hs

private def distanceSum (z w : ℍ) : ℝ := dist (z : ℂ) w + reflectedDist z w

private theorem reflected_le_sum (z w : ℍ) : reflectedDist z w ≤ distanceSum z w :=
  le_add_of_nonneg_left dist_nonneg

private theorem sum_le_double_reflected (z w : ℍ) : distanceSum z w ≤ 2 * reflectedDist z w := by
  unfold distanceSum
  linarith [coe_dist_le_reflected z w]

private theorem reflected_ptolemy (a b c d : ℍ) :
    reflectedDist a c * reflectedDist b d ≤
      reflectedDist a b * reflectedDist c d + reflectedDist b c * reflectedDist a d := by
  have h := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist
    (a : ℂ) (conj (b : ℂ)) (conj (c : ℂ)) (d : ℂ)
  rw [Complex.dist_conj_conj, Complex.dist_conj_comm (b : ℂ) (d : ℂ),
    Complex.dist_conj_comm (c : ℂ) (d : ℂ)] at h
  refine h.trans (add_le_add le_rfl ?_)
  exact mul_le_mul (coe_dist_le_reflected b c) (coe_dist_le_reflected a d)
    dist_nonneg (by unfold reflectedDist; positivity)

private theorem exp_distance_four_point (a b c d : ℍ) :
    Real.exp ((dist a c + dist b d) / 2) ≤
      4 * (Real.exp ((dist a b + dist c d) / 2) +
        Real.exp ((dist b c + dist a d) / 2)) := by
  have h₀ : distanceSum a c * distanceSum b d ≤
      4 * (distanceSum a b * distanceSum c d + distanceSum b c * distanceSum a d) := by
    calc
      _ ≤ (2 * reflectedDist a c) * (2 * reflectedDist b d) :=
        mul_le_mul (sum_le_double_reflected a c) (sum_le_double_reflected b d)
          (by unfold distanceSum reflectedDist; positivity)
          (by unfold reflectedDist; positivity)
      _ = 4 * (reflectedDist a c * reflectedDist b d) := by ring
      _ ≤ 4 * (reflectedDist a b * reflectedDist c d + reflectedDist b c * reflectedDist a d) :=
        mul_le_mul_of_nonneg_left (reflected_ptolemy a b c d) (by norm_num)
      _ ≤ _ := by
        gcongr <;> first | exact reflected_le_sum _ _ | (simp only [distanceSum, reflectedDist]; positivity)
  have he (z w : ℍ) : distanceSum z w =
      Real.exp (dist z w / 2) * (2 * Real.sqrt z.im * Real.sqrt w.im) := by
    rw [UpperHalfPlane.exp_half_dist, Real.sqrt_mul z.im_pos.le, mul_assoc 2,
      div_mul_cancel₀ _ (by positivity)]
    rfl
  simp only [he] at h₀
  simp only [add_div, Real.exp_add]
  have hpos : 0 < 4 * Real.sqrt a.im * Real.sqrt b.im * Real.sqrt c.im * Real.sqrt d.im :=
    by positivity
  apply (mul_le_mul_iff_of_pos_right hpos).1
  linear_combination h₀

private theorem distance_four_point (a b c d : ℍ) :
    dist a c + dist b d ≤ max (dist a b + dist c d) (dist b c + dist a d) + 2 * Real.log 8 := by
  let m := max (dist a b + dist c d) (dist b c + dist a d)
  have hab : Real.exp ((dist a b + dist c d) / 2) ≤ Real.exp (m / 2) :=
    Real.exp_le_exp.mpr (by dsimp [m]; gcongr; exact le_max_left _ _)
  have had : Real.exp ((dist b c + dist a d) / 2) ≤ Real.exp (m / 2) :=
    Real.exp_le_exp.mpr (by dsimp [m]; gcongr; exact le_max_right _ _)
  have h := exp_distance_four_point a b c d
  have hm : Real.exp ((dist a c + dist b d) / 2) ≤ Real.exp (m / 2 + Real.log 8) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 8)]
    linarith
  have hreal := Real.exp_le_exp.mp hm
  change dist a c + dist b d ≤ m + 2 * Real.log 8
  linarith

/-- The hyperbolic plane with distances doubled. -/
private def ScaledPlane := ULift ℍ

private instance : MetricSpace ScaledPlane where
  dist a b := 2 * dist a.down b.down
  dist_self a := by simp
  dist_comm a b := by rw [dist_comm a.down b.down]
  dist_triangle a b c := by linarith [dist_triangle a.down b.down c.down]
  eq_of_dist_eq_zero h := ULift.ext _ _ (dist_eq_zero.mp (by linarith))

private theorem scaled_dist (a b : ScaledPlane) : dist a b = 2 * dist a.down b.down := rfl

theorem scaled_hyperbolic : IsGromovHyperbolic ScaledPlane := by
  refine ⟨2 * Real.log 8, by positivity, ?_⟩
  intro o x y z
  have h := distance_four_point x.down y.down z.down o.down
  simp only [gromovProduct, scaled_dist]
  rw [dist_comm x.down o.down, dist_comm y.down o.down, dist_comm z.down o.down] at h
  rcases le_total (dist x.down y.down + dist o.down z.down)
      (dist y.down z.down + dist o.down x.down) with hle | hle
  · rw [max_eq_right hle] at h
    have hmin := min_le_right ((2 * dist o.down x.down + 2 * dist o.down y.down -
      2 * dist x.down y.down) / 2) ((2 * dist o.down y.down + 2 * dist o.down z.down -
      2 * dist y.down z.down) / 2)
    linarith
  · rw [max_eq_left hle] at h
    have hmin := min_le_left ((2 * dist o.down x.down + 2 * dist o.down y.down -
      2 * dist x.down y.down) / 2) ((2 * dist o.down y.down + 2 * dist o.down z.down -
      2 * dist y.down z.down) / 2)
    linarith

private theorem vertical_segment {a b : ℍ} (h : a.re = b.re) :
    ∃ p : ℝ → ℍ, p 0 = a ∧ p (dist a b) = b ∧
      ∀ s t : ℝ, dist (p s) (p t) = |s - t| := by
  let v := Real.log b.im - Real.log a.im
  let k : ℝ := if 0 ≤ v then 1 else -1
  have hlen : dist a b = |v| := by
    rw [UpperHalfPlane.dist_of_re_eq h, Real.dist_eq, abs_sub_comm]
  have hk : |k| = 1 := by dsimp [k]; split <;> norm_num
  have hkv : k * dist a b = v := by
    rw [hlen]
    dsimp [k]
    split_ifs with hv
    · simp [abs_of_nonneg hv]
    · simp [abs_of_neg (lt_of_not_ge hv)]
  let ell (t : ℝ) : ℍ := UpperHalfPlane.mk ⟨a.re, Real.exp t⟩ (Real.exp_pos t)
  refine ⟨fun t => ell (Real.log a.im + k * t), ?_, ?_, ?_⟩
  · apply UpperHalfPlane.ext_re_im
    · rfl
    · change Real.exp (Real.log a.im + k * 0) = a.im
      simp [Real.exp_log a.im_pos]
  · apply UpperHalfPlane.ext_re_im
    · exact h
    · change Real.exp (Real.log a.im + k * dist a b) = b.im
      rw [hkv, show Real.log a.im + v = Real.log b.im by dsimp [v]; ring, Real.exp_log b.im_pos]
  · intro s t
    rw [(UpperHalfPlane.isometry_vertical_line a.re).dist_eq, Real.dist_eq]
    rw [show Real.log a.im + k * s - (Real.log a.im + k * t) = k * (s - t) by ring,
      abs_mul, hk, one_mul]

private def inversion : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ModularGroup.S

private theorem inversion_action (z : ℍ) : inversion • z = ModularGroup.S • z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply inversion,
    UpperHalfPlane.coe_specialLinearGroup_apply ModularGroup.S]
  simp [inversion, Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply]

private theorem circle_to_vertical {m r : ℝ} (hr : 0 < r) (z : ℍ)
    (hz : (z.re - m) ^ 2 + z.im ^ 2 = r ^ 2) :
    (inversion • ((-(m + r)) +ᵥ z)).re = 1 / (2 * r) := by
  have hleft : -(m + r) + z.re < 0 := by
    by_contra! hv
    have hg : r ≤ z.re - m := by linarith
    have hsq := (sq_le_sq₀ hr.le (hr.le.trans hg)).2 hg
    nlinarith [sq_pos_of_pos z.im_pos]
  rw [inversion_action, UpperHalfPlane.modular_S_smul]
  change ((-(↑((-(m + r)) +ᵥ z) : ℂ))⁻¹).re = _
  rw [Complex.inv_re, Complex.normSq_neg]
  simp only [Complex.neg_re, Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
    UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im]
  have hden : (-(m + r) + z.re) * (-(m + r) + z.re) + z.im * z.im =
      2 * r * -(-(m + r) + z.re) := by nlinarith only [hz]
  rw [hden]
  field_simp [hr.ne', hleft.ne]
  exact div_self hleft.ne

private theorem upper_segment (a b : ℍ) :
    ∃ p : ℝ → ℍ, p 0 = a ∧ p (dist a b) = b ∧
      ∀ s t : ℝ, dist (p s) (p t) = |s - t| := by
  by_cases hab : a.re = b.re
  · exact vertical_segment hab
  let m := (a.re ^ 2 + a.im ^ 2 - b.re ^ 2 - b.im ^ 2) / (2 * (a.re - b.re))
  let r := Real.sqrt ((a.re - m) ^ 2 + a.im ^ 2)
  have hr : 0 < r := by dsimp [r]; positivity
  have h₁ : (a.re - m) ^ 2 + a.im ^ 2 = r ^ 2 :=
    (Real.sq_sqrt (by positivity)).symm
  have hc : 2 * (a.re - b.re) * m = (a.re ^ 2 + a.im ^ 2 - b.re ^ 2 - b.im ^ 2) := by
    dsimp [m]
    field_simp [sub_ne_zero.mpr hab]
  have h₂ : (b.re - m) ^ 2 + b.im ^ 2 = r ^ 2 := by nlinarith only [h₁, hc]
  let f (z : ℍ) := inversion • ((-(m + r)) +ᵥ z)
  let g (z : ℍ) := (m + r) +ᵥ (inversion⁻¹ • z)
  have hf : Isometry f :=
    (isometry_smul ℍ inversion).comp (UpperHalfPlane.isometry_real_vadd (-(m + r)))
  have hg : Isometry g :=
    (UpperHalfPlane.isometry_real_vadd (m + r)).comp (isometry_smul ℍ inversion⁻¹)
  have hgf (z : ℍ) : g (f z) = z := by simp [g, f, vadd_vadd]
  obtain ⟨p, hp₀, hp₁, hp⟩ := vertical_segment
    ((circle_to_vertical hr a h₁).trans (circle_to_vertical hr b h₂).symm)
  refine ⟨g ∘ p, ?_, ?_, ?_⟩
  · change g (p 0) = a
    rw [hp₀, hgf]
  · change g (p (dist a b)) = b
    rw [← hf.dist_eq a b, hp₁, hgf]
  · intro s t
    simpa only [Function.comp_apply, hg.dist_eq] using hp s t

theorem scaled_geodesic : IsGeodesic ScaledPlane := by
  intro a b
  obtain ⟨p, h₀, h₁, hp⟩ := upper_segment a.down b.down
  refine ⟨fun t => ULift.up (p (t / 2)), ?_, ?_, ?_⟩
  · apply ULift.ext
    simpa using h₀
  · apply ULift.ext
    change p (2 * dist a.down b.down / 2) = b.down
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    exact h₁
  · intro s _ t _
    change 2 * dist (p (s / 2)) (p (t / 2)) = |s - t|
    rw [hp, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring

private def ray (s t : ℝ) : ℍ := ⟨⟨s * Real.exp t, Real.exp t⟩, Real.exp_pos t⟩

private theorem ray_im (s t : ℝ) : (ray s t).im = Real.exp t := rfl

private theorem vertical_ray_dist (t u : ℝ) : dist (ray 0 t) (ray 0 u) = |t - u| := by
  rw [UpperHalfPlane.dist_of_re_eq (by simp [ray, UpperHalfPlane.re]), Real.dist_eq]
  simp [ray_im]

private theorem sinh_scale_le {k t : ℝ} (hk : 1 ≤ k) (ht : 0 ≤ t) :
    k * Real.sinh t ≤ Real.sinh (k * t) := by
  have hderiv (x : ℝ) : HasDerivAt (fun u => Real.sinh (k * u) - k * Real.sinh u)
      (k * Real.cosh (k * x) - k * Real.cosh x) x := by
    convert ((Real.hasDerivAt_sinh (k * x)).comp x
      ((hasDerivAt_id x).const_mul k)).sub ((Real.hasDerivAt_sinh x).const_mul k) using 1 <;>
      first | rfl | ring
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hx' : 0 ≤ x := interior_subset hx
      have hkx : x ≤ k * x := le_mul_of_one_le_left hx' hk
      have hcosh : Real.cosh x ≤ Real.cosh (k * x) := by
        rw [Real.cosh_le_cosh, abs_of_nonneg hx', abs_of_nonneg (hx'.trans hkx)]
        exact hkx
      rw [(hderiv x).deriv]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hcosh (by linarith)))
  simpa using hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht

private theorem ray_speed {s : ℝ} (hs : 0 ≤ s) (t u : ℝ) :
    dist (ray s t) (ray s u) ≤ (s + 1) * |t - u| := by
  have hc : dist (ray s t : ℂ) (ray s u : ℂ) ≤
      (s + 1) * dist (ray 0 t : ℂ) (ray 0 u : ℂ) := by
    rw [Complex.dist_eq, Complex.dist_of_re_eq (by simp [ray]), Real.dist_eq]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_eq ?_
    change |s * Real.exp t - s * Real.exp u| + |Real.exp t - Real.exp u| =
      (s + 1) * |Real.exp t - Real.exp u|
    rw [← mul_sub, abs_mul, abs_of_nonneg hs]
    ring
  apply UpperHalfPlane.dist_le_iff_le_sinh.mpr
  calc
    _ ≤ (s + 1) * (dist (ray 0 t : ℂ) (ray 0 u : ℂ) /
        (2 * Real.sqrt ((ray 0 t).im * (ray 0 u).im))) := by
      simp only [ray_im, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hc (by positivity)
    _ = (s + 1) * Real.sinh (|t - u| / 2) := by
      rw [← UpperHalfPlane.sinh_half_dist, vertical_ray_dist]
    _ ≤ _ := by rw [mul_div_assoc]; exact sinh_scale_le (by linarith) (by positivity)

private theorem ray_to_vertical_lower {s : ℝ} (hs : 0 < s) (t u : ℝ) :
    2 * Real.log s + t - u ≤ dist (ray s t) (ray 0 u) := by
  have h₁ : s * Real.exp t ≤ dist (ray s t : ℂ) (ray 0 u : ℂ) := by
    rw [Complex.dist_eq]
    simpa [ray] using Complex.re_le_norm ((ray s t : ℂ) - (ray 0 u : ℂ))
  have h₂ : s * Real.exp t ≤ dist (ray s t : ℂ) (conj (ray 0 u : ℂ)) := by
    rw [Complex.dist_eq]
    simpa [ray] using Complex.re_le_norm ((ray s t : ℂ) - conj (ray 0 u : ℂ))
  have hr : Real.sqrt (Real.exp t * Real.exp u) = Real.exp ((t + u) / 2) := by
    rw [← Real.exp_add]
    convert Real.sqrt_sq (Real.exp_pos ((t + u) / 2)).le using 2
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mp
  apply Real.exp_le_exp.mp
  rw [UpperHalfPlane.exp_half_dist, ray_im, ray_im, hr,
    show (2 * Real.log s + t - u) / 2 = Real.log s + (t - u) / 2 by ring,
    Real.exp_add, Real.exp_log hs, le_div_iff₀ (by positivity)]
  calc
    s * Real.exp ((t - u) / 2) * (2 * Real.exp ((t + u) / 2)) =
        2 * s * (Real.exp ((t - u) / 2) * Real.exp ((t + u) / 2)) := by ring
    _ = 2 * s * Real.exp t := by rw [← Real.exp_add, show (t - u) / 2 + (t + u) / 2 = t by ring]
    _ ≤ _ := by linarith

private def scaledRay (s t : ℝ) : ScaledPlane := ULift.up (ray s t)

theorem ray_weight_bound {s : ℝ} (hs : 0 < s) {L t : ℝ} (hL : 0 ≤ L) (ht : t ≤ L) :
    Real.exp (-gromovProduct (scaledRay s t) (scaledRay 0 0) (scaledRay 0 L)) ≤ 1 / s ^ 2 := by
  have hnear := ray_to_vertical_lower hs t 0
  have hfar : L - t ≤ dist (ray s t) (ray 0 L) := by
    have hv := UpperHalfPlane.dist_log_im_le (ray s t) (ray 0 L)
    rwa [ray_im, ray_im, Real.log_exp, Real.log_exp, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr ht)] at hv
  have hline : dist (ray 0 0) (ray 0 L) = L := by
    rw [vertical_ray_dist, abs_sub_comm, sub_zero, abs_of_nonneg hL]
  have hgp : 2 * Real.log s ≤ gromovProduct (scaledRay s t) (scaledRay 0 0) (scaledRay 0 L) := by
    unfold gromovProduct scaledRay
    change 2 * Real.log s ≤
      (2 * dist (ray s t) (ray 0 0) + 2 * dist (ray s t) (ray 0 L) -
      2 * dist (ray 0 0) (ray 0 L)) / 2
    rw [hline]
    linarith
  calc
    _ ≤ Real.exp (-(2 * Real.log s)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hs, pow_two, one_div]

private theorem scaled_horizontal_speed (p q t : ℝ) :
    dist (scaledRay p t) (scaledRay q t) ≤ 2 * |p - q| := by
  have h := UpperHalfPlane.dist_le_dist_coe_div_sqrt (ray p t) (ray q t)
  rw [Complex.dist_of_im_eq (z := (ray p t : ℂ)) (w := (ray q t : ℂ)) rfl,
    Real.dist_eq, ray_im, ray_im] at h
  change dist (ray p t) (ray q t) ≤ |p * Real.exp t - q * Real.exp t| /
    Real.sqrt (Real.exp t * Real.exp t) at h
  rw [← sub_mul, abs_mul, abs_of_pos (Real.exp_pos t), Real.sqrt_mul_self (Real.exp_pos t).le,
    mul_div_cancel_right₀ _ (Real.exp_ne_zero t)] at h
  change 2 * dist (ray p t) (ray q t) ≤ 2 * |p - q|
  linarith

private theorem concatenate {X : Type*} [MetricSpace X] {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) {f g : ℝ → X}
    (hf : LipschitzOnWith 1 f (Icc a b)) (hg : LipschitzOnWith 1 g (Icc b c))
    (hjoin : f b = g b) : LipschitzOnWith 1 (fun s => if s ≤ b then f s else g s) (Icc a c) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  change dist (if s ≤ b then f s else g s) (if t ≤ b then f t else g t) ≤ 1 * dist s t
  wlog hst : s ≤ t generalizing s t with H
  · rw [dist_comm, dist_comm s t]
    exact H t ht s hs (le_of_not_ge hst)
  by_cases ht' : t ≤ b
  · have hs' := hst.trans ht'
    simp only [if_pos ht', if_pos hs']
    exact hf.dist_le_mul _ ⟨hs.1, hs'⟩ _ ⟨ht.1, ht'⟩
  · by_cases hs' : s ≤ b
    · simp only [if_pos hs', if_neg ht']
      have htb : b ≤ t := (lt_of_not_ge ht').le
      have h₁ := hf.dist_le_mul s ⟨hs.1, hs'⟩ b ⟨hab, le_rfl⟩
      have h₂ := hg.dist_le_mul b ⟨le_rfl, hbc⟩ t ⟨htb, ht.2⟩
      rw [hjoin] at h₁
      have htriangle := dist_triangle (f s) (g b) (g t)
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs'),
        abs_of_nonpos (sub_nonpos.mpr htb), abs_of_nonpos (sub_nonpos.mpr hst)] at h₁ h₂ ⊢
      linarith
    · simp only [if_neg hs', if_neg ht']
      exact hg.dist_le_mul _ ⟨(lt_of_not_ge hs').le, hs.2⟩ _ ⟨(lt_of_not_ge ht').le, ht.2⟩

private theorem upper_integral {f : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (h : ∀ t ∈ Ioo a b, f t ≤ K) :
    (∫ t in a..b, f t) ≤ (b - a) * K := by
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using
    intervalIntegral.integral_mono_on_of_le_Ioo hab (hf.intervalIntegrable_of_Icc (μ := volume) hab)
      (intervalIntegrable_const (μ := volume) (c := K)) h

theorem detour_bound {s L : ℝ} (hs : 0 < s) (hL : 0 ≤ L) :
    weightedPathInf (scaledRay 0 0) (scaledRay 0 L) ≤ 4 * s + (2 * (s + 1) * L) / s ^ 2 := by
  let x := scaledRay 0 0
  let y := scaledRay 0 L
  let K := 2 * (s + 1)
  let t₁ := 2 * s
  let t₂ := t₁ + K * L
  let T := t₂ + 2 * s
  have hK : 0 < K := by dsimp [K]; positivity
  have ht₁ : 0 ≤ t₁ := by dsimp [t₁]; positivity
  have ht₂ : t₁ ≤ t₂ := by dsimp [t₂]; linarith [mul_nonneg hK.le hL]
  have hT : t₂ ≤ T := by dsimp [T]; linarith
  let f (t : ℝ) := scaledRay (t / 2) 0
  let g (t : ℝ) := scaledRay s ((t - t₁) / K)
  let h (t : ℝ) := scaledRay ((T - t) / 2) L
  let q (t : ℝ) := if t ≤ t₁ then f t else g t
  let p (t : ℝ) := if t ≤ t₂ then q t else h t
  have hfg : f t₁ = g t₁ := by simp [f, g, t₁, mul_div_cancel_left₀]
  have hgh : g t₂ = h t₂ := by
    dsimp [g, h, T, t₂]
    rw [add_sub_cancel_left, add_sub_cancel_left, mul_div_cancel_left₀ _ hK.ne',
      mul_div_cancel_left₀ _ two_ne_zero]
  have hq₂ : q t₂ = h t₂ := by
    dsimp only [q]
    split_ifs with hle
    · have he : t₂ = t₁ := le_antisymm hle ht₂
      exact (congrArg f he).trans (hfg.trans ((congrArg g he).symm.trans hgh))
    · exact hgh
  have hf : LipschitzOnWith 1 f (Icc 0 t₁) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u _ v _
    have hv := scaled_horizontal_speed (u / 2) (v / 2) 0
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      ← mul_div_assoc, mul_div_cancel_left₀ _ two_ne_zero] at hv
    simpa [f, Real.dist_eq] using hv
  have hg : LipschitzOnWith 1 g (Icc t₁ t₂) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u _ v _
    change 2 * dist (ray s ((u - t₁) / K)) (ray s ((v - t₁) / K)) ≤ 1 * |u - v|
    calc
      _ ≤ 2 * ((s + 1) * |(u - t₁) / K - (v - t₁) / K|) := by gcongr; exact ray_speed hs.le _ _
      _ = _ := by
        rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hK]
        dsimp [K] at hK ⊢
        field_simp [hK.ne']
  have hh : LipschitzOnWith 1 h (Icc t₂ T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u _ v _
    have hv := scaled_horizontal_speed ((T - u) / 2) ((T - v) / 2) L
    rw [← sub_div, show T - u - (T - v) = v - u by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), ← mul_div_assoc,
      mul_div_cancel_left₀ _ two_ne_zero, abs_sub_comm] at hv
    simpa [h, Real.dist_eq] using hv
  have hp : LipschitzOnWith 1 p (Icc 0 T) :=
    concatenate (ht₁.trans ht₂) hT (concatenate ht₁ ht₂ hf hg hfg) hh hq₂
  have hp₀ : p 0 = x := by simp [p, q, f, x, ht₁, ht₁.trans ht₂]
  have hpT : p T = y := by
    have hlt : t₂ < T := by dsimp [T]; linarith
    simp [p, y, h, if_neg (not_le.mpr hlt)]
  let integrand (t : ℝ) := Real.exp (-gromovProduct (p t) x y)
  have hcont : ContinuousOn integrand (Icc 0 T) := by
    have hc : Continuous fun z : ScaledPlane => Real.exp (-gromovProduct z x y) := by
      unfold gromovProduct
      fun_prop
    exact hc.comp_continuousOn hp.continuousOn
  have hcont₁ := hcont.mono (Icc_subset_Icc le_rfl (ht₂.trans hT))
  have hcont₂ := hcont.mono (Icc_subset_Icc ht₁ hT)
  have hcont₃ := hcont.mono (Icc_subset_Icc (ht₁.trans ht₂) le_rfl)
  have hi₁ := hcont₁.intervalIntegrable_of_Icc (μ := volume) ht₁
  have hi₂ := hcont₂.intervalIntegrable_of_Icc (μ := volume) ht₂
  have hi₃ := hcont₃.intervalIntegrable_of_Icc (μ := volume) hT
  have hone (t : ℝ) : integrand t ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have ht := dist_triangle_left x y (p t)
    unfold gromovProduct
    linarith
  have hmiddle (t : ℝ) (ht : t ∈ Ioo t₁ t₂) : integrand t ≤ 1 / s ^ 2 := by
    have ht' : (t - t₁) / K ≤ L := (div_le_iff₀ hK).2 (by dsimp [t₂] at ht; nlinarith [ht.2])
    have hp' : p t = g t := by simp [p, q, ht.2.le, not_le.mpr ht.1]
    simpa only [integrand, hp', x, y, g] using ray_weight_bound hs hL ht'
  have hsum : (∫ t in 0..T, integrand t) ≤ 4 * s + (2 * (s + 1) * L) / s ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi₁.trans hi₂) hi₃,
      ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
    have h₁ := upper_integral ht₁ hcont₁ fun t _ => hone t
    have h₂ := upper_integral ht₂ hcont₂ hmiddle
    have h₃ := upper_integral hT hcont₃ fun t _ => hone t
    refine (add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_
    dsimp [T, t₂, t₁, K]
    ring
  refine le_trans (csInf_le ?_ ⟨T, p, ht₁.trans (ht₂.trans hT), hp₀, hpT, hp, rfl⟩) hsum
  refine ⟨0, ?_⟩
  rintro _ ⟨duration, path, hduration, _, _, _, rfl⟩
  exact intervalIntegral.integral_nonneg_of_forall hduration fun _ => (Real.exp_pos _).le

theorem no_linear_lower_bound : type_of% @OMA.S_mo_317049.main := by
  intro h
  obtain ⟨A, B, hA, hB, hlower⟩ := h ScaledPlane scaled_geodesic scaled_hyperbolic
  let s := 1 + 4 / A
  have hs₁ : 1 ≤ s := by dsimp [s]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hA.le]
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one hs₁
  have hAs : A * s = A + 4 := by dsimp [s]; field_simp [hA.ne']
  have hcoef : (2 * (s + 1)) / s ^ 2 ≤ A := by
    apply (div_le_iff₀ (sq_pos_of_pos hs)).2
    have hm := mul_le_mul_of_nonneg_right (show 4 ≤ A * s by linarith) hs.le
    calc
      2 * (s + 1) ≤ 4 * s := by linarith
      _ ≤ (A * s) * s := hm
      _ = _ := by ring
  let L := (4 * s + B + 1) / A
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hAL : A * L = 4 * s + B + 1 := by dsimp [L]; field_simp [hA.ne']
  have hd : dist (scaledRay 0 0) (scaledRay 0 L) = 2 * L := by
    change 2 * dist (ray 0 0) (ray 0 L) = 2 * L
    rw [vertical_ray_dist, abs_sub_comm, sub_zero, abs_of_nonneg hL]
  have hlo := hlower (scaledRay 0 0) (scaledRay 0 L)
  rw [hd] at hlo
  have hhi := detour_bound hs hL
  have hm : (2 * (s + 1) * L) / s ^ 2 ≤ A * L := by
    calc
      _ = (2 * (s + 1) / s ^ 2) * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hL
  linarith

end

end MO317049

theorem OMA.solution : type_of% @OMA.S_mo_317049.main := MO317049.no_linear_lower_bound
