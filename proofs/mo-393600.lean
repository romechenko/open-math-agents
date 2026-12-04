import OMAStatements.S_mo_393600

/-!
# Coordinate characterization for the Archimedean spiral

The forward implication follows by induction on the constructed points and
curves. Ordinary intersections reduce to linear or quadratic equations.
The spiral intersections use the specified scalar equations, and the radius
recovers the parameter needed for the tangent construction.

For the converse, two compass circles translate a vector and allow a
right-angle rotation. The constructible coordinates on the initial axis
then form a real subfield. The usual line and circle constructions give
multiplication, inversion, and square roots. Intersecting with the spiral
gives both kinds of scalar roots and, with a circle about the origin, sine
and cosine. The spiral also meets the initial axis at distance pi from
the origin.
-/


namespace OMA.MO393600

open OMA.S_mo_393600

theorem xAxis_mem_iff (p : Point) : p ∈ lineThrough (0, 0) (1, 0) ↔ p.2 = 0 := by
  constructor
  · rintro ⟨t, _, hy⟩
    simpa using hy
  · intro hy
    exact ⟨p.1, by simp, by simpa using hy⟩

theorem xAxis_ne_spiral : lineThrough (0, 0) (1, 0) ≠ spiral := by
  intro h
  have hspiral : spiralPoint (Real.pi / 2) ∈ spiral :=
    ⟨Real.pi / 2, by positivity, rfl⟩
  rw [← h, xAxis_mem_iff] at hspiral
  exact (show Real.pi / 2 ≠ 0 by positivity) (by simpa [spiralPoint] using hspiral)

theorem pi_constructible : IsConstructibleLength Real.pi := by
  have hpi : spiralPoint Real.pi = (-Real.pi, 0) := by simp [spiralPoint]
  have hknown : KnownPoint (-Real.pi, 0) := by
    apply KnownPoint.intersection
      (KnownCurve.line KnownPoint.origin KnownPoint.unit (by simp))
      KnownCurve.archimedean xAxis_ne_spiral
    · exact (xAxis_mem_iff _).mpr rfl
    · exact ⟨Real.pi, Real.pi_pos.le, hpi.symm⟩
  refine ⟨(0, 0), (-Real.pi, 0), KnownPoint.origin, hknown, ?_⟩
  simp [squaredDistance]

end OMA.MO393600

namespace OMA.MO393600

open OMA.S_mo_393600

/-- The real root of a quadratic with nonzero leading coefficient is in any
field containing the coefficients and closed under nonnegative square roots. -/
theorem quadratic_root_mem (K : Subfield ℝ) (hK : IsClosedUnderSpiral K)
    {a b c t : ℝ} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (ha₀ : a ≠ 0)
    (h : a * t ^ 2 + b * t + c = 0) : t ∈ K := by
  have hD : (2 * a * t + b) ^ 2 = b ^ 2 - 4 * a * c := by
    linear_combination 4 * a * h
  have hD₀ : 0 ≤ b ^ 2 - 4 * a * c := hD ▸ sq_nonneg (2 * a * t + b)
  have hDmem : b ^ 2 - 4 * a * c ∈ K :=
    K.sub_mem (K.pow_mem hb _) (K.mul_mem (K.mul_mem (ofNat_mem K 4) ha) hc)
  have hroot := hK.1 _ hDmem hD₀
  rw [← hD, Real.sqrt_sq_eq_abs] at hroot
  have hlin : 2 * a * t + b ∈ K := by
    by_cases hs : 0 ≤ 2 * a * t + b
    · rwa [abs_of_nonneg hs] at hroot
    · rw [abs_of_neg (lt_of_not_ge hs)] at hroot
      simpa only [neg_neg] using K.neg_mem hroot
  have hz : (2 : ℝ) * a ≠ 0 := mul_ne_zero (by norm_num) ha₀
  have heq : (2 * a * t + b - b) / (2 * a) = t := by
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hz]
  rw [← heq]
  exact K.div_mem (K.sub_mem hlin hb) (K.mul_mem (ofNat_mem K 2) ha)

/-- Parameterizing a nonconstant line turns its intersection with a circle
into one scalar quadratic. -/
theorem circle_parameter_mem (K : Subfield ℝ) (hK : IsClosedUnderSpiral K)
    {p q d : Point} {r₂ t : ℝ}
    (hp₁ : p.1 ∈ K) (hp₂ : p.2 ∈ K) (hq₁ : q.1 ∈ K) (hq₂ : q.2 ∈ K)
    (hd₁ : d.1 ∈ K) (hd₂ : d.2 ∈ K) (hr₂ : r₂ ∈ K)
    (hd₀ : d.1 ≠ 0 ∨ d.2 ≠ 0)
    (ht : squaredDistance q (p.1 + t * d.1, p.2 + t * d.2) = r₂) : t ∈ K := by
  let u := p.1 - q.1
  let v := p.2 - q.2
  let a := d.1 ^ 2 + d.2 ^ 2
  let b := 2 * (u * d.1 + v * d.2)
  let c := u ^ 2 + v ^ 2 - r₂
  have hu : u ∈ K := K.sub_mem hp₁ hq₁
  have hv : v ∈ K := K.sub_mem hp₂ hq₂
  have ha : a ∈ K := K.add_mem (K.pow_mem hd₁ _) (K.pow_mem hd₂ _)
  have hb : b ∈ K := K.mul_mem (ofNat_mem K 2) (K.add_mem (K.mul_mem hu hd₁) (K.mul_mem hv hd₂))
  have hc : c ∈ K := K.sub_mem (K.add_mem (K.pow_mem hu _) (K.pow_mem hv _)) hr₂
  have ha₀ : a ≠ 0 := by
    refine ne_of_gt ?_
    rcases hd₀ with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  have hq : a * t ^ 2 + b * t + c = 0 := by
    unfold a b c u v
    have he : (q.1 - (p.1 + t * d.1)) ^ 2 + (q.2 - (p.2 + t * d.2)) ^ 2 = r₂ := ht
    linear_combination he
  exact quadratic_root_mem K hK ha hb hc ha₀ hq

/-- On the nonnegative parameter branch the parameter is the radius. -/
theorem spiral_parameter_mem (K : Subfield ℝ) (hK : IsClosedUnderSpiral K) {t : ℝ} (ht : 0 ≤ t)
    (hx : (spiralPoint t).1 ∈ K) (hy : (spiralPoint t).2 ∈ K) : t ∈ K := by
  have hsum : (spiralPoint t).1 ^ 2 + (spiralPoint t).2 ^ 2 = t ^ 2 := by
    unfold spiralPoint
    linear_combination t ^ 2 * Real.sin_sq_add_cos_sq t
  have ht₂ : t ^ 2 ∈ K := hsum ▸ K.add_mem (K.pow_mem hx 2) (K.pow_mem hy 2)
  have hs := hK.1 _ ht₂ (sq_nonneg t)
  simpa only [Real.sqrt_sq ht] using hs

end OMA.MO393600

namespace OMA.MO393600

open OMA.S_mo_393600

def InField (K : Subfield ℝ) (p : Point) : Prop := p.1 ∈ K ∧ p.2 ∈ K

def normalLine (a b c : ℝ) : Set Point := {z | a * z.1 + b * z.2 = c}

def parametricLine (p d : Point) : Set Point :=
  {z | ∃ t : ℝ, z.1 = p.1 + t * d.1 ∧ z.2 = p.2 + t * d.2}

theorem parametricLine_eq_normal (p d : Point) (hd : d.1 ≠ 0 ∨ d.2 ≠ 0) :
    parametricLine p d = normalLine d.2 (-d.1) (d.2 * p.1 - d.1 * p.2) := by
  ext z
  constructor
  · rintro ⟨t, hx, hy⟩
    change d.2 * z.1 + (-d.1) * z.2 = _
    rw [hx, hy]
    ring
  · intro h
    change d.2 * z.1 + (-d.1) * z.2 = _ at h
    rcases hd with hh | hh
    · let t := (z.1 - p.1) / d.1
      have ht : t * d.1 = z.1 - p.1 := div_mul_cancel₀ _ hh
      refine ⟨t, by linarith, ?_⟩
      apply mul_left_cancel₀ hh
      linear_combination -h - d.2 * ht
    · let t := (z.2 - p.2) / d.2
      have ht : t * d.2 = z.2 - p.2 := div_mul_cancel₀ _ hh
      refine ⟨t, ?_, by linarith⟩
      apply mul_left_cancel₀ hh
      linear_combination h - d.1 * ht

theorem lineThrough_eq_normal {p q : Point} (h : p ≠ q) :
    lineThrough p q = normalLine (q.2 - p.2) (-(q.1 - p.1))
      ((q.2 - p.2) * p.1 - (q.1 - p.1) * p.2) := by
  have hd : q.1 - p.1 ≠ 0 ∨ q.2 - p.2 ≠ 0 := by
    by_contra! he
    exact h (Prod.ext (sub_eq_zero.mp he.1).symm (sub_eq_zero.mp he.2).symm)
  exact parametricLine_eq_normal p (q.1 - p.1, q.2 - p.2) hd

theorem normalLine_eq_parametric (K : Subfield ℝ) {a b c : ℝ}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hn : a ≠ 0 ∨ b ≠ 0) :
    ∃ p d : Point, InField K p ∧ InField K d ∧ (d.1 ≠ 0 ∨ d.2 ≠ 0) ∧
      normalLine a b c = parametricLine p d := by
  let d : Point := (-b, a)
  have hd : InField K d := ⟨K.neg_mem hb, ha⟩
  have hd₀ : d.1 ≠ 0 ∨ d.2 ≠ 0 := hn.elim Or.inr fun h => Or.inl (neg_ne_zero.mpr h)
  rcases hn with h | h
  · let p : Point := (c / a, 0)
    refine ⟨p, d, ⟨K.div_mem hc ha, K.zero_mem⟩, hd, hd₀, ?_⟩
    rw [parametricLine_eq_normal p d hd₀]
    change normalLine a b c = normalLine a (- -b) (a * (c / a) - (-b) * 0)
    rw [neg_neg, mul_zero, sub_zero, mul_div_cancel₀ _ h]
  · let p : Point := (0, c / b)
    refine ⟨p, d, ⟨K.zero_mem, K.div_mem hc hb⟩, hd, hd₀, ?_⟩
    rw [parametricLine_eq_normal p d hd₀]
    change normalLine a b c = normalLine a (- -b) (a * 0 - (-b) * (c / b))
    rw [neg_neg, mul_zero, neg_mul, zero_sub, neg_neg, mul_div_cancel₀ _ h]

theorem normalLines_det_ne {a b c a' b' c' : ℝ} {z : Point}
    (hn : a ≠ 0 ∨ b ≠ 0) (hn' : a' ≠ 0 ∨ b' ≠ 0)
    (hne : normalLine a b c ≠ normalLine a' b' c')
    (hz : z ∈ normalLine a b c) (hz' : z ∈ normalLine a' b' c') :
    a * b' - a' * b ≠ 0 := by
  intro hdet
  change a * z.1 + b * z.2 = c at hz
  change a' * z.1 + b' * z.2 = c' at hz'
  apply hne
  rcases hn with ha | hb
  · have ha' : a' ≠ 0 := by
      intro h
      have hzero : b' = 0 := (mul_eq_zero.mp (show a * b' = 0 by simpa [h] using hdet)).resolve_left ha
      exact hn'.elim (fun hx => hx h) (fun hy => hy hzero)
    have hc : a * c' = a' * c := by
      linear_combination z.2 * hdet - a * hz' + a' * hz
    ext p
    change a * p.1 + b * p.2 = c ↔ a' * p.1 + b' * p.2 = c'
    constructor
    · intro hp
      apply mul_left_cancel₀ ha
      linear_combination p.2 * hdet + a' * hp - hc
    · intro hp
      apply mul_left_cancel₀ ha'
      linear_combination -p.2 * hdet + a * hp + hc
  · have hb' : b' ≠ 0 := by
      intro h
      have hzero : a' = 0 := (mul_eq_zero.mp (show a' * b = 0 by simpa [h] using hdet)).resolve_right hb
      exact hn'.elim (fun hx => hx hzero) (fun hy => hy h)
    have hc : b * c' = b' * c := by
      linear_combination -z.1 * hdet - b * hz' + b' * hz
    ext p
    change a * p.1 + b * p.2 = c ↔ a' * p.1 + b' * p.2 = c'
    constructor
    · intro hp
      apply mul_left_cancel₀ hb
      linear_combination -p.1 * hdet + b' * hp - hc
    · intro hp
      apply mul_left_cancel₀ hb'
      linear_combination p.1 * hdet + b * hp + hc

theorem normalLines_intersection (K : Subfield ℝ) {a b c a' b' c' : ℝ} {z : Point}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (ha' : a' ∈ K) (hb' : b' ∈ K) (hc' : c' ∈ K)
    (hn : a ≠ 0 ∨ b ≠ 0) (hn' : a' ≠ 0 ∨ b' ≠ 0)
    (hne : normalLine a b c ≠ normalLine a' b' c')
    (hz : z ∈ normalLine a b c) (hz' : z ∈ normalLine a' b' c') : InField K z := by
  have hnz := normalLines_det_ne hn hn' hne hz hz'
  have hd : a * b' - a' * b ∈ K := K.sub_mem (K.mul_mem ha hb') (K.mul_mem ha' hb)
  change a * z.1 + b * z.2 = c at hz
  change a' * z.1 + b' * z.2 = c' at hz'
  have hx : z.1 = (c * b' - c' * b) / (a * b' - a' * b) := by
    apply (eq_div_iff hnz).mpr
    linear_combination b' * hz - b * hz'
  have hy : z.2 = (a * c' - a' * c) / (a * b' - a' * b) := by
    apply (eq_div_iff hnz).mpr
    linear_combination a * hz' - a' * hz
  refine ⟨?_, ?_⟩
  · rw [hx]
    exact K.div_mem (K.sub_mem (K.mul_mem hc hb') (K.mul_mem hc' hb)) hd
  · rw [hy]
    exact K.div_mem (K.sub_mem (K.mul_mem ha hc') (K.mul_mem ha' hc)) hd

end OMA.MO393600

namespace OMA.MO393600

open OMA.S_mo_393600

theorem normalCircle_intersection (K : Subfield ℝ) (hK : IsClosedUnderSpiral K)
    {a b c r₂ : ℝ} {q z : Point} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (hn : a ≠ 0 ∨ b ≠ 0) (hq : InField K q) (hr₂ : r₂ ∈ K)
    (hz : z ∈ normalLine a b c) (hz' : z ∈ circle q r₂) : InField K z := by
  obtain ⟨p, d, hp, hd, hd₀, he⟩ := normalLine_eq_parametric K ha hb hc hn
  rw [he] at hz
  obtain ⟨t, hx, hy⟩ := hz
  have ht : t ∈ K := circle_parameter_mem K hK hp.1 hp.2 hq.1 hq.2 hd.1 hd.2 hr₂ hd₀ (by
    change squaredDistance q _ = r₂
    rw [← hx, ← hy]
    exact hz')
  refine ⟨?_, ?_⟩
  · rw [hx]
    exact K.add_mem hp.1 (K.mul_mem ht hd.1)
  · rw [hy]
    exact K.add_mem hp.2 (K.mul_mem ht hd.2)

theorem circles_intersection (K : Subfield ℝ) (hK : IsClosedUnderSpiral K)
    {p q z : Point} {r s : ℝ} (hp : InField K p) (hq : InField K q) (hr : r ∈ K) (hs : s ∈ K)
    (hne : circle p r ≠ circle q s) (hz : z ∈ circle p r) (hz' : z ∈ circle q s) : InField K z := by
  have hpq : p ≠ q := by
    intro h
    subst q
    have hrz : squaredDistance p z = r := hz
    have hsz : squaredDistance p z = s := hz'
    exact hne (congrArg (circle p) (hrz.symm.trans hsz))
  let a := 2 * (q.1 - p.1)
  let b := 2 * (q.2 - p.2)
  let c := r - s - (p.1 ^ 2 + p.2 ^ 2) + (q.1 ^ 2 + q.2 ^ 2)
  have ha : a ∈ K := K.mul_mem (ofNat_mem K 2) (K.sub_mem hq.1 hp.1)
  have hb : b ∈ K := K.mul_mem (ofNat_mem K 2) (K.sub_mem hq.2 hp.2)
  have hc : c ∈ K := K.add_mem (K.sub_mem (K.sub_mem hr hs)
    (K.add_mem (K.pow_mem hp.1 2) (K.pow_mem hp.2 2))) (K.add_mem (K.pow_mem hq.1 2) (K.pow_mem hq.2 2))
  have hn : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    exact hpq (Prod.ext (by dsimp [a] at h; linarith [h.1]) (by dsimp [b] at h; linarith [h.2]))
  have hline : z ∈ normalLine a b c := by
    change a * z.1 + b * z.2 = c
    dsimp [a, b, c]
    have h₁ : (p.1 - z.1) ^ 2 + (p.2 - z.2) ^ 2 = r := hz
    have h₂ : (q.1 - z.1) ^ 2 + (q.2 - z.2) ^ 2 = s := hz'
    linear_combination h₁ - h₂
  exact normalCircle_intersection K hK ha hb hc hn hp hr hline hz

theorem spiralPoint_inField (K : Subfield ℝ) (hK : IsClosedUnderSpiral K) {t : ℝ} (ht : t ∈ K) :
    InField K (spiralPoint t) :=
  ⟨K.mul_mem ht (hK.2.1 t ht).1, K.mul_mem ht (hK.2.1 t ht).2⟩

theorem normalSpiral_intersection (K : Subfield ℝ) (hK : IsClosedUnderSpiral K)
    {a b c : ℝ} {z : Point} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hn : a ≠ 0 ∨ b ≠ 0)
    (hz : z ∈ normalLine a b c) (hz' : z ∈ spiral) : InField K z := by
  obtain ⟨t, ht, rfl⟩ := hz'
  exact spiralPoint_inField K hK (hK.2.2.1 a b c t ha hb hc hn ht hz)

theorem circleSpiral_intersection (K : Subfield ℝ) (hK : IsClosedUnderSpiral K)
    {p z : Point} {r₂ : ℝ} (hp : InField K p) (hr₂ : r₂ ∈ K) (hr₀ : 0 ≤ r₂)
    (hz : z ∈ circle p r₂) (hz' : z ∈ spiral) : InField K z := by
  obtain ⟨t, ht, rfl⟩ := hz'
  have hr := hK.1 r₂ hr₂ hr₀
  have hroot : (t * Real.cos t - p.1) ^ 2 + (t * Real.sin t - p.2) ^ 2 = (Real.sqrt r₂) ^ 2 := by
    rw [Real.sq_sqrt hr₀]
    have h : (p.1 - t * Real.cos t) ^ 2 + (p.2 - t * Real.sin t) ^ 2 = r₂ := hz
    linear_combination h
  exact spiralPoint_inField K hK (hK.2.2.2 p.1 p.2 (Real.sqrt r₂) t hp.1 hp.2 hr
    (Real.sqrt_nonneg _) ht hroot)

inductive FieldCurve (K : Subfield ℝ) : Set Point → Prop where
  | line {a b c : ℝ} : a ∈ K → b ∈ K → c ∈ K → (a ≠ 0 ∨ b ≠ 0) → FieldCurve K (normalLine a b c)
  | round {p : Point} {r₂ : ℝ} : InField K p → r₂ ∈ K → 0 ≤ r₂ → FieldCurve K (circle p r₂)
  | archimedean : FieldCurve K spiral

theorem fieldCurves_intersection {K : Subfield ℝ} (hK : IsClosedUnderSpiral K) {A B : Set Point}
    {z : Point} (ha : FieldCurve K A) (hb : FieldCurve K B) (hne : A ≠ B) (hz : z ∈ A)
    (hz' : z ∈ B) : InField K z := by
  cases ha with
  | line ha₁ ha₂ ha₃ ha₀ =>
      cases hb with
      | line hb₁ hb₂ hb₃ hb₀ => exact normalLines_intersection K ha₁ ha₂ ha₃ hb₁ hb₂ hb₃ ha₀ hb₀ hne hz hz'
      | round hp hr _ => exact normalCircle_intersection K hK ha₁ ha₂ ha₃ ha₀ hp hr hz hz'
      | archimedean => exact normalSpiral_intersection K hK ha₁ ha₂ ha₃ ha₀ hz hz'
  | round hp hr hr₀ =>
      cases hb with
      | line hb₁ hb₂ hb₃ hb₀ => exact normalCircle_intersection K hK hb₁ hb₂ hb₃ hb₀ hp hr hz' hz
      | round hq hs _ => exact circles_intersection K hK hp hq hr hs hne hz hz'
      | archimedean => exact circleSpiral_intersection K hK hp hr hr₀ hz hz'
  | archimedean =>
      cases hb with
      | line hb₁ hb₂ hb₃ hb₀ => exact normalSpiral_intersection K hK hb₁ hb₂ hb₃ hb₀ hz' hz
      | round hq hs hs₀ => exact circleSpiral_intersection K hK hq hs hs₀ hz' hz
      | archimedean => exact False.elim (hne rfl)

theorem fieldCurve_line {K : Subfield ℝ} {p q : Point} (hp : InField K p) (hq : InField K q)
    (hpq : p ≠ q) : FieldCurve K (lineThrough p q) := by
  rw [lineThrough_eq_normal hpq]
  have ha := K.sub_mem hq.2 hp.2
  have hb := K.sub_mem hq.1 hp.1
  apply FieldCurve.line ha (K.neg_mem hb) (K.sub_mem (K.mul_mem ha hp.1) (K.mul_mem hb hp.2))
  by_contra! hn
  apply hpq
  exact Prod.ext (by linarith [hn.2]) (by linarith [hn.1])

theorem squaredDistance_mem {K : Subfield ℝ} {p q : Point} (hp : InField K p) (hq : InField K q) :
    squaredDistance p q ∈ K :=
  K.add_mem (K.pow_mem (K.sub_mem hp.1 hq.1) 2) (K.pow_mem (K.sub_mem hp.2 hq.2) 2)

theorem squaredDistance_nonneg (p q : Point) : 0 ≤ squaredDistance p q :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem spiralVelocity_ne_zero (t : ℝ) : spiralVelocity t ≠ 0 := by
  intro h
  have hx : Real.cos t - t * Real.sin t = 0 := congrArg Prod.fst h
  have hy : Real.sin t + t * Real.cos t = 0 := congrArg Prod.snd h
  have hsq : (Real.cos t - t * Real.sin t) ^ 2 + (Real.sin t + t * Real.cos t) ^ 2 = 1 + t ^ 2 := by
    linear_combination (1 + t ^ 2) * Real.sin_sq_add_cos_sq t
  rw [hx, hy] at hsq
  nlinarith [sq_nonneg t]

theorem fieldCurve_tangent {K : Subfield ℝ} (hK : IsClosedUnderSpiral K) {t : ℝ} (ht : 0 ≤ t)
    (hp : InField K (spiralPoint t)) :
    FieldCurve K (lineThrough (spiralPoint t) (spiralPoint t + spiralVelocity t)) := by
  have htm := spiral_parameter_mem K hK ht hp.1 hp.2
  obtain ⟨hcos, hsin⟩ := hK.2.1 t htm
  apply fieldCurve_line hp
  · exact ⟨K.add_mem hp.1 (K.sub_mem hcos (K.mul_mem htm hsin)),
      K.add_mem hp.2 (K.add_mem hsin (K.mul_mem htm hcos))⟩
  · intro he
    exact spiralVelocity_ne_zero t (add_left_cancel (show spiralPoint t + spiralVelocity t = spiralPoint t + 0 by
      simpa using he.symm))

theorem knownPoint_inField {K : Subfield ℝ} (hK : IsClosedUnderSpiral K) {p : Point}
    (hp : KnownPoint p) : InField K p := by
  refine @KnownPoint.rec (fun p _ => InField K p) (fun C _ => FieldCurve K C)
    ⟨K.zero_mem, K.zero_mem⟩ ⟨K.one_mem, K.zero_mem⟩ ?_ ?_ ?_ .archimedean ?_ p hp
  · intro A B x _ _ hne hx hx' hA hB
    exact fieldCurves_intersection hK hA hB hne hx hx'
  · intro x y _ _ hxy hx hy
    exact fieldCurve_line hx hy hxy
  · intro x u v _ _ _ hx hu hv
    exact FieldCurve.round hx (squaredDistance_mem hu hv) (squaredDistance_nonneg u v)
  · intro t ht _ hp'
    exact fieldCurve_tangent hK ht hp'

theorem length_inField {K : Subfield ℝ} (hK : IsClosedUnderSpiral K) {r : ℝ}
    (hr : IsConstructibleLength r) : r ∈ K := by
  obtain ⟨x, y, hx, hy, hxy⟩ := hr
  have h₂ : r ^ 2 ∈ K := hxy ▸ squaredDistance_mem (knownPoint_inField hK hx) (knownPoint_inField hK hy)
  have h := hK.1 (r ^ 2) h₂ (sq_nonneg r)
  rw [Real.sqrt_sq_eq_abs] at h
  by_cases hr₀ : 0 ≤ r
  · simpa [abs_of_nonneg hr₀] using h
  · rw [abs_of_neg (lt_of_not_ge hr₀)] at h
    simpa using K.neg_mem h

end OMA.MO393600

namespace OMA.MO393600

open OMA.S_mo_393600

theorem line_ne_circle {p q : Point} (hpq : p ≠ q) (c : Point) (r : ℝ) :
    lineThrough p q ≠ circle c r := by
  intro h
  have hline (t : ℝ) : (p.1 + t * (q.1 - p.1), p.2 + t * (q.2 - p.2)) ∈ lineThrough p q :=
    ⟨t, rfl, rfl⟩
  have ha := hline 0
  have hb := hline 1
  have hc := hline (-1)
  rw [h] at ha hb hc
  change (c.1 - (p.1 + 0 * (q.1 - p.1))) ^ 2 + (c.2 - (p.2 + 0 * (q.2 - p.2))) ^ 2 = r at ha
  change (c.1 - (p.1 + 1 * (q.1 - p.1))) ^ 2 + (c.2 - (p.2 + 1 * (q.2 - p.2))) ^ 2 = r at hb
  change (c.1 - (p.1 + (-1) * (q.1 - p.1))) ^ 2 + (c.2 - (p.2 + (-1) * (q.2 - p.2))) ^ 2 = r at hc
  have he : 2 * ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) = 0 := by
    linear_combination hb + hc - 2 * ha
  have hx : (q.1 - p.1) ^ 2 = 0 := by nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
  have hy : (q.2 - p.2) ^ 2 = 0 := by nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
  apply hpq
  exact Prod.ext (sub_eq_zero.mp (by simpa using hx)).symm (sub_eq_zero.mp (by simpa using hy)).symm

def reflected (p q : Point) : Point := (2 * p.1 - q.1, 2 * p.2 - q.2)

theorem reflected_circle_mem {p q : Point} {r : ℝ} (hq : q ∈ circle p r) :
    reflected p q ∈ circle p r := by
  change (p.1 - (2 * p.1 - q.1)) ^ 2 + (p.2 - (2 * p.2 - q.2)) ^ 2 = r
  have h : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = r := hq
  linear_combination h

theorem circles_ne_of_centers {p q x : Point} {r s : ℝ} (hpq : p ≠ q)
    (hx : x ∈ circle p r) (hx' : x ∈ circle q s) : circle p r ≠ circle q s := by
  intro he
  have hpx := reflected_circle_mem hx
  have hqx := reflected_circle_mem hx'
  rw [he] at hpx
  rw [← he] at hqx
  change (p.1 - x.1) ^ 2 + (p.2 - x.2) ^ 2 = r at hx
  change (q.1 - x.1) ^ 2 + (q.2 - x.2) ^ 2 = s at hx'
  change (q.1 - (2 * p.1 - x.1)) ^ 2 + (q.2 - (2 * p.2 - x.2)) ^ 2 = s at hpx
  change (p.1 - (2 * q.1 - x.1)) ^ 2 + (p.2 - (2 * q.2 - x.2)) ^ 2 = r at hqx
  have hzero : 4 * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) = 0 := by
    linear_combination hpx + hqx - hx - hx'
  have h₁ : (p.1 - q.1) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  have h₂ : (p.2 - q.2) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  apply hpq
  exact Prod.ext (sub_eq_zero.mp (by simpa using h₁)) (sub_eq_zero.mp (by simpa using h₂))

theorem known_reflect {p q : Point} (hp : KnownPoint p) (hq : KnownPoint q) : KnownPoint (reflected p q) := by
  by_cases h : p = q
  · subst q
    have he : reflected p p = p := by ext <;> dsimp [reflected] <;> ring
    exact he.symm ▸ hp
  · apply KnownPoint.intersection (KnownCurve.line hp hq h) (KnownCurve.compass hp hp hq)
      (line_ne_circle h p (squaredDistance p q))
    · exact ⟨-1, by dsimp [reflected]; ring, by dsimp [reflected]; ring⟩
    · exact reflected_circle_mem (show q ∈ circle p (squaredDistance p q) from rfl)

/-- Translate the vector from `u` to `v` so that it starts at `p`. Two
compass circles suffice, with a reflection when the circle centers coincide. -/
theorem known_translate {p u v : Point} (hp : KnownPoint p) (hu : KnownPoint u) (hv : KnownPoint v) :
    KnownPoint (p + (v - u)) := by
  by_cases h : p = v
  · subst v
    have he : reflected p u = p + (p - u) := by ext <;> simp [reflected] <;> ring
    exact he ▸ known_reflect hp hu
  · have hp' : p + (v - u) ∈ circle p (squaredDistance u v) := by
      change squaredDistance p (p + (v - u)) = squaredDistance u v
      simp only [squaredDistance, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub]
      ring
    have hv' : p + (v - u) ∈ circle v (squaredDistance p u) := by
      change squaredDistance v (p + (v - u)) = squaredDistance p u
      simp only [squaredDistance, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub]
      ring
    exact KnownPoint.intersection (KnownCurve.compass hp hu hv) (KnownCurve.compass hv hp hu)
      (circles_ne_of_centers h hp' hv') hp' hv'

theorem known_add {p q : Point} (hp : KnownPoint p) (hq : KnownPoint q) : KnownPoint (p + q) := by
  have hzero : KnownPoint (0 : Point) := KnownPoint.origin
  simpa using known_translate hp hzero hq

theorem known_sub {p q : Point} (hp : KnownPoint p) (hq : KnownPoint q) : KnownPoint (p - q) := by
  have hzero : KnownPoint (0 : Point) := KnownPoint.origin
  simpa [sub_eq_add_neg] using known_translate hp hq hzero

theorem known_neg {p : Point} (hp : KnownPoint p) : KnownPoint (-p) := by
  have hzero : KnownPoint (0 : Point) := KnownPoint.origin
  simpa using known_sub hzero hp

def rotateRightAngle (p : Point) : Point := (-p.2, p.1)

/-- Intersect the equal circles centered at `p` and `-p`, then normalize
the resulting perpendicular point with the circle of the original radius. -/
theorem known_rotateRightAngle {p : Point} (hp : KnownPoint p) : KnownPoint (rotateRightAngle p) := by
  by_cases h0 : p = 0
  · rw [h0]
    change KnownPoint (-(0 : ℝ), 0)
    simpa only [neg_zero] using KnownPoint.origin
  have hpneg := known_neg hp
  have hpn : p ≠ -p := by
    intro he
    apply h0
    have hx : p.1 = -p.1 := congrArg Prod.fst he
    have hy : p.2 = -p.2 := congrArg Prod.snd he
    exact Prod.ext (show p.1 = 0 by linarith) (show p.2 = 0 by linarith)
  let u : ℝ := Real.sqrt 3
  have hu0 : u ≠ 0 := ne_of_gt (Real.sqrt_pos_of_pos (by norm_num))
  have hu2 : u ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let q : Point := (u * (-p.2), u * p.1)
  let r := squaredDistance p (-p)
  have hq₁ : q ∈ circle p r := by
    change squaredDistance p q = squaredDistance p (-p)
    simp only [squaredDistance, q, Prod.fst_neg, Prod.snd_neg]
    linear_combination (p.1 ^ 2 + p.2 ^ 2) * hu2
  have hq₂ : q ∈ circle (-p) r := by
    change squaredDistance (-p) q = squaredDistance p (-p)
    simp only [squaredDistance, q, Prod.fst_neg, Prod.snd_neg]
    linear_combination (p.1 ^ 2 + p.2 ^ 2) * hu2
  have hq : KnownPoint q := KnownPoint.intersection (KnownCurve.compass hp hp hpneg)
    (KnownCurve.compass hpneg hp hpneg) (circles_ne_of_centers hpn hq₁ hq₂) hq₁ hq₂
  have hq0 : (0 : Point) ≠ q := by
    intro he
    apply h0
    have hx : 0 = u * (-p.2) := congrArg Prod.fst he
    have hy : 0 = u * p.1 := congrArg Prod.snd he
    exact Prod.ext ((mul_eq_zero.mp hy.symm).resolve_left hu0)
      (neg_eq_zero.mp ((mul_eq_zero.mp hx.symm).resolve_left hu0))
  apply KnownPoint.intersection (KnownCurve.line KnownPoint.origin hq hq0)
    (KnownCurve.compass KnownPoint.origin KnownPoint.origin hp) (line_ne_circle hq0 0 (squaredDistance 0 p))
  · refine ⟨u⁻¹, ?_, ?_⟩
    · change -p.2 = 0 + u⁻¹ * (u * (-p.2) - 0)
      rw [sub_zero, zero_add, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
    · change p.1 = 0 + u⁻¹ * (u * p.1 - 0)
      rw [sub_zero, zero_add, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
  · change squaredDistance 0 (rotateRightAngle p) = squaredDistance 0 p
    simp [squaredDistance, rotateRightAngle, add_comm]

end OMA.MO393600

namespace OMA.MO393600

open OMA.S_mo_393600

def axis (x : ℝ) : Point := (x, 0)

def verticalAxis (y : ℝ) : Point := (0, y)

theorem left_onLine (a b : Point) : a ∈ lineThrough a b := ⟨0, by simp, by simp⟩

theorem right_onLine (a b : Point) : b ∈ lineThrough a b := ⟨1, by ring, by ring⟩

theorem known_verticalAxis {x : ℝ} (h : KnownPoint (axis x)) : KnownPoint (verticalAxis x) := by
  simpa [axis, verticalAxis, rotateRightAngle] using known_rotateRightAngle h

theorem known_pair {x y : ℝ} (hx : KnownPoint (axis x)) (hy : KnownPoint (axis y)) : KnownPoint (x, y) := by
  simpa [axis, verticalAxis] using known_add hx (known_verticalAxis hy)

theorem known_axisX {p : Point} (hp : KnownPoint p) : KnownPoint (axis p.1) := by
  let q := p + verticalAxis 1
  have hq : KnownPoint q := known_add hp (known_verticalAxis KnownPoint.unit)
  have hpq : p ≠ q := by
    intro he
    have h : p.2 = p.2 + 1 := congrArg Prod.snd he
    linarith
  have hne : lineThrough p q ≠ lineThrough (0, 0) (1, 0) := by
    intro he
    have h₁ := left_onLine p q
    have h₂ := right_onLine p q
    rw [he, xAxis_mem_iff] at h₁ h₂
    change p.2 + 1 = 0 at h₂
    linarith
  have hone : ((0, 0) : Point) ≠ (1, 0) := by simp
  apply KnownPoint.intersection (KnownCurve.line hp hq hpq) (KnownCurve.line KnownPoint.origin KnownPoint.unit hone) hne
  · refine ⟨-p.2, ?_, ?_⟩
    · change p.1 = p.1 + (-p.2) * ((p.1 + 0) - p.1)
      ring
    · change (0 : ℝ) = p.2 + (-p.2) * ((p.2 + 1) - p.2)
      ring
  · exact (xAxis_mem_iff _).mpr rfl

theorem known_axisY {p : Point} (hp : KnownPoint p) : KnownPoint (axis p.2) := by
  simpa [axis, rotateRightAngle] using known_neg (known_axisX (known_rotateRightAngle hp))

theorem verticalLine_mem_iff (x : ℝ) (p : Point) : p ∈ lineThrough (axis x) (x, 1) ↔ p.1 = x := by
  constructor
  · rintro ⟨t, hx, _⟩
    simpa [axis] using hx
  · intro hx
    exact ⟨p.2, by simpa [axis] using hx, by simp [axis]⟩

theorem known_at_slope {a b x : ℝ} (ha : a ≠ 0) (hab : KnownPoint (a, b)) (hx : KnownPoint (axis x)) :
    KnownPoint (x, (x / a) * b) := by
  have hab₀ : ((0, 0) : Point) ≠ (a, b) := by
    intro h
    exact ha (congrArg Prod.fst h).symm
  have hx₀ : axis x ≠ (x, 1) := by simp [axis]
  have hne : lineThrough (0, 0) (a, b) ≠ lineThrough (axis x) (x, 1) := by
    intro he
    have h₀ := left_onLine (0, 0) (a, b)
    have h₁ := right_onLine (0, 0) (a, b)
    rw [he, verticalLine_mem_iff] at h₀ h₁
    exact ha (h₁.trans h₀.symm)
  apply KnownPoint.intersection (KnownCurve.line KnownPoint.origin hab hab₀)
    (KnownCurve.line hx (known_pair hx KnownPoint.unit) hx₀) hne
  · exact ⟨x / a, by simp [div_mul_cancel₀ x ha], by simp⟩
  · exact (verticalLine_mem_iff _ _).mpr rfl

theorem known_axis_mul {x y : ℝ} (hx : KnownPoint (axis x)) (hy : KnownPoint (axis y)) :
    KnownPoint (axis (x * y)) := by
  simpa using known_axisY (known_at_slope one_ne_zero (known_pair KnownPoint.unit hy) hx)

theorem known_axis_inv {x : ℝ} (hx : KnownPoint (axis x)) : KnownPoint (axis x⁻¹) := by
  by_cases h : x = 0
  · simpa [h, axis] using KnownPoint.origin
  · simpa [one_div] using known_axisY (known_at_slope h (known_pair hx KnownPoint.unit) KnownPoint.unit)

theorem known_axis_sqrt {r : ℝ} (hr : 0 ≤ r) (hk : KnownPoint (axis r)) : KnownPoint (axis (Real.sqrt r)) := by
  let c := (r + 1) / 2
  have h2 : KnownPoint (axis 2) := by
    convert known_add KnownPoint.unit KnownPoint.unit using 1
    norm_num [axis]
  have hsum : KnownPoint (axis (r + 1)) := by simpa [axis] using known_add hk KnownPoint.unit
  have hc : KnownPoint (axis c) := by
    simpa [c, div_eq_mul_inv] using known_axis_mul hsum (known_axis_inv h2)
  have h11 : KnownPoint (1, 1) := known_pair KnownPoint.unit KnownPoint.unit
  have hne : axis 1 ≠ (1, 1) := by simp [axis]
  apply known_axisY (p := (1, Real.sqrt r))
  apply KnownPoint.intersection (KnownCurve.line KnownPoint.unit h11 hne)
    (KnownCurve.compass hc hc KnownPoint.origin)
    (line_ne_circle hne (axis c) (squaredDistance (axis c) (0, 0)))
  · exact (verticalLine_mem_iff _ _).mpr rfl
  · change squaredDistance (axis c) (1, Real.sqrt r) = squaredDistance (axis c) (0, 0)
    simp [squaredDistance, axis, Real.sq_sqrt hr]
    dsimp [c]
    ring

/-- Axis coordinates obtain a field structure from the constructions. -/
def axisField : Subfield ℝ where
  carrier := {x | KnownPoint (axis x)}
  zero_mem' := KnownPoint.origin
  one_mem' := KnownPoint.unit
  add_mem' hx hy := by simpa [axis] using known_add hx hy
  mul_mem' := known_axis_mul
  neg_mem' hx := by simpa [axis] using known_neg hx
  inv_mem' _ h := known_axis_inv h

theorem known_axis_iff {x : ℝ} : x ∈ axisField ↔ KnownPoint (axis x) := Iff.rfl

end OMA.MO393600

namespace OMA.MO393600

open OMA.S_mo_393600

theorem origin_mem_spiral : ((0, 0) : Point) ∈ spiral := ⟨0, le_rfl, by simp [spiralPoint]⟩

theorem negPi_mem_spiral : ((-Real.pi, 0) : Point) ∈ spiral :=
  ⟨Real.pi, Real.pi_pos.le, by simp [spiralPoint]⟩

theorem halfPi_mem_spiral : ((0, Real.pi / 2) : Point) ∈ spiral :=
  ⟨Real.pi / 2, by positivity, by simp [spiralPoint]⟩

theorem twoPi_mem_spiral : ((2 * Real.pi, 0) : Point) ∈ spiral :=
  ⟨2 * Real.pi, by positivity, by simp [spiralPoint]⟩

theorem normalLine_ne_spiral {a b c : ℝ} (hn : a ≠ 0 ∨ b ≠ 0) : normalLine a b c ≠ spiral := by
  intro he
  have h₀ := origin_mem_spiral
  have h₁ := negPi_mem_spiral
  have h₂ := halfPi_mem_spiral
  rw [← he] at h₀ h₁ h₂
  change a * 0 + b * 0 = c at h₀
  change a * (-Real.pi) + b * 0 = c at h₁
  change a * 0 + b * (Real.pi / 2) = c at h₂
  have hc : c = 0 := by linarith
  have ha : a = 0 := (mul_eq_zero.mp (show a * (-Real.pi) = 0 by linarith [h₁, hc])).resolve_right
    (neg_ne_zero.mpr Real.pi_pos.ne')
  have hb : b = 0 := (mul_eq_zero.mp (show b * (Real.pi / 2) = 0 by linarith [h₂, hc])).resolve_right (by positivity)
  exact hn.elim (fun h => h ha) (fun h => h hb)

theorem circle_ne_spiral (p : Point) (r₂ : ℝ) : circle p r₂ ≠ spiral := by
  intro he
  have h₀ := origin_mem_spiral
  have h₁ := negPi_mem_spiral
  have h₂ := twoPi_mem_spiral
  rw [← he] at h₀ h₁ h₂
  change (p.1 - 0) ^ 2 + (p.2 - 0) ^ 2 = r₂ at h₀
  change (p.1 - (-Real.pi)) ^ 2 + (p.2 - 0) ^ 2 = r₂ at h₁
  change (p.1 - 2 * Real.pi) ^ 2 + (p.2 - 0) ^ 2 = r₂ at h₂
  have hz : 6 * Real.pi ^ 2 = 0 := by linear_combination 2 * h₁ + h₂ - 3 * h₀
  nlinarith [sq_pos_of_pos Real.pi_pos]

theorem known_normalLine {a b c : ℝ} (ha : a ∈ axisField) (hb : b ∈ axisField) (hc : c ∈ axisField)
    (hn : a ≠ 0 ∨ b ≠ 0) : KnownCurve (normalLine a b c) := by
  obtain ⟨p, d, hp, hd, hd₀, he⟩ := normalLine_eq_parametric axisField ha hb hc hn
  let q : Point := p + d
  have hp' : KnownPoint p := by
    rcases p with ⟨x, y⟩
    exact known_pair (known_axis_iff.mp hp.1) (known_axis_iff.mp hp.2)
  have hd' : KnownPoint d := by
    rcases d with ⟨x, y⟩
    exact known_pair (known_axis_iff.mp hd.1) (known_axis_iff.mp hd.2)
  have hpq : p ≠ q := by
    intro h
    have hx : p.1 = p.1 + d.1 := congrArg Prod.fst h
    have hy : p.2 = p.2 + d.2 := congrArg Prod.snd h
    exact hd₀.elim (fun hx₀ => hx₀ (by linarith)) (fun hy₀ => hy₀ (by linarith))
  have hline : lineThrough p q = parametricLine p d := by
    ext z
    change (∃ t : ℝ, z.1 = p.1 + t * ((p.1 + d.1) - p.1) ∧ z.2 = p.2 + t * ((p.2 + d.2) - p.2)) ↔
      (∃ t : ℝ, z.1 = p.1 + t * d.1 ∧ z.2 = p.2 + t * d.2)
    simp
  rw [he, ← hline]
  exact KnownCurve.line hp' (known_add hp' hd') hpq

theorem known_circle_radius {p : Point} {r : ℝ} (hp : KnownPoint p) (hr : KnownPoint (axis r)) :
    KnownCurve (circle p (r ^ 2)) := by
  have hd : squaredDistance (0, 0) (axis r) = r ^ 2 := by simp [squaredDistance, axis]
  rw [← hd]
  exact KnownCurve.compass hp KnownPoint.origin hr

theorem axisField_of_known_spiralPoint {t : ℝ} (ht : 0 ≤ t) (h : KnownPoint (spiralPoint t)) : t ∈ axisField := by
  have hx := known_axisX h
  have hy := known_axisY h
  have hxSq := known_axis_mul hx hx
  have hySq := known_axis_mul hy hy
  have hm : KnownPoint (axis ((spiralPoint t).1 ^ 2 + (spiralPoint t).2 ^ 2)) := by
    simpa [axis, pow_two] using known_add hxSq hySq
  have hsum : (spiralPoint t).1 ^ 2 + (spiralPoint t).2 ^ 2 = t ^ 2 := by
    unfold spiralPoint
    linear_combination t ^ 2 * Real.sin_sq_add_cos_sq t
  have hs := known_axis_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)) hm
  rw [hsum, Real.sqrt_sq ht] at hs
  exact known_axis_iff.mpr hs

theorem axisField_sin_cos_of_nonneg {t : ℝ} (ht : 0 ≤ t) (htm : t ∈ axisField) :
    Real.cos t ∈ axisField ∧ Real.sin t ∈ axisField := by
  by_cases h : t = 0
  · simp [h]
  have hsp : spiralPoint t ∈ spiral := ⟨t, ht, rfl⟩
  have hcir : spiralPoint t ∈ circle (0, 0) (t ^ 2) := by
    change (0 - t * Real.cos t) ^ 2 + (0 - t * Real.sin t) ^ 2 = t ^ 2
    linear_combination t ^ 2 * Real.sin_sq_add_cos_sq t
  have hk : KnownPoint (spiralPoint t) := KnownPoint.intersection
    (known_circle_radius KnownPoint.origin (known_axis_iff.mp htm)) KnownCurve.archimedean
    (circle_ne_spiral _ _) hcir hsp
  have hmt := axisField.inv_mem htm
  have hx := axisField.mul_mem hmt (known_axis_iff.mpr (known_axisX hk))
  have hy := axisField.mul_mem hmt (known_axis_iff.mpr (known_axisY hk))
  change t⁻¹ * (t * Real.cos t) ∈ axisField at hx
  change t⁻¹ * (t * Real.sin t) ∈ axisField at hy
  rw [← mul_assoc, inv_mul_cancel₀ h, one_mul] at hx hy
  exact ⟨hx, hy⟩

theorem axisField_closed : IsClosedUnderSpiral axisField := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx h₀
    exact known_axis_iff.mpr (known_axis_sqrt h₀ (known_axis_iff.mp hx))
  · intro t ht
    by_cases ht₀ : 0 ≤ t
    · exact axisField_sin_cos_of_nonneg ht₀ ht
    · obtain ⟨hc, hs⟩ := axisField_sin_cos_of_nonneg (by linarith : 0 ≤ -t) (axisField.neg_mem ht)
      rw [Real.cos_neg] at hc
      rw [Real.sin_neg] at hs
      exact ⟨hc, by simpa using axisField.neg_mem hs⟩
  · intro a b c t ha hb hc hn ht he
    have hk : KnownPoint (spiralPoint t) := KnownPoint.intersection (known_normalLine ha hb hc hn)
      KnownCurve.archimedean (normalLine_ne_spiral hn) he ⟨t, ht, rfl⟩
    exact axisField_of_known_spiralPoint ht hk
  · intro a b r t ha hb hr ht₀ ht he
    have hp : KnownPoint (a, b) := known_pair (known_axis_iff.mp ha) (known_axis_iff.mp hb)
    have hmem : spiralPoint t ∈ circle (a, b) (r ^ 2) := by
      change (a - t * Real.cos t) ^ 2 + (b - t * Real.sin t) ^ 2 = r ^ 2
      linear_combination he
    have hk : KnownPoint (spiralPoint t) := KnownPoint.intersection
      (known_circle_radius hp (known_axis_iff.mp hr)) KnownCurve.archimedean (circle_ne_spiral _ _) hmem ⟨t, ht, rfl⟩
    exact axisField_of_known_spiralPoint ht hk

end OMA.MO393600

open OMA.S_mo_393600 OMA.MO393600 in
theorem OMA.solution : type_of% @OMA.S_mo_393600.main := by
  refine ⟨?_, pi_constructible⟩
  intro r
  constructor
  · intro hr K hK
    exact length_inField hK hr
  · intro h
    have hr := known_axis_iff.mp (h axisField axisField_closed)
    refine ⟨(0, 0), axis r, KnownPoint.origin, hr, ?_⟩
    simp [squaredDistance, axis]
