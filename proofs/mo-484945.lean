import OMAStatements.S_mo_484945
import Mathlib

open Filter MeasureTheory
open scoped ENNReal Topology

namespace CantorRiesz

noncomputable def horizontalKernel (u v : ℝ) : ℝ := u / (u^2 + v^2)

theorem sameChild_distanceSq_lt {L u v : ℝ} (hL : 0 < L)
    (hu : |u| ≤ L / 4) (hv : |v| ≤ L / 4) :
    u^2 + v^2 < (2*L/5)^2 := by
  have ha := sq_le_sq.mpr (hu.trans_eq (abs_of_nonneg (by linarith : 0 ≤ L / 4)).symm)
  have hb := sq_le_sq.mpr (hv.trans_eq (abs_of_nonneg (by linarith : 0 ≤ L / 4)).symm)
  nlinarith

theorem rightSameRow {L u v : ℝ} (hL : 0 < L) (hlo : L / 2 ≤ u)
    (hhi : u ≤ L) (hv : |v| ≤ L / 4) :
    4 / (5*L) ≤ horizontalKernel u v := by
  have hu : 0 < u := by linarith
  have hvs : |v| ≤ |u/2| := calc
    |v| ≤ L/4 := hv
    _ ≤ u/2 := by linarith
    _ = |u/2| := (abs_of_pos (half_pos hu)).symm
  have hvs2 := sq_le_sq.mpr hvs
  have hup : u*u ≤ L*u := mul_le_mul_of_nonneg_right hhi hu.le
  have hden : 0 < u^2 + v^2 := by positivity
  unfold horizontalKernel
  apply (le_div_iff₀ hden).mpr
  calc 4 / (5 * L) * (u ^ 2 + v ^ 2) = (4 * (u ^ 2 + v ^ 2)) / (5 * L) := by ring
       _ ≤ u := (div_le_iff₀ (by positivity)).mpr (by nlinarith)

theorem rightOtherRow {L u v : ℝ} (hL : 0 < L) (hlo : L / 2 ≤ u)
    (hhi : u ≤ L) (hv : |v| ≤ L) :
    1 / (4*L) ≤ horizontalKernel u v := by
  have hu : 0 < u := by linarith
  have hu2 := sq_le_sq.mpr (show |u| ≤ |L| by simpa [abs_of_pos hu, abs_of_pos hL] using hhi)
  have hv2 := sq_le_sq.mpr (show |v| ≤ |L| by simpa [abs_of_pos hL] using hv)
  have hden : 0 < u^2 + v^2 := by positivity
  unfold horizontalKernel
  apply (le_div_iff₀ hden).mpr
  calc 1 / (4 * L) * (u ^ 2 + v ^ 2) = (u ^ 2 + v ^ 2) / (4 * L) := by ring
       _ ≤ u := (div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_le_mul_of_nonneg_left hlo hL.le])

theorem leftOtherRow {L u v : ℝ} (hL : 0 < L) (hu : -L / 4 ≤ u)
    (hv : L / 2 ≤ |v|) :
    -1 / L ≤ horizontalKernel u v := by
  have hv2 := sq_le_sq.mpr (show |L/2| ≤ |v| by simpa [abs_of_pos (by linarith : 0 < L / 2)] using hv)
  have hden : 0 < u^2 + v^2 := by nlinarith [sq_nonneg u]
  unfold horizontalKernel
  apply (le_div_iff₀ hden).mpr
  calc -1 / L * (u ^ 2 + v ^ 2) = -(u ^ 2 + v ^ 2) / L := by ring
       _ ≤ u := (div_le_iff₀ hL).mpr (by nlinarith [mul_le_mul_of_nonneg_left hu hL.le, sq_nonneg u])

theorem siblingContribution {L A B C : ℝ} (hL : 0 < L)
    (hA : (L / 4) * (4 / (5*L)) ≤ A)
    (hB : (L / 4) * (1 / (4*L)) ≤ B)
    (hC : (L / 4) * (-1 / L) ≤ C) :
    1 / 80 ≤ A + B + C := by
  have heA : (L / 4) * (4 / (5*L)) = 1 / 5 := by field_simp <;> ring
  have heB : (L / 4) * (1 / (4*L)) = 1 / 16 := by field_simp <;> ring
  have heC : (L / 4) * (-1 / L) = -1 / 4 := by field_simp <;> ring
  linarith

end CantorRiesz


namespace CantorRiesz

abbrev Corner := Fin 2 → Fin 2
abbrev Stream := ℕ → Corner
abbrev Plane := EuclideanSpace ℝ (Fin 2)

def digit (ω : Stream) (j : Fin 2) (k : ℕ) : Fin 4 :=
  ⟨3 * (ω k j).val, by have := (ω k j).isLt; omega⟩

noncomputable def width (n : ℕ) : ℝ := ((4 : ℝ)^n)⁻¹

noncomputable def origin (ω : Stream) (n : ℕ) (j : Fin 2) : ℝ :=
  ∑ i ∈ Finset.range n, Real.ofDigitsTerm (digit ω j) i

noncomputable def point (ω : Stream) : Plane :=
  WithLp.toLp 2 (fun j => Real.ofDigits (digit ω j))

def cell (ω : Stream) (n : ℕ) : Set Plane :=
  {x | ∀ j, origin ω n j ≤ x j ∧ x j ≤ origin ω n j + width n}

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

theorem point_in_cell (ω : Stream) (n : ℕ) : point ω ∈ cell ω n := by
  intro j
  change origin ω n j ≤ Real.ofDigits (digit ω j) ∧
    Real.ofDigits (digit ω j) ≤ origin ω n j + width n
  rw [Real.ofDigits_eq_sum_add_ofDigits (digit ω j) n]
  change origin ω n j ≤ origin ω n j + width n * _ ∧
    origin ω n j + width n * _ ≤ origin ω n j + width n
  have hq := width_pos n
  have h0 := Real.ofDigits_nonneg (digits := fun i => digit ω j (i+n))
  have h1 := Real.ofDigits_le_one (fun i => digit ω j (i+n))
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hq.le h0)
  · linarith [mul_le_of_le_one_right hq.le h1]

theorem cell_eq_of_prefix {υ ω : Stream} {n : ℕ} (h : ∀ i < n, υ i = ω i) :
    cell υ n = cell ω n := by
  have he (j : Fin 2) : origin υ n j = origin ω n j := by
    unfold origin
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [Real.ofDigitsTerm, digit, h i (Finset.mem_range.mp hi)]
  ext x
  change (∀ j, origin υ n j ≤ x j ∧ x j ≤ origin υ n j + width n) ↔
    (∀ j, origin ω n j ≤ x j ∧ x j ≤ origin ω n j + width n)
  simp only [he]

noncomputable def cornerMeasure : Measure Corner := (PMF.uniformOfFintype Corner).toMeasure

noncomputable def streamMeasure : Measure Stream := Measure.infinitePi (fun _ : ℕ => cornerMeasure)

instance : IsProbabilityMeasure cornerMeasure := by unfold cornerMeasure; infer_instance

instance : IsProbabilityMeasure streamMeasure := by unfold streamMeasure; infer_instance

def prefixEvent (ω : Stream) (n : ℕ) : Set Stream :=
  (Finset.range n : Set ℕ).pi (fun i => {ω i})

theorem measure_prefixEvent (ω : Stream) (n : ℕ) :
    streamMeasure (prefixEvent ω n) = ((4 : ℝ≥0∞)⁻¹)^n := by
  classical
  dsimp [streamMeasure, prefixEvent]
  rw [Measure.infinitePi_pi (fun _ : ℕ => cornerMeasure) (s := Finset.range n)
    (fun _ _ => measurableSet_singleton _)]
  simp [cornerMeasure]

theorem measurable_point : Measurable point := by
  apply (WithLp.measurable_toLp 2 _).comp
  apply measurable_pi_lambda
  intro j
  unfold Real.ofDigits
  apply Measurable.tsum
  intro i
  unfold Real.ofDigitsTerm
  have hm : Measurable (fun ω : Stream => (((digit ω j i).val : ℕ) : ℝ)) :=
    (measurable_of_finite (fun c : Corner => ((3 * (c j).val : ℕ) : ℝ))).comp
      (measurable_pi_apply i)
  exact hm.mul measurable_const


theorem width_succ (n : ℕ) : width (n+1) = width n / 4 := by
  unfold width
  rw [pow_succ, mul_inv]
  rfl

theorem width_antitone : Antitone width :=
  antitone_nat_of_succ_le fun n => by
    rw [width_succ]
    have := width_pos n
    linarith

theorem origin_succ (ω : Stream) (n : ℕ) (j : Fin 2) :
    origin ω (n+1) j = origin ω n j + 3 * ((ω n j).val : ℝ) * width (n+1) := by
  simp [origin, Finset.sum_range_succ, Real.ofDigitsTerm, digit, width]

theorem origin_eq_of_prefix {υ ω : Stream} {n : ℕ} (h : ∀ i < n, υ i = ω i)
    (j : Fin 2) : origin υ n j = origin ω n j := by
  unfold origin
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Real.ofDigitsTerm, digit, h i (Finset.mem_range.mp hi)]

theorem cell_succ_subset (ω : Stream) (n : ℕ) : cell ω (n+1) ⊆ cell ω n := by
  intro x hx j
  obtain ⟨hlo, hhi⟩ := hx j
  rw [origin_succ, width_succ] at hlo hhi
  have hwidth := width_pos n
  have hval : ((ω n j).val : ℝ) ≤ 1 := by exact_mod_cast (show (ω n j).val ≤ 1 by omega)
  refine ⟨?_, ?_⟩
  · exact (le_add_of_nonneg_right (by positivity)).trans hlo
  · nlinarith [mul_le_mul_of_nonneg_right hval hwidth.le]

theorem cell_antitone (ω : Stream) : Antitone (cell ω) :=
  antitone_nat_of_succ_le (cell_succ_subset ω)

theorem coordinate_gap_of_bit {ω υ : Stream} {n : ℕ} {x y : Plane}
    (hprefix : ∀ i < n, ω i = υ i) (hx : x ∈ cell ω (n+1)) (hy : y ∈ cell υ (n+1))
    (j : Fin 2) (hbit : ω n j ≠ υ n j) :
    2 * width (n+1) ≤ |y j - x j| := by
  have h := origin_eq_of_prefix hprefix j
  obtain ⟨hxlo,hxhi⟩ := hx j
  obtain ⟨hylo,hyhi⟩ := hy j
  rw [origin_succ] at hxlo hxhi hylo hyhi
  rw [h] at hxlo hxhi
  have hs : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
  rcases hs _ _ hbit with ⟨h0,h1⟩ | ⟨h1,h0⟩
  · rw [h0] at hxlo hxhi
    rw [h1] at hylo hyhi
    norm_num at hxlo hxhi hylo hyhi
    exact (by linarith : 2 * width (n+1) ≤ y j - x j).trans (le_abs_self _)
  · rw [h1] at hxlo hxhi
    rw [h0] at hylo hyhi
    norm_num at hxlo hxhi hylo hyhi
    exact (by linarith : 2 * width (n+1) ≤ -(y j - x j)).trans (neg_le_abs _)

theorem coordinate_gap_of_different_prefix {ω υ : Stream} {n : ℕ} {x y : Plane}
    (hx : x ∈ cell ω n) (hy : y ∈ cell υ n) (hdiff : ∃ i < n, ω i ≠ υ i) :
    ∃ j : Fin 2, 2 * width n ≤ |y j - x j| := by
  obtain ⟨i,hin,hi⟩ := hdiff
  classical
  let hfind : ∃ k, ω k ≠ υ k := ⟨i, hi⟩
  let k := Nat.find hfind
  have hkn : k+1 ≤ n := by have := Nat.find_min' hfind hi; omega
  have hprefix : ∀ l < k, ω l = υ l := by
    intro l hl
    by_contra hne
    exact Nat.find_min hfind hl hne
  have hj : ∃ j, ω k j ≠ υ k j := by
    by_contra! heq
    exact (Nat.find_spec hfind) (funext heq)
  obtain ⟨j, hj⟩ := hj
  exact ⟨j, (mul_le_mul_of_nonneg_left (width_antitone hkn) (by norm_num)).trans
    (coordinate_gap_of_bit hprefix (cell_antitone ω hkn hx) (cell_antitone υ hkn hy) j hj)⟩


abbrev Word (n : ℕ) := Fin n → Corner

def extendWord {n : ℕ} (w : Word n) : Stream :=
  fun i => if hi : i < n then w ⟨i,hi⟩ else fun _ => 0

def centerBox {n : ℕ} (w : Word n) : Set Plane :=
  {x | ∀ j, origin (extendWord w) n j + 3 * width n / 8 ≤ x j ∧
    x j ≤ origin (extendWord w) n j + 5 * width n / 8}

theorem centerBox_measurable {n : ℕ} (w : Word n) : MeasurableSet (centerBox w) := by
  have he : centerBox w = ⋂ j : Fin 2,
      (fun x : Plane => x j) ⁻¹'
        Set.Icc (origin (extendWord w) n j+3*width n/8) (origin (extendWord w) n j+5*width n/8) := by
    ext x
    simp [centerBox]
  rw [he]
  exact MeasurableSet.iInter fun j => measurableSet_Icc.preimage (by fun_prop)

theorem centerBox_volume {n : ℕ} (w : Word n) :
    volume (centerBox w) = ENNReal.ofReal ((width n / 4)^2) := by
  let a : Fin 2 → ℝ := fun j => origin (extendWord w) n j + 3*width n/8
  let b : Fin 2 → ℝ := fun j => origin (extendWord w) n j + 5*width n/8
  have he : (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) ⁻¹' centerBox w = Set.Icc a b := by
    ext x
    change (∀ j, a j ≤ x j ∧ x j ≤ b j) ↔
      (∀ j, a j ≤ x j) ∧ (∀ j, x j ≤ b j)
    exact forall_and
  have him := (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
    (centerBox_measurable w).nullMeasurableSet
  rw [he, Real.volume_Icc_pi] at him
  rw [← him]
  have hab (i : Fin 2) : b i - a i = width n / 4 := by dsimp [a,b]; ring
  simp_rw [hab]
  have hw := width_pos n
  rw [Fin.prod_univ_two, ← pow_two, ← ENNReal.ofReal_pow (by positivity : 0 ≤ width n / 4)]

theorem centerBox_subset_cell {n : ℕ} (w : Word n) :
    centerBox w ⊆ cell (extendWord w) n := by
  intro x hx j
  obtain ⟨hl,hh⟩ := hx j
  exact ⟨by linarith [width_pos n], by linarith [width_pos n]⟩

noncomputable def atomDensity {n : ℕ} (w : Word n) : Plane → ℝ :=
  (centerBox w).indicator (fun _ => ((width n / 4)^2)⁻¹)

noncomputable def stageDensity (n : ℕ) (x : Plane) : ℝ :=
  width n * ∑ w : Word n, atomDensity w x

theorem atomDensity_nonneg {n : ℕ} (w : Word n) (x : Plane) : 0 ≤ atomDensity w x := by
  apply Set.indicator_nonneg
  intro y hy
  positivity

theorem stageDensity_nonneg (n : ℕ) (x : Plane) : 0 ≤ stageDensity n x := by
  unfold stageDensity
  exact mul_nonneg (width_pos n).le (Finset.sum_nonneg fun w _ => atomDensity_nonneg w x)

theorem atomDensity_integrable {n : ℕ} (w : Word n) : Integrable (atomDensity w) := by
  rw [atomDensity, integrable_indicator_iff (centerBox_measurable w)]
  exact integrableOn_const (by rw [centerBox_volume]; exact ENNReal.ofReal_ne_top)

theorem integral_atomDensity {n : ℕ} (w : Word n) :
    ∫ x, atomDensity w x = 1 := by
  have hw := width_pos n
  rw [atomDensity, integral_indicator_const _ (centerBox_measurable w), measureReal_def,
    centerBox_volume, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

theorem stageDensity_integrable (n : ℕ) : Integrable (stageDensity n) := by
  exact (integrable_finsetSum Finset.univ (fun w _ => atomDensity_integrable w)).const_mul _

theorem integral_stageDensity (n : ℕ) : ∫ x, stageDensity n x = 1 := by
  unfold stageDensity
  rw [integral_const_mul, integral_finsetSum _ (fun w _ => atomDensity_integrable w)]
  simp only [integral_atomDensity, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcard : Fintype.card (Word n) = 4^n := by simp
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, width]
  exact inv_mul_cancel₀ (by positivity)


noncomputable def radius (n : ℕ) : ℝ := 2 * width n / 5

theorem radius_pos (n : ℕ) : 0 < radius n := by
  have hw := width_pos n
  unfold radius
  positivity

theorem same_child_dist_lt {ω : Stream} {n : ℕ} {x y : Plane}
    (hx : x ∈ cell ω (n+1)) (hy : y ∈ cell ω (n+1)) :
    dist y x < radius n := by
  have hcoord (j : Fin 2) : |y j-x j| ≤ width n/4 := by
    rw [←width_succ]
    obtain ⟨hxlo,hxhi⟩ := hx j
    obtain ⟨hylo,hyhi⟩ := hy j
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hs := sameChild_distanceSq_lt (width_pos n) (hcoord 0) (hcoord 1)
  have he : dist y x ^ 2 = (y 0-x 0)^2 + (y 1-x 1)^2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [Real.dist_eq, sq_abs]
  apply lt_of_not_ge
  intro hle
  have hx := sq_le_sq.mpr (show |radius n| ≤ |dist y x| by
    simpa [abs_of_pos (radius_pos n), abs_of_nonneg dist_nonneg] using hle)
  exact (not_lt_of_ge hx) (by simpa [he,radius] using hs)

theorem different_child_dist_gt {ω υ : Stream} {n : ℕ} {x y : Plane}
    (hx : x ∈ cell ω (n+1)) (hy : y ∈ cell υ (n+1))
    (hneq : ∃ i < n+1, ω i ≠ υ i) :
    radius n < dist y x := by
  obtain ⟨j,hj⟩ := coordinate_gap_of_different_prefix hx hy hneq
  have hdj : |y j - x j| ≤ dist y x := by
    simpa [Real.dist_eq] using PiLp.dist_apply_le y x j
  unfold radius
  rw [width_succ] at hj
  linarith [width_pos n]

theorem centerBox_gap {N : ℕ} (ω : Stream) {w : Word N} {y : Plane}
    (hy : y ∈ centerBox w) : width N / 8 ≤ dist y (point ω) := by
  by_cases heq : ∀ i < N, ω i = extendWord w i
  · let j : Fin 2 := 0
    obtain ⟨hxlo,hxhi⟩ := point_in_cell ω (N+1) j
    obtain ⟨hylo,hyhi⟩ := hy j
    rw [origin_succ, width_succ, origin_eq_of_prefix heq j] at hxlo hxhi
    have ht : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
    have hc : width N / 8 ≤ |y j - point ω j| := by
      rcases ht (ω N j) with h0 | h1
      · rw [h0] at hxlo hxhi
        norm_num at hxlo hxhi
        exact (by linarith : width N / 8 ≤ y j-point ω j).trans (le_abs_self _)
      · rw [h1] at hxlo hxhi
        norm_num at hxlo hxhi
        exact (by linarith : width N / 8 ≤ -(y j-point ω j)).trans (neg_le_abs _)
    exact hc.trans (by simpa [Real.dist_eq] using PiLp.dist_apply_le y (point ω) j)
  · push Not at heq
    obtain ⟨j,hj⟩ := coordinate_gap_of_different_prefix (point_in_cell ω N)
      (centerBox_subset_cell w hy) heq
    have hd : |y j - point ω j| ≤ dist y (point ω) := by
      simpa [Real.dist_eq] using PiLp.dist_apply_le y (point ω) j
    linarith [width_pos N]

theorem card_word (n : ℕ) : Fintype.card (Word n) = 4^n := by simp

def dropWord {m k : ℕ} (w : Word (m+k)) : Word k :=
  fun j => w (Fin.natAdd m j)

def hasPrefix {m k : ℕ} (w : Word m) (v : Word (m+k)) : Prop :=
  ∀ i : Fin m, v (Fin.castAdd k i) = w i

def extendWordEquiv {m k : ℕ} (w : Word m) :
    {v : Word (m+k) // hasPrefix w v} ≃ Word k where
  toFun v := dropWord v.val
  invFun v := ⟨Fin.addCases w v, fun i => by simp⟩
  left_inv u := by
    apply Subtype.ext
    funext i
    refine Fin.addCases (m:=m) (n:=k) ?_ ?_ i
    · intro j
      simpa using (u.property j).symm
    · intro j
      simp [dropWord]
  right_inv v := by
    funext j
    simp [dropWord]

theorem count_extensions {m k : ℕ} (w : Word m) :
    Nat.card {v : Word (m+k) // hasPrefix w v} = 4^k := by
  rw [Nat.card_congr (extendWordEquiv w), Nat.card_eq_fintype_card, card_word]

theorem card_filter_extensions {m k : ℕ} (w : Word m) [DecidablePred (hasPrefix (k:=k) w)] :
    (Finset.univ.filter (hasPrefix (k:=k) w)).card = 4^k := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, count_extensions]

noncomputable def planarKernel (x y : Plane) : ℝ := (y 0 - x 0) / ‖x-y‖^2

def outside (x : Plane) (r : ℝ) : Set Plane := {y | r < ‖y-x‖}

theorem measurable_outside (x : Plane) (r : ℝ) : MeasurableSet (outside x r) := by
  exact measurableSet_lt measurable_const (by fun_prop)

theorem measurable_planarKernel (x : Plane) : Measurable (planarKernel x) := by
  unfold planarKernel
  fun_prop

theorem abs_planarKernel_le {x y : Plane} {r : ℝ}
    (hr : 0 < r) (hy : y ∈ outside x r) : |planarKernel x y| ≤ 1/r := by
  have hdist : r < ‖x-y‖ := by
    change r < ‖y-x‖ at hy
    rw [norm_sub_rev]
    exact hy
  have hpos := hr.trans hdist
  have hcoord : |y 0 - x 0| ≤ ‖x-y‖ := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply, abs_sub_comm]
      using PiLp.norm_apply_le (x-y) (0 : Fin 2)
  rw [planarKernel, abs_div, abs_of_nonneg (sq_nonneg ‖x-y‖)]
  calc
    _ ≤ ‖x-y‖ / ‖x-y‖^2 := div_le_div_of_nonneg_right hcoord (sq_nonneg _)
    _ = 1 / ‖x-y‖ := by field_simp
    _ ≤ 1/r := one_div_le_one_div_of_le hr hdist.le

theorem integrable_kernel_outside {f : Plane → ℝ} (hf : Integrable f)
    (x : Plane) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y => f y * planarKernel x y) (outside x r) := by
  have hdom : IntegrableOn (fun y => (1/r)*‖f y‖) (outside x r) :=
    (hf.norm.const_mul _).integrableOn
  apply Integrable.mono' hdom
  · exact hf.aestronglyMeasurable.restrict.mul (measurable_planarKernel x).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurable_outside x r)] with y hy
    rw [norm_mul, Real.norm_eq_abs (planarKernel x y), mul_comm (1/r)]
    exact mul_le_mul_of_nonneg_left (abs_planarKernel_le hr hy) (norm_nonneg _)

theorem truncation_sub_eq_annulus {f : Plane → ℝ} (hf : Integrable f)
    (x : Plane) {lo hi : ℝ} (hl : 0 < lo) (horder : lo ≤ hi) :
    (∫ y in outside x lo, f y * planarKernel x y) -
    (∫ y in outside x hi, f y * planarKernel x y) =
      ∫ y in outside x lo \ outside x hi, f y * planarKernel x y := by
  symm
  exact setIntegral_sdiff (measurable_outside x hi)
    (integrable_kernel_outside hf x hl) (fun _ hy => horder.trans_lt hy)


open scoped Classical

theorem measurable_cell (ω : Stream) (m : ℕ) : MeasurableSet (cell ω m) := by
  have he : cell ω m = ⋂ j : Fin 2, (fun x : Plane => x j) ⁻¹'
    Set.Icc (origin ω m j) (origin ω m j + width m) := by
    ext x
    simp [cell]
  rw [he]
  exact MeasurableSet.iInter fun j => measurableSet_Icc.preimage (by fun_prop)

theorem centerBox_subset_ancestor {m N : ℕ} (hle : m ≤ N)
    {w : Word N} {ω : Stream} (h : ∀ i < m, extendWord w i = ω i) :
    centerBox w ⊆ cell ω m := by
  rw [← cell_eq_of_prefix h]
  exact (centerBox_subset_cell w).trans (cell_antitone _ hle)

theorem centerBox_disjoint_of_prefix {m N : ℕ} (hle : m ≤ N)
    {w : Word N} {ω : Stream} (h : ¬ ∀ i < m, extendWord w i = ω i) :
    Disjoint (centerBox w) (cell ω m) := by
  push Not at h
  refine Set.disjoint_left.mpr fun y hy hy' => ?_
  obtain ⟨j,hj⟩ := coordinate_gap_of_different_prefix
    (cell_antitone _ hle (centerBox_subset_cell w hy)) hy' h
  simp at hj
  linarith [width_pos m]

theorem setIntegral_atomDensity_cell {N m : ℕ} (h : m ≤ N) (ω : Stream) (w : Word N) :
    (∫ y in cell ω m, atomDensity w y) =
      if (∀ i < m, extendWord w i = ω i) then 1 else 0 := by
  split_ifs with hp
  · rw [← integral_atomDensity w]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact Set.indicator_of_notMem (fun hbox => hy (centerBox_subset_ancestor h hp hbox)) _
  · have hd := centerBox_disjoint_of_prefix h (w:=w) (ω:=ω) hp
    have he : (fun y : Plane => atomDensity w y) =ᶠ[ae (volume.restrict (cell ω m))] 0 := by
      filter_upwards [ae_restrict_mem (measurable_cell ω m)] with y hy
      exact Set.indicator_of_notMem (fun hbox => Set.disjoint_left.mp hd hbox hy) _
    simpa using integral_congr_ae he

def restrictWord (ω : Stream) (m : ℕ) : Word m := fun i => ω i.val

theorem hasPrefix_iff {m k : ℕ} (ω : Stream) (w : Word (m+k)) :
    hasPrefix (restrictWord ω m) w ↔ ∀ i < m, extendWord w i = ω i := by
  constructor
  · intro h i hi
    have hin : i < m+k := by omega
    simpa [extendWord, hin, restrictWord] using h ⟨i,hi⟩
  · intro h i
    have hin : i.val < m+k := by have := i.isLt; omega
    have hi' : (⟨i.val,hin⟩ : Fin (m+k)) = Fin.castAdd k i := Fin.ext rfl
    simpa only [extendWord, dif_pos hin, hi', restrictWord] using h i.val i.isLt

theorem setIntegral_stageDensity_cell {m N : ℕ} (h : m ≤ N) (ω : Stream) :
    ∫ y in cell ω m, stageDensity N y = width m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold stageDensity
  rw [integral_const_mul, integral_finsetSum _ (fun w _ => (atomDensity_integrable w).integrableOn)]
  simp_rw [setIntegral_atomDensity_cell h, ← hasPrefix_iff]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_extensions, Nat.cast_pow, Nat.cast_ofNat]
  unfold width
  rw [pow_add]
  field_simp

theorem stageDensity_zero {N : ℕ} {y : Plane} (h : ∀ w : Word N, y ∉ centerBox w) :
    stageDensity N y = 0 := by
  unfold stageDensity
  simp [atomDensity, h]


theorem outside_iff_not_cell {n N : ℕ} (h : n+1 ≤ N) (ω : Stream) {w : Word N} {y : Plane}
    (hy : y ∈ centerBox w) :
    y ∈ outside (point ω) (radius n) ↔ y ∉ cell ω (n+1) := by
  constructor
  · intro ho hc
    have hd := same_child_dist_lt (point_in_cell ω (n+1)) hc
    change radius n < ‖y-point ω‖ at ho
    rw [dist_eq_norm] at hd
    exact (not_lt_of_ge hd.le) ho
  · intro hn
    have hneq : ¬ ∀ i < n+1, extendWord w i = ω i :=
      fun hm => hn (centerBox_subset_ancestor h hm hy)
    push Not at hneq
    have hd := different_child_dist_gt (point_in_cell ω (n+1))
      (cell_antitone _ h (centerBox_subset_cell w hy))
      (by obtain ⟨i,hi,he⟩ := hneq; exact ⟨i,hi,Ne.symm he⟩)
    exact hd

theorem stageKernel_integrable (ω : Stream) (N : ℕ) :
    Integrable (fun y => stageDensity N y * planarKernel (point ω) y) := by
  let ρ := width N / 16
  have hρ : 0 < ρ := by have := width_pos N; dsimp [ρ]; positivity
  have hf := stageDensity_integrable N
  apply Integrable.mono' (hf.norm.const_mul (1/ρ))
  · exact hf.aestronglyMeasurable.mul (measurable_planarKernel (point ω)).aestronglyMeasurable
  · filter_upwards with y
    by_cases h : ∃ w : Word N, y ∈ centerBox w
    · obtain ⟨w,hw⟩ := h
      have ho : y ∈ outside (point ω) ρ := by
        change ρ < ‖y-point ω‖
        rw [← dist_eq_norm]
        exact (by dsimp [ρ]; linarith [width_pos N] : ρ < width N / 8).trans_le
          (centerBox_gap ω hw)
      rw [norm_mul, Real.norm_eq_abs (planarKernel (point ω) y), mul_comm (1/ρ)]
      exact mul_le_mul_of_nonneg_left (abs_planarKernel_le hρ ho) (norm_nonneg _)
    · rw [stageDensity_zero (not_exists.mp h)]
      simp

theorem integral_outside_eq_cellCompl {n N : ℕ} (h : n+1 ≤ N) (ω : Stream) :
    (∫ y in outside (point ω) (radius n), stageDensity N y * planarKernel (point ω) y) =
      ∫ y in (cell ω (n+1))ᶜ, stageDensity N y * planarKernel (point ω) y := by
  rw [← integral_indicator (measurable_outside _ _), ← integral_indicator (measurable_cell ω _).compl]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hs : ∃ w : Word N, y ∈ centerBox w
  · obtain ⟨w,hw⟩ := hs
    have he := outside_iff_not_cell h ω hw
    by_cases hy : y ∈ outside (point ω) (radius n)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (he.mp hy)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (fun hhy => hy (he.mpr hhy))]
  · have hz := stageDensity_zero (not_exists.mp hs)
    simp only [Set.indicator_apply, hz, zero_mul, ite_self]

theorem stageTruncation_diff_cells {n N : ℕ} (h : n+2 ≤ N) (ω : Stream) :
    (∫ y in outside (point ω) (radius (n+1)), stageDensity N y * planarKernel (point ω) y) -
    (∫ y in outside (point ω) (radius n), stageDensity N y * planarKernel (point ω) y) =
      ∫ y in cell ω (n+1) \ cell ω (n+2), stageDensity N y * planarKernel (point ω) y := by
  have h₀ : n+1 ≤ N := by omega
  rw [integral_outside_eq_cellCompl h, integral_outside_eq_cellCompl h₀,
    setIntegral_compl (measurable_cell ω _) (stageKernel_integrable ω N),
    setIntegral_compl (measurable_cell ω _) (stageKernel_integrable ω N),
    setIntegral_sdiff (measurable_cell ω _) (stageKernel_integrable ω N).integrableOn
      (cell_succ_subset ω (n+1))]
  ring


def cornerOf (a b : Fin 2) : Corner := fun j => if j=0 then a else b

@[simp] theorem cornerOf_zero (a b : Fin 2) : cornerOf a b 0 = a := by simp [cornerOf]
@[simp] theorem cornerOf_one (a b : Fin 2) : cornerOf a b 1 = b := by simp [cornerOf]

def sibling (ω : Stream) (m : ℕ) (a b : Fin 2) : Stream :=
  Function.update ω m (cornerOf a b)

theorem sibling_prefix (ω : Stream) (m : ℕ) (a b : Fin 2) {i : ℕ} (hi : i < m) :
    sibling ω m a b i = ω i :=
  Function.update_of_ne (ne_of_lt hi) _ _

@[simp] theorem sibling_bit (ω : Stream) (m : ℕ) (a b : Fin 2) :
    sibling ω m a b m = cornerOf a b := Function.update_self _ _ _

theorem sibling_parent (ω : Stream) (m : ℕ) (a b : Fin 2) :
    cell (sibling ω m a b) (m+1) ⊆ cell ω m := by
  rw [← cell_eq_of_prefix (fun i hi => sibling_prefix ω m a b hi)]
  exact cell_succ_subset _ _

theorem planarKernel_eq_horizontalKernel (x y : Plane) :
    planarKernel x y = horizontalKernel (y 0-x 0) (y 1-x 1) := by
  have h : ‖x-y‖^2 = (y 0-x 0)^2+(y 1-x 1)^2 := by
    rw [norm_sub_rev, ← dist_eq_norm, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [Real.dist_eq, sq_abs]
  simp [planarKernel,horizontalKernel,h]

theorem child_coordinate_bounds {ω u : Stream} {m : ℕ} {x : Plane}
    (hprefix : ∀ i < m, u i = ω i) (hx : x ∈ cell u (m+1)) (j : Fin 2) :
    origin ω m j + 3*((u m j).val : ℝ)*width (m+1) ≤ x j ∧
      x j ≤ origin ω m j + 3*((u m j).val : ℝ)*width (m+1) + width (m+1) := by
  simpa only [origin_succ, origin_eq_of_prefix hprefix j] using hx j

theorem left_child_bounds {ω u : Stream} {m : ℕ} {x : Plane}
    (hprefix : ∀ i < m, u i = ω i) (hx : x ∈ cell u (m+1))
    {j : Fin 2} (hj : u m j = 0) :
    origin ω m j ≤ x j ∧ x j ≤ origin ω m j + width m / 4 := by
  simpa only [hj, Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero, width_succ]
    using child_coordinate_bounds hprefix hx j

theorem right_child_bounds {ω u : Stream} {m : ℕ} {x : Plane}
    (hprefix : ∀ i < m, u i = ω i) (hx : x ∈ cell u (m+1))
    {j : Fin 2} (hj : u m j = 1) :
    origin ω m j + 3*width m/4 ≤ x j ∧ x j ≤ origin ω m j + width m := by
  obtain ⟨hl,hr⟩ := child_coordinate_bounds hprefix hx j
  rw [hj, width_succ] at hl hr
  norm_num at hl hr
  exact ⟨by linarith,by linarith⟩

theorem abs_coordinate_sub_le_parent {ω : Stream} {m : ℕ} {x y : Plane}
    (hx : x ∈ cell ω m) (hy : y ∈ cell ω m) (j : Fin 2) :
    |y j-x j| ≤ width m := by
  obtain ⟨hxlo,hxhi⟩ := hx j
  obtain ⟨hylo,hyhi⟩ := hy j
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem lower_rightSameRow {ω : Stream} {m : ℕ} {y : Plane}
    (hbit : ω m = cornerOf 0 0) (hy : y ∈ cell (sibling ω m 1 0) (m+1)) :
    4 / (5*width m) ≤ planarKernel (point ω) y := by
  let x := point ω
  have hx : x ∈ cell ω (m+1) := point_in_cell ω _
  obtain ⟨x0l,x0h⟩ := left_child_bounds (fun _ _ => rfl) hx (j:=0) (by simp [hbit])
  obtain ⟨x1l,x1h⟩ := left_child_bounds (fun _ _ => rfl) hx (j:=1) (by simp [hbit])
  obtain ⟨y0l,y0h⟩ := right_child_bounds (fun _ hi => sibling_prefix ω m 1 0 hi)
    hy (j:=0) (by simp)
  obtain ⟨y1l,y1h⟩ := left_child_bounds (fun _ hi => sibling_prefix ω m 1 0 hi)
    hy (j:=1) (by simp)
  rw [show point ω = x from rfl, planarKernel_eq_horizontalKernel]
  exact rightSameRow (width_pos m) (by linarith) (by linarith)
    (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem lower_rightOtherRow {ω : Stream} {m : ℕ} {y : Plane}
    (hbit : ω m = cornerOf 0 0) (hy : y ∈ cell (sibling ω m 1 1) (m+1)) :
    1 / (4*width m) ≤ planarKernel (point ω) y := by
  let x := point ω
  have hx : x ∈ cell ω (m+1) := point_in_cell ω _
  obtain ⟨x0l,x0h⟩ := left_child_bounds (fun _ _ => rfl) hx (j:=0) (by simp [hbit])
  obtain ⟨y0l,y0h⟩ := right_child_bounds (fun _ hi => sibling_prefix ω m 1 1 hi)
    hy (j:=0) (by simp)
  rw [show point ω = x from rfl, planarKernel_eq_horizontalKernel]
  exact rightOtherRow (width_pos m) (by linarith) (by linarith)
    (abs_coordinate_sub_le_parent (cell_succ_subset ω m hx) (sibling_parent ω m 1 1 hy) 1)

theorem lower_leftOtherRow {ω : Stream} {m : ℕ} {y : Plane}
    (hbit : ω m = cornerOf 0 0) (hy : y ∈ cell (sibling ω m 0 1) (m+1)) :
    -1 / width m ≤ planarKernel (point ω) y := by
  let x := point ω
  have hx : x ∈ cell ω (m+1) := point_in_cell ω _
  obtain ⟨x0l,x0h⟩ := left_child_bounds (fun _ _ => rfl) hx (j:=0) (by simp [hbit])
  obtain ⟨x1l,x1h⟩ := left_child_bounds (fun _ _ => rfl) hx (j:=1) (by simp [hbit])
  obtain ⟨y0l,y0h⟩ := left_child_bounds (fun _ hi => sibling_prefix ω m 0 1 hi)
    hy (j:=0) (by simp)
  obtain ⟨y1l,y1h⟩ := right_child_bounds (fun _ hi => sibling_prefix ω m 0 1 hi)
    hy (j:=1) (by simp)
  rw [show point ω = x from rfl, planarKernel_eq_horizontalKernel]
  exact leftOtherRow (width_pos m) (by linarith) ((by linarith : width m/2 ≤ y 1-x 1).trans (le_abs_self _))


theorem cell_disjoint_of_prefix {u v : Stream} {m : ℕ}
    (h : ∃ i < m, u i ≠ v i) : Disjoint (cell u m) (cell v m) := by
  rw [Set.disjoint_left]
  intro y hy hv
  obtain ⟨j,hj⟩ := coordinate_gap_of_different_prefix hy hv h
  simp at hj
  linarith [width_pos m]

theorem corner_coords (c : Corner) : c = cornerOf (c 0) (c 1) := by
  funext i
  fin_cases i <;> simp

theorem sibling_disjoint {ω : Stream} {m : ℕ} {a b c d : Fin 2}
    (h : cornerOf a b ≠ cornerOf c d) :
    Disjoint (cell (sibling ω m a b) (m+1)) (cell (sibling ω m c d) (m+1)) :=
  cell_disjoint_of_prefix ⟨m,Nat.lt_succ_self _,by simpa only [sibling_bit] using h⟩

def siblings (ω : Stream) (m : ℕ) : Set Plane :=
  (cell (sibling ω m 1 0) (m+1) ∪ cell (sibling ω m 1 1) (m+1)) ∪
    cell (sibling ω m 0 1) (m+1)

theorem siblings_measurable (ω : Stream) (m : ℕ) : MeasurableSet (siblings ω m) :=
  ((measurable_cell _ _).union (measurable_cell _ _)).union (measurable_cell _ _)

theorem siblings_subset_shell {ω : Stream} {m : ℕ} (hbit : ω m = cornerOf 0 0) :
    siblings ω m ⊆ cell ω m \ cell ω (m+1) := by
  have incl (a b : Fin 2) (hc : cornerOf a b ≠ cornerOf 0 0)
      {y : Plane} (hy : y ∈ cell (sibling ω m a b) (m+1)) :
      y ∈ cell ω m \ cell ω (m+1) := by
    refine ⟨sibling_parent ω m a b hy, ?_⟩
    have hd : Disjoint (cell (sibling ω m a b) (m+1)) (cell ω (m+1)) := by
      apply cell_disjoint_of_prefix
      exact ⟨m,Nat.lt_succ_self _,by simpa only [sibling_bit,hbit] using hc⟩
    exact Set.disjoint_left.mp hd hy
  intro y hy
  rcases hy with (hy|hy)|hy
  · exact incl 1 0 (by decide) hy
  · exact incl 1 1 (by decide) hy
  · exact incl 0 1 (by decide) hy

theorem shell_support_subset_siblings {ω : Stream} {m N : ℕ} (hN : m+1 ≤ N)
    (hbit : ω m = cornerOf 0 0) {y : Plane} (hy : y ∈ cell ω m \ cell ω (m+1))
    {w : Word N} (hw : y ∈ centerBox w) :
    y ∈ siblings ω m := by
  have hp : ∀ i < m, extendWord w i = ω i := by
    by_contra h
    exact Set.disjoint_left.mp (centerBox_disjoint_of_prefix (by omega) h) hw hy.1
  let a := extendWord w m 0
  let b := extendWord w m 1
  have hab : extendWord w m = cornerOf a b := corner_coords _
  have hyS : y ∈ cell (sibling ω m a b) (m+1) := by
    apply centerBox_subset_ancestor hN _ hw
    intro i hi
    by_cases hm : i=m
    · subst i
      rwa [sibling_bit]
    · rw [sibling_prefix ω m a b (by omega : i < m)]
      exact hp i (by omega)
  have hab0 : ¬ (a=0 ∧ b=0) := by
    rintro ⟨h0,h1⟩
    apply hy.2
    apply centerBox_subset_ancestor hN _ hw
    intro i hi
    by_cases hm : i=m
    · subst i
      simpa only [hbit,h0,h1] using hab
    · exact hp i (by omega)
  have cases : ∀ a b : Fin 2, ¬ (a=0 ∧ b=0) →
      (a=1 ∧ b=0) ∨ (a=1 ∧ b=1) ∨ (a=0 ∧ b=1) := by decide
  rcases cases a b hab0 with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact Or.inl (Or.inl (by simpa only [ha,hb] using hyS))
  · exact Or.inl (Or.inr (by simpa only [ha,hb] using hyS))
  · exact Or.inr (by simpa only [ha,hb] using hyS)

theorem integral_shell_eq_siblings {ω : Stream} {m N : ℕ} (hN : m+1 ≤ N)
    (hbit : ω m = cornerOf 0 0) :
    (∫ y in cell ω m \ cell ω (m+1), stageDensity N y * planarKernel (point ω) y) =
      ∫ y in siblings ω m, stageDensity N y * planarKernel (point ω) y := by
  rw [← integral_indicator ((measurable_cell ω m).diff (measurable_cell ω (m+1))),
    ← integral_indicator (siblings_measurable ω m)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : ∃ w : Word N, y ∈ centerBox w
  · obtain ⟨w,hw⟩ := h
    by_cases hy : y ∈ cell ω m \ cell ω (m+1)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem
        (shell_support_subset_siblings hN hbit hy hw)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem
        (fun h' => hy (siblings_subset_shell hbit h'))]
  · simp only [Set.indicator_apply, stageDensity_zero (not_exists.mp h), zero_mul, ite_self]

theorem integral_siblings_split (ω : Stream) (m N : ℕ) :
    (∫ y in siblings ω m, stageDensity N y * planarKernel (point ω) y) =
      (∫ y in cell (sibling ω m 1 0) (m+1), stageDensity N y * planarKernel (point ω) y) +
      (∫ y in cell (sibling ω m 1 1) (m+1), stageDensity N y * planarKernel (point ω) y) +
      (∫ y in cell (sibling ω m 0 1) (m+1), stageDensity N y * planarKernel (point ω) y) := by
  have hf := stageKernel_integrable ω N
  have h₁ : Disjoint (cell (sibling ω m 1 0) (m+1)) (cell (sibling ω m 1 1) (m+1)) :=
    sibling_disjoint (by decide)
  have h₂ : Disjoint (cell (sibling ω m 1 0) (m+1)) (cell (sibling ω m 0 1) (m+1)) :=
    sibling_disjoint (by decide)
  have h₃ : Disjoint (cell (sibling ω m 1 1) (m+1)) (cell (sibling ω m 0 1) (m+1)) :=
    sibling_disjoint (by decide)
  unfold siblings
  rw [setIntegral_union (h₂.union_left h₃) (measurable_cell _ _) hf.integrableOn hf.integrableOn,
    setIntegral_union h₁ (measurable_cell _ _) hf.integrableOn hf.integrableOn]

theorem integral_cell_lower {ω u : Stream} {m N : ℕ} (hN : m ≤ N) {k : ℝ}
    (hk : ∀ y ∈ cell u m, k ≤ planarKernel (point ω) y) :
    width m*k ≤ ∫ y in cell u m, stageDensity N y * planarKernel (point ω) y := by
  have h := setIntegral_mono_on
    ((stageDensity_integrable N).mul_const k).integrableOn
    (stageKernel_integrable ω N).integrableOn
    (measurable_cell u m)
    (fun y hy => mul_le_mul_of_nonneg_left (hk y hy) (stageDensity_nonneg N y))
  simpa only [integral_mul_const, setIntegral_stageDensity_cell hN] using h

theorem stageShell_lower {ω : Stream} {m N : ℕ} (hN : m+1 ≤ N)
    (hbit : ω m = cornerOf 0 0) :
    1/80 ≤ ∫ y in cell ω m \ cell ω (m+1), stageDensity N y * planarKernel (point ω) y := by
  rw [integral_shell_eq_siblings hN hbit, integral_siblings_split]
  apply siblingContribution (width_pos m)
  · rw [←width_succ]
    exact integral_cell_lower hN fun y hy => lower_rightSameRow hbit hy
  · rw [←width_succ]
    exact integral_cell_lower hN fun y hy => lower_rightOtherRow hbit hy
  · rw [←width_succ]
    exact integral_cell_lower hN fun y hy => lower_leftOtherRow hbit hy


noncomputable def stageTruncation (ω : Stream) (N n : ℕ) : ℝ :=
  ∫ y in outside (point ω) (radius n), stageDensity N y * planarKernel (point ω) y

theorem stageTruncation_step_lower {n N : ℕ} (h : n+2 ≤ N) (ω : Stream)
    (hb : ω (n+1) = cornerOf 0 0) :
    1/80 ≤ stageTruncation ω N (n+1) - stageTruncation ω N n := by
  unfold stageTruncation
  rw [stageTruncation_diff_cells h]
  exact stageShell_lower h hb

theorem stageTruncation_block_lower {n k N : ℕ} (h : n+k+1 ≤ N) (ω : Stream)
    (hb : ∀ j < k, ω (n+1+j) = cornerOf 0 0) :
    (k : ℝ)/80 ≤ stageTruncation ω N (n+k) - stageTruncation ω N n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hi := ih (by omega) (fun j hj => hb j (by omega))
    have he : ω (n+k+1) = cornerOf 0 0 := by simpa only [add_right_comm] using hb k (by omega)
    have ht := stageTruncation_step_lower (n:=n+k) (by omega : n+k+2≤N) ω he
    push_cast
    rw [show n + (k+1) = n+k+1 by omega]
    linarith

theorem radius_antitone : Antitone radius := by
  intro t u h
  have hw := width_antitone h
  unfold radius
  linarith

theorem radius_lt_box_gap {J n : ℕ} (hn : J+1 ≤ n) : radius n < width J/8 := by
  apply lt_of_le_of_lt (radius_antitone hn)
  unfold radius
  rw [width_succ]
  linarith [width_pos J]

theorem stageTruncation_eq_integral_of_lt_gap {J n : ℕ} (ω : Stream)
    (hn : radius n < width J/8) :
    stageTruncation ω J n = ∫ y, stageDensity J y * planarKernel (point ω) y := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have h : ∀ w : Word J, y ∉ centerBox w := by
    intro w hw
    apply hy
    change radius n < ‖y-point ω‖
    rw [← dist_eq_norm]
    exact hn.trans_le (centerBox_gap ω hw)
  rw [stageDensity_zero h, zero_mul]

theorem old_stageTruncation_diff_zero {J n k : ℕ} (hn : J+1 ≤ n) (ω : Stream) :
    stageTruncation ω J (n+k) - stageTruncation ω J n = 0 := by
  rw [stageTruncation_eq_integral_of_lt_gap ω (radius_lt_box_gap (by omega : J+1 ≤ n+k)),
    stageTruncation_eq_integral_of_lt_gap ω (radius_lt_box_gap hn), sub_self]


open scoped NNReal

variable {X : Type*} [MeasurableSpace X]

noncomputable def mixMeasure (ν : ℕ → Measure X) (a : ℕ → ℝ≥0) : Measure X :=
  Measure.sum fun n => (a n : ℝ≥0∞) • ν n

theorem mixMeasure_finite (ν : ℕ → Measure X) [∀ n, IsProbabilityMeasure (ν n)]
    (a : ℕ → ℝ≥0) (ha : Summable a) : IsFiniteMeasure (mixMeasure ν a) := by
  constructor
  rw [mixMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mpr ha)

theorem mixMeasure_ac {μ : Measure X} (ν : ℕ → Measure X) (a : ℕ → ℝ≥0)
    (hν : ∀ n, ν n ≪ μ) : mixMeasure ν a ≪ μ :=
  Measure.absolutelyContinuous_sum_left (fun n => Measure.smul_absolutelyContinuous.trans (hν n))

theorem hasSum_integral_mix (ν : ℕ → Measure X) (a : ℕ → ℝ≥0)
    {g : X → ℝ} (hg : Integrable g (mixMeasure ν a)) :
    HasSum (fun n => (a n : ℝ) * ∫ x, g x ∂ν n) (∫ x, g x ∂mixMeasure ν a) := by
  have hs := hasSum_integral_measure hg
  simpa [integral_smul_measure, NNReal.smul_def, smul_eq_mul, mixMeasure] using hs

theorem hasSum_setIntegral_mix (ν : ℕ → Measure X) (a : ℕ → ℝ≥0) (s : Set X)
    (hs : MeasurableSet s) {g : X → ℝ} (hg : IntegrableOn g s (mixMeasure ν a)) :
    HasSum (fun n => (a n : ℝ) * ∫ x in s, g x ∂ν n)
      (∫ x in s, g x ∂mixMeasure ν a) := by
  simpa only [integral_indicator hs] using
    hasSum_integral_mix ν a ((integrable_indicator_iff hs).2 hg)

theorem density_of_mix {μ : Measure X} [SigmaFinite μ]
    (ν : ℕ → Measure X) [∀ n, IsProbabilityMeasure (ν n)]
    (a : ℕ → ℝ≥0) (ha : Summable a) (hν : ∀ n, ν n ≪ μ) :
    ∃ f : X → ℝ, Integrable f μ ∧
      ∀ (s : Set X) (g : X → ℝ), MeasurableSet s →
        (∫ x in s, f x * g x ∂μ) = ∫ x in s, g x ∂mixMeasure ν a := by
  haveI := mixMeasure_finite ν a ha
  refine ⟨fun x => ((mixMeasure ν a).rnDeriv μ x).toReal, Measure.integrable_toReal_rnDeriv, ?_⟩
  intro s g hs
  exact setIntegral_toReal_rnDeriv_mul (mixMeasure_ac ν a hν) hs


noncomputable def stageMeasure (N : ℕ) : Measure Plane :=
  volume.withDensity fun y => ENNReal.ofReal (stageDensity N y)

instance (N : ℕ) : IsProbabilityMeasure (stageMeasure N) := by
  constructor
  rw [stageMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (stageDensity_integrable N)
      (ae_of_all _ (stageDensity_nonneg N)), integral_stageDensity]
  simp

theorem stageMeasure_ac (N : ℕ) : stageMeasure N ≪ volume :=
  withDensity_absolutelyContinuous volume _

theorem stageMeasure_integral (N : ℕ) (g : Plane → ℝ) {s : Set Plane} (hs : MeasurableSet s) :
    (∫ y in s, g y ∂stageMeasure N) = ∫ y in s, stageDensity N y * g y := by
  unfold stageMeasure
  have hm := (stageDensity_integrable N).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have ht : ∀ᵐ y ∂volume.restrict s, ENNReal.ofReal (stageDensity N y) < ⊤ :=
    ae_of_all _ (fun y => ENNReal.ofReal_lt_top)
  simpa [smul_eq_mul, ENNReal.toReal_ofReal, stageDensity_nonneg] using
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hm.restrict ht g hs

theorem integrableOn_kernel_finite (μ : Measure Plane) [IsFiniteMeasure μ]
    (x : Plane) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (planarKernel x) (outside x r) μ := by
  apply Integrable.mono' (integrable_const (1/r))
  · exact (measurable_planarKernel x).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurable_outside x r)] with y hy
    simpa only [Real.norm_eq_abs] using abs_planarKernel_le hr hy

noncomputable def truncationOf (f : Plane → ℝ) (ω : Stream) (n : ℕ) : ℝ :=
  ∫ y in outside (point ω) (radius n), f y * planarKernel (point ω) y

theorem exists_mixed_truncations (D : ℕ → ℕ) (a : ℕ → ℝ≥0) (ha : Summable a) :
    ∃ f : Plane → ℝ, Integrable f ∧
      ∀ ω n, HasSum (fun t => (a t : ℝ)*stageTruncation ω (D t) n) (truncationOf f ω n) := by
  let ν := fun n => stageMeasure (D n)
  letI : ∀ n, IsProbabilityMeasure (ν n) := fun _ => inferInstance
  obtain ⟨f,hf,he⟩ := density_of_mix (μ:=volume) ν a ha (fun n => stageMeasure_ac (D n))
  refine ⟨f,hf,?_⟩
  intro ω n
  letI := mixMeasure_finite ν a ha
  let s := outside (point ω) (radius n)
  have hsm : MeasurableSet s := measurable_outside _ _
  have hm := hasSum_setIntegral_mix ν a s hsm
    (integrableOn_kernel_finite (mixMeasure ν a) (point ω) (radius_pos n))
  rw [truncationOf, he s (planarKernel (point ω)) hsm]
  have h (t : ℕ) : (∫ y in s, planarKernel (point ω) y ∂ν t) = stageTruncation ω (D t) n :=
    stageMeasure_integral (D t) _ hsm
  simpa only [h] using hm


open ProbabilityTheory

noncomputable def blockMeasure (k : ℕ) : Measure (Fin k → Corner) :=
  Measure.infinitePi (fun _ : Fin k => cornerMeasure)

noncomputable def blocksMeasure (k : ℕ) : Measure (ℕ → Fin k → Corner) :=
  Measure.infinitePi (fun _ : ℕ => blockMeasure k)

instance (k : ℕ) : IsProbabilityMeasure (blockMeasure k) := by
  unfold blockMeasure; infer_instance

instance (k : ℕ) : IsProbabilityMeasure (blocksMeasure k) := by
  unfold blocksMeasure; infer_instance

def zeroBlock (k : ℕ) : Fin k → Corner := fun _ _ => 0

def zeroBlockEvent (k n : ℕ) : Set (ℕ → Fin k → Corner) :=
  {u | u n = zeroBlock k}

theorem zeroBlockEvent_measurable (k n : ℕ) : MeasurableSet (zeroBlockEvent k n) :=
  (measurableSet_singleton _).preimage (measurable_pi_apply n)

theorem blockMeasure_zeroBlock (k : ℕ) :
    blockMeasure k {zeroBlock k} = ((4 : ℝ≥0∞)⁻¹)^k := by
  unfold blockMeasure
  rw [Measure.infinitePi_singleton_of_fintype]
  simp [cornerMeasure]

theorem zeroBlockEvent_mass (k n : ℕ) :
    blocksMeasure k (zeroBlockEvent k n) = blockMeasure k {zeroBlock k} := by
  unfold blocksMeasure zeroBlockEvent
  change Measure.infinitePi (fun _ : ℕ => blockMeasure k)
    ((fun u : ℕ → Fin k → Corner => u n) ⁻¹' {zeroBlock k}) = _
  rw [← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton _),
    Measure.infinitePi_map_eval]

theorem zeroBlockEvent_indep (k : ℕ) : iIndepSet (zeroBlockEvent k) (blocksMeasure k) := by
  rw [iIndepSet_iff_meas_biInter (zeroBlockEvent_measurable k)]
  intro s
  have h : (⋂ n ∈ s, zeroBlockEvent k n) = (s : Set ℕ).pi (fun _ => {zeroBlock k}) := by
    ext u
    simp [zeroBlockEvent, Set.mem_pi]
  rw [h]
  simp_rw [zeroBlockEvent_mass]
  exact Measure.infinitePi_pi (fun _ : ℕ => blockMeasure k)
    (fun _ _ => measurableSet_singleton _)

theorem ae_zero_blocks (k : ℕ) : ∀ᵐ u ∂blocksMeasure k, ∃ᶠ n in atTop, u n = zeroBlock k := by
  have hdiv : (∑' n : ℕ, blocksMeasure k (zeroBlockEvent k n)) = ⊤ := by
    simp_rw [zeroBlockEvent_mass, blockMeasure_zeroBlock]
    apply ENNReal.tsum_const_eq_top_of_ne_zero
    exact pow_ne_zero _ (by simp)
  have hm : blocksMeasure k (limsup (zeroBlockEvent k) atTop) = 1 :=
    measure_limsup_eq_one (zeroBlockEvent_measurable k) (zeroBlockEvent_indep k) hdiv
  have ha : limsup (zeroBlockEvent k) atTop ∈ ae (blocksMeasure k) :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup (zeroBlockEvent_measurable k))).mpr hm
  change ∀ᵐ u ∂blocksMeasure k, u ∈ limsup (zeroBlockEvent k) atTop at ha
  filter_upwards [ha] with u hu
  have hf : ∃ᶠ n in atTop, u ∈ zeroBlockEvent k n :=
    mem_limsup_iff_frequently_mem.mp hu
  exact hf

noncomputable def groupIntoBlocks (k : ℕ) [NeZero k] : Stream ≃ᵐ (ℕ → Fin k → Corner) :=
  (MeasurableEquiv.piCongrLeft (fun _ : ℕ × Fin k => Corner) (Nat.divModEquiv k)).trans
    (MeasurableEquiv.curry ℕ (Fin k) Corner)

theorem groupIntoBlocks_apply (k : ℕ) [NeZero k] (ω : Stream) (n : ℕ) (j : Fin k) :
    groupIntoBlocks k ω n j = ω (n*k + j.val) := by
  simp [groupIntoBlocks, MeasurableEquiv.curry, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
    Nat.divModEquiv]

theorem groupIntoBlocks_map (k : ℕ) [NeZero k] :
    streamMeasure.map (groupIntoBlocks k) = blocksMeasure k := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : ℕ × Fin k => Corner) (Nat.divModEquiv k)
  let c := MeasurableEquiv.curry ℕ (Fin k) Corner
  change streamMeasure.map (c ∘ e) = blocksMeasure k
  rw [← Measure.map_map c.measurable e.measurable]
  have he : streamMeasure.map e =
      Measure.infinitePi (fun _ : ℕ × Fin k => cornerMeasure) :=
    Measure.infinitePi_map_piCongrLeft (fun _ : ℕ × Fin k => cornerMeasure) (Nat.divModEquiv k)
  rw [he]
  exact Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin k) => cornerMeasure)

theorem ae_stream_zero_blocks (k : ℕ) [NeZero k] :
    ∀ᵐ ω ∂streamMeasure, ∃ᶠ n in atTop, ∀ j : Fin k, ω (n*k + j.val) = (fun _ => 0) := by
  have hpres : MeasurePreserving (groupIntoBlocks k) streamMeasure (blocksMeasure k) :=
    ⟨(groupIntoBlocks k).measurable, groupIntoBlocks_map k⟩
  have h := hpres.quasiMeasurePreserving.tendsto_ae.eventually (ae_zero_blocks k)
  filter_upwards [h] with ω hω
  exact hω.mono fun n hn j =>
    (groupIntoBlocks_apply k ω n j).symm.trans (congrFun hn j)


def goodBefore (k start cutoff : ℕ) : Set Stream :=
  {ω | ∃ n, n ≤ cutoff ∧ start ≤ n*k ∧
    ∀ j : Fin k, ω (n*k + j.val) = (fun _ => 0)}

theorem measurable_goodBefore (k start cutoff : ℕ) : MeasurableSet (goodBefore k start cutoff) := by
  have h : goodBefore k start cutoff = ⋃ n : ℕ,
      if n ≤ cutoff ∧ start ≤ n*k then ⋂ j : Fin k,
        (fun ω : Stream => ω (n*k + j.val)) ⁻¹' ({fun _ => 0} : Set Corner) else ∅ := by
    ext ω
    simp only [goodBefore, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter]
    apply exists_congr
    intro n
    split_ifs <;> simp_all
  rw [h]
  apply MeasurableSet.iUnion
  intro n
  split_ifs
  · exact MeasurableSet.iInter fun j => (measurableSet_singleton _).preimage (measurable_pi_apply _)
  · exact MeasurableSet.empty

theorem monotone_goodBefore (k start : ℕ) : Monotone (goodBefore k start) := by
  intro a b hab ω
  rintro ⟨n, hn, hm, hb⟩
  exact ⟨n, hn.trans hab, hm, hb⟩

theorem exists_goodBefore (k start : ℕ) [NeZero k] {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ cutoff, streamMeasure ((goodBefore k start cutoff)ᶜ) < ε := by
  let bad : ℕ → Set Stream := fun c => (goodBefore k start c)ᶜ
  have hmeas : ∀ c, MeasurableSet (bad c) := fun c => (measurable_goodBefore k start c).compl
  have hant : Antitone bad := fun _ _ h => Set.compl_subset_compl.mpr (monotone_goodBefore k start h)
  have hzero : streamMeasure (⋂ c, bad c) = 0 := by
    have ha : ∀ᵐ ω ∂streamMeasure, ∃ c, ω ∈ goodBefore k start c := by
      filter_upwards [ae_stream_zero_blocks k] with ω hω
      obtain ⟨n, hn, hωn⟩ := frequently_atTop.mp hω start
      have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
      have hnk := Nat.mul_le_mul_left n hk
      exact ⟨n, n, le_rfl, hn.trans (by simpa using hnk), hωn⟩
    have heq : (⋂ c, bad c) = {ω | ¬ ∃ c, ω ∈ goodBefore k start c} := by
      ext ω
      simp [bad]
    rw [heq]
    exact ae_iff.mp ha
  have ht := tendsto_measure_iInter_atTop (μ := streamMeasure)
    (fun c => (hmeas c).nullMeasurableSet) hant ⟨0, measure_ne_top _ _⟩
  rw [hzero] at ht
  exact (ht.eventually (Iio_mem_nhds hε)).exists


theorem exists_schedule (k : ℕ → ℕ) (hk : ∀ n, 0 < k n)
    (err : ℕ → ℝ≥0∞) (hpos : ∀ n, 0 < err n) :
    ∃ start cutoff depth : ℕ → ℕ,
      start 0 = 2 ∧
      ∀ n, start (n+1) = depth n + 2 ∧
        depth n = (cutoff n+1) * k n ∧ start n ≤ cutoff n ∧
        streamMeasure ((goodBefore (k n) (start n) (cutoff n))ᶜ) < err n := by
  have h (n s : ℕ) : ∃ c, s ≤ c ∧
      streamMeasure ((goodBefore (k n) s c)ᶜ) < err n := by
    letI : NeZero (k n) := ⟨(hk n).ne'⟩
    obtain ⟨c,hc⟩ := exists_goodBefore (k n) s (hpos n)
    refine ⟨max c s, le_max_right _ _, lt_of_le_of_lt ?_ hc⟩
    exact measure_mono (Set.compl_subset_compl.mpr (monotone_goodBefore _ _ (le_max_left _ _)))
  choose nextCutoff hC hE using h
  let S : ℕ → ℕ := fun n =>
    Nat.rec 2 (fun j s => (nextCutoff j s+1) * k j + 2) n
  refine ⟨S, (fun n => nextCutoff n (S n)), (fun n => (nextCutoff n (S n)+1)*k n), rfl, ?_⟩
  intro n
  exact ⟨rfl, rfl, hC n (S n), hE n (S n)⟩

theorem good_intersection_pos (k start cutoff : ℕ → ℕ) (err : ℕ → ℝ≥0∞)
    (herr : ∀ n, streamMeasure ((goodBefore (k n) (start n) (cutoff n))ᶜ) ≤ err n)
    (hs : (∑' n, err n) < 1) :
    0 < streamMeasure (⋂ n, goodBefore (k n) (start n) (cutoff n)) := by
  let G : ℕ → Set Stream := fun n => goodBefore (k n) (start n) (cutoff n)
  have hmeas : MeasurableSet (⋂ n, G n) :=
    MeasurableSet.iInter (fun n => measurable_goodBefore (k n) (start n) (cutoff n))
  have hb : streamMeasure ((⋂ n, G n)ᶜ) < 1 := by
    rw [Set.compl_iInter]
    exact ((measure_iUnion_le (fun n => (G n)ᶜ)).trans
      (ENNReal.tsum_le_tsum herr)).trans_lt hs
  by_contra! hz
  rw [measure_compl hmeas (measure_ne_top _ _), measure_univ,
    le_antisymm hz bot_le, tsub_zero] at hb
  exact (lt_irrefl 1) hb



noncomputable def cantorMeasure : Measure Plane := streamMeasure.map point

instance : IsProbabilityMeasure cantorMeasure := by
  constructor
  rw [cantorMeasure, Measure.map_apply measurable_point MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

theorem width_eq_pow (n : ℕ) : width n = (1/4 : ℝ)^n := by
  simp [width, inv_pow, one_div]

theorem widths_small {a : ℝ} (ha : 0 < a) : ∃ n, width n < a := by
  simpa only [width_eq_pow] using exists_pow_lt_of_lt_one ha (by norm_num : (1/4 : ℝ) < 1)

theorem measure_le_of_small_diam {s : Set Plane} {n : ℕ}
    (hs : Metric.ediam s ≤ ENNReal.ofReal (width n)) :
    cantorMeasure s ≤ ENNReal.ofReal (width n) := by
  have hd : Metric.ediam (closure s) ≤ ENNReal.ofReal (width n) := by
    simpa only [Metric.ediam_closure] using hs
  apply (measure_mono subset_closure).trans
  rw [cantorMeasure, Measure.map_apply measurable_point isClosed_closure.measurableSet]
  by_cases he : (point ⁻¹' closure s).Nonempty
  · obtain ⟨ω,hω⟩ := he
    have hsub : point ⁻¹' closure s ⊆ prefixEvent ω n := by
      intro υ hυ
      change ∀ i ∈ (↑(Finset.range n) : Set ℕ), υ i ∈ ({ω i} : Set Corner)
      intro i hi
      change υ i = ω i
      by_contra hne
      have hω' : point ω ∈ closure s := hω
      have hυ' : point υ ∈ closure s := hυ
      have hxy : dist (point υ) (point ω) ≤ width n := by
        have hle := (Metric.edist_le_ediam_of_mem hυ' hω').trans hd
        rw [edist_dist] at hle
        exact (ENNReal.ofReal_le_ofReal_iff (width_pos n).le).mp hle
      obtain ⟨j,hj⟩ := coordinate_gap_of_different_prefix
        (point_in_cell ω n) (point_in_cell υ n)
        ⟨i,Finset.mem_range.mp hi,Ne.symm hne⟩
      have hj' : |point υ j - point ω j| ≤ dist (point υ) (point ω) := by
        simpa [Real.dist_eq] using PiLp.dist_apply_le (point υ) (point ω) j
      linarith [width_pos n]
    apply (measure_mono hsub).trans_eq
    rw [measure_prefixEvent, width_eq_pow, ENNReal.ofReal_pow (by norm_num)]
    norm_num [ENNReal.ofReal_div_of_pos]
  · rw [Set.not_nonempty_iff_eq_empty.mp he, measure_empty]
    exact bot_le

theorem cantorMeasure_growth {s : Set Plane} (hs : Metric.ediam s ≤ 1) :
    cantorMeasure s ≤ 4 * Metric.ediam s := by
  let d := (Metric.ediam s).toReal
  have hdtop : Metric.ediam s ≠ ⊤ := ne_of_lt (hs.trans_lt ENNReal.one_lt_top)
  have hd_eq : ENNReal.ofReal d = Metric.ediam s := ENNReal.ofReal_toReal hdtop
  have hd1 : d ≤ 1 := by
    simpa [d] using ENNReal.toReal_mono ENNReal.one_ne_top hs
  by_cases hd0 : d = 0
  · have hd_zero : Metric.ediam s = 0 := by rw [←hd_eq,hd0,ENNReal.ofReal_zero]
    rw [hd_zero, mul_zero]
    apply le_of_not_gt
    intro hq
    have hq' : 0 < (cantorMeasure s).toReal :=
      ENNReal.toReal_pos (ne_of_gt hq) (measure_ne_top _ _)
    obtain ⟨n,hn⟩ := widths_small hq'
    have h := measure_le_of_small_diam (n:=n) (by rw [hd_zero]; exact bot_le)
    have hn' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (width_pos n).le] at hn'
    linarith
  · have hdpos : 0 < d := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hd0)
    let h : ∃ t, width t < d := widths_small hdpos
    let t := Nat.find h
    have ht : width t < d := Nat.find_spec h
    have ht0 : t ≠ 0 := by
      intro ht0
      rw [ht0] at ht
      norm_num [width] at ht
      linarith
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero ht0
    have hnlt : n < t := by omega
    have hlow : d ≤ width n := le_of_not_gt (Nat.find_min h hnlt)
    have hupp : width n < 4*d := by
      rw [hn, width_succ] at ht
      linarith
    have hsmall : Metric.ediam s ≤ ENNReal.ofReal (width n) := by
      rw [←hd_eq]
      exact ENNReal.ofReal_le_ofReal hlow
    refine (measure_le_of_small_diam hsmall).trans ?_
    have h4 : ENNReal.ofReal (4:ℝ) = (4:ℝ≥0∞) := by norm_num
    rw [← hd_eq, ← h4, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
    exact ENNReal.ofReal_le_ofReal hupp.le

theorem cantorMeasure_absolutelyContinuous :
    cantorMeasure ≪ Measure.hausdorffMeasure (1 : ℝ) := by
  have h : (4 : ℝ≥0∞)⁻¹ • cantorMeasure ≤ Measure.hausdorffMeasure (1 : ℝ) := by
    apply Measure.le_hausdorffMeasure 1 _ 1 (by norm_num)
    intro s hs
    simp only [Measure.smul_apply, smul_eq_mul, ENNReal.rpow_one]
    calc
      _ ≤ (4 : ℝ≥0∞)⁻¹ * (4 * Metric.ediam s) := by gcongr; exact cantorMeasure_growth hs
      _ = Metric.ediam s := by
        rw [←mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  exact (Measure.absolutelyContinuous_smul (by norm_num : (4 : ℝ≥0∞)⁻¹ ≠ 0)).trans
    (Measure.absolutelyContinuous_of_le h)



theorem noLimit_of_jumps {g : ℝ → ℝ} {lo hi : ℕ → ℝ}
    (hlo : Tendsto lo atTop (𝓝[>] (0 : ℝ)))
    (hhi : Tendsto hi atTop (𝓝[>] (0 : ℝ)))
    (hgap : ∃ᶠ n in atTop, 1 ≤ g (lo n) - g (hi n)) :
    ¬ ∃ l : ℝ, Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 l) := by
  rintro ⟨l, hl⟩
  have hz : Tendsto (fun n => g (lo n) - g (hi n)) atTop (𝓝 (0 : ℝ)) := by
    simpa using (hl.comp hlo).sub (hl.comp hhi)
  have he : ∀ᶠ n in atTop, g (lo n) - g (hi n) < 1 :=
    hz.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨n, h₁, h₂⟩ := (hgap.and_eventually he).exists
  exact (not_lt_of_ge h₁) h₂

theorem not_ae_limit_of_jumps {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] (hμ : μ ≪ ν)
    (g : X → ℝ → ℝ)
    (h : ∀ᵐ x ∂μ, ∃ lo hi : ℕ → ℝ,
      Tendsto lo atTop (𝓝[>] (0 : ℝ)) ∧
      Tendsto hi atTop (𝓝[>] (0 : ℝ)) ∧
      ∃ᶠ n in atTop, 1 ≤ g x (lo n) - g x (hi n)) :
    ¬ (∀ᵐ x ∂ν, ∃ l : ℝ, Tendsto (g x) (𝓝[>] (0 : ℝ)) (𝓝 l)) := by
  intro hl
  have hlμ := hμ.ae_le hl
  have hfalse : ∀ᵐ _x ∂μ, False := by
    filter_upwards [h, hlμ] with x hx hxlim
    obtain ⟨lo, hi, hlo, hhi, hgap⟩ := hx
    exact noLimit_of_jumps hlo hhi hgap hxlim
  have h0 : μ Set.univ = 0 := by simpa [ae_iff] using hfalse
  rw [measure_univ] at h0
  exact one_ne_zero h0



noncomputable def convolution (f : Plane → ℝ) (x : Plane) (r : ℝ) : ℝ :=
  ∫ y in outside x r, f y * planarKernel x y

theorem tendsto_radius : Tendsto radius atTop (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall radius_pos⟩
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/4 : ℝ))
    (by norm_num : (1/4 : ℝ) < 1)
  change Tendsto (fun n => 2 * width n / 5) atTop (𝓝 0)
  simp_rw [width_eq_pow]
  simpa only [mul_zero, zero_div] using (h.const_mul (2 : ℝ)).div_const 5

theorem noLimit_goodAddress (k S C D : ℕ → ℕ) (a : ℕ → ℝ≥0)
    (hk : ∀ t, 0 < k t) (ha : ∀ t, 1 ≤ (a t : ℝ)*((k t : ℝ)/80))
    (hS0 : S 0 = 2) (hSnext : ∀ t, S (t+1) = D t + 2)
    (hDdef : ∀ t, D t = (C t+1)*k t) (hSC : ∀ t, S t ≤ C t)
    {f : Plane → ℝ}
    (hmix : ∀ ω n, HasSum (fun t => (a t : ℝ)*stageTruncation ω (D t) n) (truncationOf f ω n))
    {ω : Stream} (hgood : ω ∈ ⋂ t, goodBefore (k t) (S t) (C t)) :
    ¬ ∃ l : ℝ, Tendsto (convolution f (point ω)) (𝓝[>] (0 : ℝ)) (𝓝 l) := by
  have hsD (t : ℕ) : S t + 1 ≤ D t := by
    rw [hDdef]
    calc S t + 1 ≤ (C t + 1) * 1 := by simpa using Nat.succ_le_succ (hSC t)
         _ ≤ _ := Nat.mul_le_mul_left _ (hk t)
  have hSm : Monotone S := monotone_nat_of_le_succ fun t => by
    have h := hsD t
    rw [hSnext]
    omega
  have hDm : Monotone D := monotone_nat_of_le_succ fun t => by
    have h := hsD (t+1)
    rw [hSnext] at h
    omega
  have hSgrow (t : ℕ) : t+2 ≤ S t := by
    induction t with
    | zero => omega
    | succ t ih =>
      have h := hsD t
      rw [hSnext]
      omega
  have hG (t : ℕ) := Set.mem_iInter.mp hgood t
  choose b hbC hbS hb using hG
  let l (t : ℕ) := b t*k t - 1
  let u (t : ℕ) := l t+k t
  have hlEq (t : ℕ) : l t+1 = b t*k t := by
    have h := (hSgrow t).trans (hbS t)
    dsimp [l]
    omega
  have hlN (t : ℕ) : t ≤ l t := by
    have h := (hSgrow t).trans (hbS t)
    rw [← hlEq t] at h
    omega
  have hl_atTop : Tendsto l atTop atTop := tendsto_atTop.2 fun i =>
    (eventually_ge_atTop i).mono fun t hit => hit.trans (hlN t)
  have hu_atTop : Tendsto u atTop atTop := tendsto_atTop.2 fun i =>
    (eventually_ge_atTop i).mono fun t hit => (hit.trans (hlN t)).trans (Nat.le_add_right _ _)
  have hstep (t : ℕ) : 1 ≤ truncationOf f ω (u t) - truncationOf f ω (l t) := by
    let q (v : ℕ) := (a v : ℝ)*(stageTruncation ω (D v) (u t) - stageTruncation ω (D v) (l t))
    have hs : HasSum q (truncationOf f ω (u t) - truncationOf f ω (l t)) := by
      simpa only [q, mul_sub] using (hmix ω (u t)).sub (hmix ω (l t))
    have hn (v : ℕ) (hv : t ≤ v) : (k t : ℝ)/80 ≤
        stageTruncation ω (D v) (u t) - stageTruncation ω (D v) (l t) := by
      have hpos : (l t)+k t+1 ≤ D v := by
        have he : l t+k t+1 = (b t+1)*k t := by
          rw [Nat.add_mul, one_mul]
          have hlt := hlEq t
          omega
        rw [he]
        exact (Nat.mul_le_mul_right _ (Nat.succ_le_succ (hbC t))).trans
          ((hDdef t).ge.trans (hDm hv))
      apply stageTruncation_block_lower hpos ω
      intro j hj
      rw [hlEq t]
      exact (hb t ⟨j,hj⟩).trans (by funext i; simp [cornerOf])
    have hq (v : ℕ) : 0 ≤ q v := by
      by_cases hv : v < t
      · have he : D v + 2 ≤ S t := by
          rw [← hSnext]
          exact hSm (by omega)
        have hle := he.trans (hbS t)
        rw [← hlEq t] at hle
        unfold q u
        rw [old_stageTruncation_diff_zero (by omega : D v+1 ≤ l t) ω, mul_zero]
      · have h0 : (0 : ℝ) ≤ (k t : ℝ)/80 := by positivity
        exact mul_nonneg (a v).coe_nonneg (h0.trans (hn v (by omega)))
    have hqt : 1 ≤ q t := (ha t).trans (mul_le_mul_of_nonneg_left (hn t le_rfl) (a t).coe_nonneg)
    rw [←hs.tsum_eq]
    exact hqt.trans (hs.summable.le_tsum t fun v _ => hq v)
  exact noLimit_of_jumps (tendsto_radius.comp hu_atTop) (tendsto_radius.comp hl_atTop)
    (Frequently.of_forall hstep)

def runLength (n : ℕ) : ℕ := 80 * 2^n

noncomputable def stageWeight (n : ℕ) : ℝ≥0 := (1/2)^n

noncomputable def missBudget (n : ℕ) : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹)^n * (4 : ℝ≥0∞)⁻¹

theorem runLength_pos (n : ℕ) : 0 < runLength n := by unfold runLength; positivity

theorem stageWeight_summable : Summable stageWeight := by
  apply NNReal.summable_coe.mp
  simpa [stageWeight] using summable_geometric_of_lt_one
    (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : (1/2 : ℝ) < 1)

theorem stageWeight_length (n : ℕ) : 1 ≤ (stageWeight n : ℝ) * ((runLength n : ℝ)/80) := by
  have h : (↑(runLength n) : ℝ)/80 = 2^n := by
    simp [runLength]
  rw [h]
  change 1 ≤ ((↑((1/2 : ℝ≥0)^n)) : ℝ) * 2^n
  simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  rw [← mul_pow]
  norm_num

theorem missBudget_pos (n : ℕ) : 0 < missBudget n := by
  apply pos_iff_ne_zero.mpr
  exact mul_ne_zero (pow_ne_zero _ (by simp)) (by simp)

theorem tsum_missBudget_lt_one : (∑' n, missBudget n) < 1 := by
  simp only [missBudget, ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
  rw [← div_eq_mul_inv, ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by simp)),
    one_mul]
  norm_num

theorem counterexample : ∃ f : Plane → ℝ, Integrable f ∧
    ¬ (∀ᵐ x ∂Measure.hausdorffMeasure (1 : ℝ),
      ∃ l : ℝ, Tendsto (convolution f x) (𝓝[>] (0 : ℝ)) (𝓝 l)) := by
  obtain ⟨S,C,D,hS0,hplan⟩ := exists_schedule runLength runLength_pos missBudget missBudget_pos
  have hg := good_intersection_pos runLength S C missBudget
    (fun n => (hplan n).2.2.2.le) tsum_missBudget_lt_one
  obtain ⟨f,hf,hmix⟩ := exists_mixed_truncations D stageWeight stageWeight_summable
  refine ⟨f,hf,?_⟩
  intro h
  have hcan := cantorMeasure_absolutelyContinuous.ae_le h
  have hm : MeasurePreserving point streamMeasure cantorMeasure := ⟨measurable_point,rfl⟩
  have ha := hm.quasiMeasurePreserving.tendsto_ae.eventually hcan
  have hz := ae_iff.mp ha
  have hincl : (⋂ n, goodBefore (runLength n) (S n) (C n)) ⊆
      {ω | ¬ ∃ l : ℝ, Tendsto (convolution f (point ω)) (𝓝[>] (0 : ℝ)) (𝓝 l)} := by
    intro ω hw
    exact noLimit_goodAddress _ _ _ _ _ runLength_pos stageWeight_length hS0
      (fun n => (hplan n).1) (fun n => (hplan n).2.1) (fun n => (hplan n).2.2.1) hmix hw
  exact (ne_of_gt hg) (measure_mono_null hincl hz)

end CantorRiesz


set_option maxHeartbeats 1500000 in
private theorem convolution_eq_target (f : CantorRiesz.Plane → ℝ) (x : CantorRiesz.Plane) :
    CantorRiesz.convolution f x = OMA.S_mo_484945.truncated (d := 1) 0 f x := by
  funext r
  unfold CantorRiesz.convolution CantorRiesz.outside CantorRiesz.planarKernel
    OMA.S_mo_484945.truncated
  simp only [mul_div_assoc]


private theorem planarCounterexample_refutes_statement :
    ¬ (∀ (d : ℕ) (j : Fin (d + 1)) (f : OMA.S_mo_484945.Space d → ℝ), Integrable f →
      ∀ᵐ x ∂Measure.hausdorffMeasure (d : ℝ),
        ∃ l : ℝ, Tendsto (OMA.S_mo_484945.truncated j f x) (𝓝[>] (0 : ℝ)) (𝓝 l)) := by
  intro h
  obtain ⟨f, hf, hbad⟩ := CantorRiesz.counterexample
  have hall : ∀ᵐ (x : CantorRiesz.Plane) ∂Measure.hausdorffMeasure (1 : ℝ),
      ∃ l : ℝ, Tendsto (OMA.S_mo_484945.truncated (d := 1) 0 f x) (𝓝[>] (0 : ℝ)) (𝓝 l) := by
    simpa only [Nat.cast_one] using h 1 0 f hf
  apply hbad
  exact hall.mono fun x hx => by
    rwa [convolution_eq_target]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484945.main) :=
  planarCounterexample_refutes_statement
