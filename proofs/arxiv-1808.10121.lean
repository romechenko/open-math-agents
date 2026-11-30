import OMAStatements.S_arxiv_1808_10121

open Filter
open scoped Topology

namespace StairEscape

noncomputable def weight (x : ℕ) : ℝ :=
  1 / ((x / 2 + 1 : ℕ) : ℝ) ^ 2

noncomputable def forward (a : ℝ) : ℝ := 1 / 2 + 4 / a
noncomputable def backward (a : ℝ) : ℝ := 1 / 2 - 4 / a
noncomputable def ratio (a : ℝ) : ℝ := backward a / forward a

noncomputable def up (a : ℝ) (x : ℕ) : ℝ :=
  forward a * (weight (x + 1) / (weight x + weight (x + 1)))

noncomputable def down (a : ℝ) (x : ℕ) : ℝ :=
  if x = 0 then 0 else backward a * (weight (x - 1) / (weight x + weight (x - 1)))

noncomputable def hold (a : ℝ) (x : ℕ) : ℝ := 1 - up a x - down a x

private theorem weight_pos (x : ℕ) : 0 < weight x := by unfold weight; positivity

private theorem forward_pos {a : ℝ} (ha : 8 < a) : 0 < forward a := by
  unfold forward
  positivity

private theorem backward_pos {a : ℝ} (ha : 8 < a) : 0 < backward a := by
  have ha0 : 0 < a := by linarith
  unfold backward
  rw [sub_pos, div_lt_iff₀ ha0]
  linarith

private theorem ratio_pos {a : ℝ} (ha : 8 < a) : 0 < ratio a :=
  div_pos (backward_pos ha) (forward_pos ha)

private theorem ratio_lt_one {a : ℝ} (ha : 8 < a) : ratio a < 1 := by
  unfold ratio
  rw [div_lt_one (forward_pos ha)]
  have h : 0 < 4 / a := by positivity
  unfold forward backward
  linarith

private theorem up_pos {a : ℝ} (ha : 8 < a) (x : ℕ) : 0 < up a x := by
  unfold up
  exact mul_pos (forward_pos ha) (div_pos (weight_pos _) (add_pos (weight_pos _) (weight_pos _)))

private theorem down_nonneg {a : ℝ} (ha : 8 < a) (x : ℕ) : 0 ≤ down a x := by
  unfold down
  split
  · rfl
  · exact (mul_pos (backward_pos ha)
      (div_pos (weight_pos _) (add_pos (weight_pos _) (weight_pos _)))).le

private theorem up_le_forward {a : ℝ} (ha : 8 < a) (x : ℕ) : up a x ≤ forward a := by
  unfold up
  rw [mul_le_iff_le_one_right (forward_pos ha), div_le_one (add_pos (weight_pos _) (weight_pos _))]
  linarith [weight_pos x]

private theorem down_le_backward {a : ℝ} (ha : 8 < a) (x : ℕ) : down a x ≤ backward a := by
  unfold down
  split
  · exact (backward_pos ha).le
  · rw [mul_le_iff_le_one_right (backward_pos ha), div_le_one (add_pos (weight_pos _) (weight_pos _))]
    linarith [weight_pos x]

private theorem hold_nonneg {a : ℝ} (ha : 8 < a) (x : ℕ) : 0 ≤ hold a x := by
  have h := add_le_add (up_le_forward ha x) (down_le_backward ha x)
  unfold backward forward at h
  unfold hold
  linarith

/-- Each edge contributes its resistance to the decreasing scale function. -/
noncomputable def edge (a : ℝ) (x : ℕ) : ℝ :=
  ratio a ^ x * ((weight x)⁻¹ + (weight (x + 1))⁻¹)

private theorem edge_pos {a : ℝ} (ha : 8 < a) (x : ℕ) : 0 < edge a x := by
  unfold edge
  exact mul_pos (pow_pos (ratio_pos ha) _) (add_pos (inv_pos.mpr (weight_pos _)) (inv_pos.mpr (weight_pos _)))

private theorem edge_summable {a : ℝ} (ha : 8 < a) : Summable (edge a) := by
  have hr : 0 < ratio a := ratio_pos ha
  have hnorm : ‖ratio a‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hr] using ratio_lt_one ha
  have hquad : Summable (fun n : ℕ => (n : ℝ)^2 * ratio a ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
  have hlin : Summable (fun n : ℕ => (n : ℝ)^1 * ratio a ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hconst : Summable (fun n : ℕ => ratio a ^ n) := summable_geometric_of_norm_lt_one hnorm
  have hsum : Summable (fun n : ℕ => 2 * ((n : ℝ) + 2)^2 * ratio a ^ n) := by
    have he : (fun n : ℕ => 2 * ((n : ℝ) + 2)^2 * ratio a ^ n) =
        fun n : ℕ => (2 * ((n : ℝ)^2 * ratio a ^ n) + 8 * ((n : ℝ)^1 * ratio a ^ n)) +
          8 * ratio a ^ n := by
      funext n
      ring
    rw [he]
    exact ((hquad.mul_left 2).add (hlin.mul_left 8)).add (hconst.mul_left 8)
  apply hsum.of_nonneg_of_le (fun n => (edge_pos ha n).le)
  intro n
  unfold edge weight
  simp only [one_div, inv_inv]
  rw [mul_comm (ratio a ^ n), mul_le_mul_iff_left₀ (pow_pos hr _)]
  have h1 : ((n / 2 + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast (show n / 2 + 1 ≤ n + 2 by omega)
  have h2 : (((n + 1) / 2 + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast (show (n + 1) / 2 + 1 ≤ n + 2 by omega)
  have hs1 : ((n / 2 + 1 : ℕ) : ℝ)^2 ≤ ((n : ℝ) + 2)^2 := pow_le_pow_left₀ (by positivity) h1 _
  have hs2 : (((n + 1) / 2 + 1 : ℕ) : ℝ)^2 ≤ ((n : ℝ) + 2)^2 := pow_le_pow_left₀ (by positivity) h2 _
  linarith

noncomputable def scale (a : ℝ) (x : ℕ) : ℝ :=
  ∑' k : ℕ, edge a (k + x)

private theorem scale_rec {a : ℝ} (ha : 8 < a) (x : ℕ) :
    scale a x = edge a x + scale a (x + 1) := by
  have hs : Summable (fun k => edge a (k + x)) := (summable_nat_add_iff x).2 (edge_summable ha)
  rw [scale, hs.tsum_eq_zero_add]
  simp [scale, Nat.add_assoc, Nat.add_comm 1 x]

private theorem scale_pos {a : ℝ} (ha : 8 < a) (x : ℕ) : 0 < scale a x := by
  rw [scale_rec ha]
  have ht : 0 ≤ scale a (x + 1) := tsum_nonneg (fun k => (edge_pos ha _).le)
  exact add_pos_of_pos_of_nonneg (edge_pos ha x) ht

private theorem scale_antitone {a : ℝ} (ha : 8 < a) : Antitone (scale a) := by
  apply antitone_nat_of_succ_le
  intro x
  rw [scale_rec ha x]
  linarith [edge_pos ha x]

theorem scale_tendsto_zero (a : ℝ) :
    Tendsto (scale a) atTop (𝓝 0) := tendsto_sum_nat_add (edge a)

private theorem edge_balance {a : ℝ} (ha : 8 < a) (x : ℕ) :
    down a (x + 1) * edge a x = up a (x + 1) * edge a (x + 1) := by
  have hw0 := (weight_pos x).ne'
  have hw1 := (weight_pos (x + 1)).ne'
  have hw2 := (weight_pos (x + 1 + 1)).ne'
  have h01 := (add_pos (weight_pos (x + 1)) (weight_pos x)).ne'
  have h12 := (add_pos (weight_pos (x + 1)) (weight_pos (x + 1 + 1))).ne'
  simp only [down, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, up, edge, pow_succ, ratio]
  field_simp [(forward_pos ha).ne', hw0, hw1, hw2, h01, h12] <;> ring

/-- The scale is superharmonic, including the reflecting endpoint. -/
theorem scale_step_le {a : ℝ} (ha : 8 < a) (x : ℕ) :
    up a x * scale a (x + 1) + down a x * scale a (x - 1) + hold a x * scale a x ≤ scale a x := by
  cases x with
  | zero =>
    simp only [hold, down]
    have hscale := scale_antitone ha (show 0 ≤ 1 by omega)
    have hmul := mul_le_mul_of_nonneg_left hscale (up_pos ha 0).le
    nlinarith
  | succ x =>
    have hprev := scale_rec ha x
    have hnext := scale_rec ha (x + 1)
    have hbalance := edge_balance ha x
    simp only [Nat.add_sub_cancel, hold]
    nlinarith [congrArg (fun v => down a (x + 1) * v) hprev,
      congrArg (fun v => up a (x + 1) * v) hnext]


/-- Uniform lower bound on an upward move, also valid at the reflecting end. -/
theorem up_ge_tenth {a : ℝ} (ha : 8 < a) (x : ℕ) : 1 / 10 ≤ up a x := by
  let u : ℝ := ((x / 2 + 1 : ℕ) : ℝ)
  let v : ℝ := (((x + 1) / 2 + 1 : ℕ) : ℝ)
  have hu : 0 < u := by positivity
  have hv : 0 < v := by positivity
  have hvu : v ≤ 2 * u := by
    change (((x + 1) / 2 + 1 : ℕ) : ℝ) ≤ 2 * (((x / 2 + 1 : ℕ) : ℝ))
    exact_mod_cast (show (x + 1) / 2 + 1 ≤ 2 * (x / 2 + 1) by omega)
  have hs : v ^ 2 ≤ 4 * u ^ 2 := by
    nlinarith [pow_le_pow_left₀ hv.le hvu 2]
  have hw : weight x ≤ 4 * weight (x + 1) := by
    change 1 / u^2 ≤ 4 * (1 / v^2)
    rw [mul_one_div, div_le_div_iff₀ (by positivity : 0 < u^2) (by positivity : 0 < v^2)]
    simpa using hs
  have hfrac : 1 / 5 ≤ weight (x + 1) / (weight x + weight (x + 1)) := by
    rw [le_div_iff₀ (add_pos (weight_pos x) (weight_pos (x + 1)))]
    linarith
  have hhalf : (1 : ℝ) / 2 ≤ forward a := by
    unfold forward
    have hp : 0 ≤ 4 / a := by positivity
    linarith
  calc
    (1 : ℝ) / 10 = (1 / 2) * (1 / 5) := by norm_num
    _ ≤ up a x := mul_le_mul hhalf hfrac (by norm_num) (forward_pos ha).le

noncomputable def average (a : ℝ) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  up a x * f (x + 1) + down a x * f (x - 1) + hold a x * f x

private theorem average_mono {a : ℝ} (ha : 8 < a) : Monotone (average a) := by
  intro f g h x
  unfold average
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h (x + 1)) (up_pos ha x).le)
    (mul_le_mul_of_nonneg_left (h (x - 1)) (down_nonneg ha x)))
    (mul_le_mul_of_nonneg_left (h x) (hold_nonneg ha x))

private theorem average_const (a c : ℝ) : average a (fun _ => c) = fun _ => c := by
  funext x
  unfold average hold
  ring

private theorem average_const_sub (a c : ℝ) (f : ℕ → ℝ) :
    average a (fun x => c - f x) = fun x => c - average a f x := by
  funext x
  unfold average hold
  ring

private theorem iterate_average_const_sub (a c : ℝ) (f : ℕ → ℝ) (t : ℕ) :
    (average a)^[t] (fun x => c - f x) = fun x => c - (average a)^[t] f x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Function.iterate_succ_apply', ih, average_const_sub]

private theorem average_iterate_le_scale {a : ℝ} (ha : 8 < a) (t : ℕ) :
    (average a)^[t] (scale a) ≤ scale a := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (average_mono ha ih).trans (scale_step_le ha)

/-- Probability of a visit to the low set by time `n`, computed on the finite tree
of step sequences by freezing once the low set is reached. -/
noncomputable def hitLow (a : ℝ) (L : ℕ) : ℕ → ℕ → ℝ
  | 0, x => if x ≤ L then 1 else 0
  | t + 1, x => if x ≤ L then 1 else average a (hitLow a L t) x

private theorem average_mul_left (a c : ℝ) (f : ℕ → ℝ) (x : ℕ) :
    c * average a f x = average a (fun y => c * f y) x := by unfold average; ring

/-- The probability of ever entering the low set during any fixed number of
steps is bounded by the ratio of the two scale values. -/
theorem hitLow_le_scale {a : ℝ} (ha : 8 < a) (L t x : ℕ) :
    scale a L * hitLow a L t x ≤ scale a x := by
  induction t generalizing x with
  | zero =>
    rw [hitLow]
    split
    · simpa using scale_antitone ha (by assumption : x ≤ L)
    · simpa using (scale_pos ha x).le
  | succ t ih =>
    rw [hitLow]
    split
    · simpa using scale_antitone ha (by assumption : x ≤ L)
    · rw [average_mul_left]
      exact (average_mono ha ih x).trans (scale_step_le ha x)

/-- A length-`t` string of upward moves has probability at least `(1/10)^t`. -/
private theorem average_iterate_ge_ascent {a : ℝ} (ha : 8 < a) {f : ℕ → ℝ}
    (hn : 0 ≤ f) (t x : ℕ) :
    (1 / 10 : ℝ)^t * f (x + t) ≤ (average a)^[t] f x := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    have hnr : 0 ≤ (average a)^[t] f := by
      have hbase : (average a)^[t] (fun _ => 0) = fun _ => 0 :=
        Function.iterate_fixed (average_const a 0) t
      have h := (average_mono ha).iterate t hn
      change (average a)^[t] (fun _ => 0) ≤ (average a)^[t] f at h
      rwa [hbase] at h
    have hh := mul_le_mul (up_ge_tenth ha x) (ih (x + 1)) (mul_nonneg (by positivity) (hn (x + 1 + t))) (up_pos ha x).le
    rw [show x + (t + 1) = x + 1 + t by omega, mul_assoc]
    exact hh.trans (by
      change _ ≤ up a x * (average a)^[t] f (x + 1) +
        down a x * (average a)^[t] f (x - 1) + hold a x * (average a)^[t] f x
      have hd := mul_nonneg (down_nonneg ha x) (hnr (x - 1))
      have hs := mul_nonneg (hold_nonneg ha x) (hnr x)
      linarith)

/-- If a continuation's failure probability is bounded by `ε` above `R` and
`B` everywhere, a block of `R` moves decreases its uniform bound. -/
theorem average_contract {a ε B : ℝ} (ha : 8 < a) {R : ℕ}
    {f : ℕ → ℝ} (hB : ∀ x, f x ≤ B) (hR : ∀ x ≥ R, f x ≤ ε) (x : ℕ) :
    (average a)^[R] f x ≤ B - (1 / 10 : ℝ)^R * (B - ε) := by
  have hh := average_iterate_ge_ascent (a := a) ha (f := fun x => B - f x)
    (fun x => sub_nonneg.mpr (hB x)) R x
  rw [iterate_average_const_sub] at hh
  have hf := hR (x + R) (by omega)
  have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_left hf B) (by positivity : 0 ≤ (1 / 10 : ℝ)^R)
  linarith


private theorem average_iterate_payoff_le_scale {a : ℝ} (ha : 8 < a) (L t : ℕ) (x : ℕ) :
    scale a L * ((average a)^[t] (fun y => if y ≤ L then 1 else 0)) x ≤ scale a x := by
  induction t generalizing x with
  | zero =>
    simp only [Function.iterate_zero_apply]
    split
    · simpa using scale_antitone ha (by assumption : x ≤ L)
    · simpa using (scale_pos ha x).le
  | succ t ih =>
    rw [Function.iterate_succ_apply', average_mul_left]
    exact (average_mono ha ih x).trans (scale_step_le ha x)

/-- There is a deterministic finite checkpoint with arbitrarily small low-end
probability, uniformly over the initial position. -/
theorem homogeneous_checkpoint {a ε : ℝ} (ha : 8 < a) (he : 0 < ε) (L : ℕ) :
    ∃ t : ℕ, 0 < t ∧ ∀ x,
      (average a)^[t] (fun y => if y ≤ L then 1 else 0) x ≤ ε := by
  let δ : ℝ := ε / 2
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hscale : 0 < scale a L := scale_pos ha L
  have hsmall : ∀ᶠ r : ℕ in atTop, scale a r < δ * scale a L :=
    (scale_tendsto_zero a).eventually_lt_const (mul_pos hd hscale)
  obtain ⟨r, hr⟩ := eventually_atTop.mp hsmall
  let R := r + 1
  have hR : 0 < R := by dsimp [R]; omega
  let f : ℕ → ℝ := fun y => if y ≤ L then 1 else 0
  have htail (t x : ℕ) (hx : R ≤ x) : (average a)^[t] f x ≤ δ := by
    apply le_of_mul_le_mul_left _ hscale
    calc
      scale a L * (average a)^[t] f x ≤ scale a x := average_iterate_payoff_le_scale ha L t x
      _ ≤ scale a L * δ := by have hh := hr x (by omega); linarith
  let p : ℝ := (1 / 10 : ℝ)^R
  let q : ℝ := 1 - p
  have hp : 0 < p := by positivity
  have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hq : 0 ≤ q := sub_nonneg.mpr hp1
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hbound (k : ℕ) (x : ℕ) : (average a)^[k * R] f x ≤ δ + q^k := by
    induction k generalizing x with
    | zero =>
      simp only [Nat.zero_mul, Function.iterate_zero_apply, pow_zero, f]
      split <;> linarith
    | succ k ih =>
      rw [Nat.succ_mul, Nat.add_comm (k * R) R, Function.iterate_add_apply]
      refine (average_contract (B := δ + q^k) ha ih (htail (k * R)) x).trans_eq ?_
      change δ + q^k - p * (δ + q^k - δ) = δ + q^(k + 1)
      rw [pow_succ]
      dsimp [q]
      ring
  have htend : Tendsto (fun k : ℕ => q^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1
  obtain ⟨k, hk⟩ := eventually_atTop.mp (htend.eventually_lt_const hd)
  refine ⟨(k + 1) * R, Nat.mul_pos (by omega) hR, ?_⟩
  intro x
  exact (hbound (k + 1) x).trans (by have hsmall := hk (k + 1) (by omega); dsimp [δ] at *; linarith)


open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable def stepMeasure (a : ℝ) (x : ℕ) : Measure ℕ :=
  ENNReal.ofReal (up a x) • Measure.dirac (x + 1) +
  ENNReal.ofReal (down a x) • Measure.dirac (x - 1) +
  ENNReal.ofReal (hold a x) • Measure.dirac x

noncomputable def nextKernel (a : ℝ) : Kernel ℕ ℕ := Kernel.ofFunOfCountable (stepMeasure a)

theorem nextKernel_markov (a : ℝ) (ha : 8 < a) : IsMarkovKernel (nextKernel a) := by
  constructor
  intro x
  constructor
  change stepMeasure a x Set.univ = 1
  simp only [stepMeasure, Measure.add_apply, MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (up_pos ha x).le (down_nonneg ha x),
    ← ENNReal.ofReal_add (add_nonneg (up_pos ha x).le (down_nonneg ha x)) (hold_nonneg ha x)]
  rw [show up a x + down a x + hold a x = 1 by unfold hold; ring, ENNReal.ofReal_one]

/-- Same scalar cylinder probabilities as the declared stair transition. -/
theorem stepMeasure_singleton (a : ℝ) (x y : ℕ) :
    stepMeasure a x {y} = ENNReal.ofReal
      (if y = x then hold a x else if y = x + 1 then up a x else if y + 1 = x then down a x else 0) := by
  simp only [stepMeasure, Measure.add_apply, MeasurableSet.singleton, Measure.smul_apply,
    Measure.dirac_apply' _ (MeasurableSet.singleton _), smul_eq_mul,
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
  by_cases hx : x = 0
  · subst x
    simp only [down, if_pos rfl, ENNReal.ofReal_zero, zero_mul, add_zero, Nat.sub_zero]
    by_cases hy : y = 0
    · subst y; simp
    · by_cases h1 : y = 1
      · subst y; simp
      · simp [hy, h1, Ne.symm hy, Ne.symm h1]
  · by_cases hy : y = x
    · subst y
      simp [show x + 1 ≠ x by omega, show x - 1 ≠ x by omega]
    · by_cases hup : y = x + 1
      · subst y
        simp [show x - 1 ≠ x + 1 by omega, show x ≠ x + 1 by omega]
      · have he : x - 1 = y ↔ y + 1 = x := by omega
        by_cases hdown : y + 1 = x
        · simp [he, hdown, hy, Ne.symm hy, hup, Ne.symm hup]
        · simp [he, hdown, hy, Ne.symm hy, hup, Ne.symm hup]

/-- A one-step kernel on prefixes given by the current state only. -/
noncomputable def enterStep (a : ℕ → ℝ) (t : ℕ) : Kernel (Finset.Iic t → ℕ) ℕ :=
  Kernel.ofFunOfCountable (fun history => stepMeasure (a (t + 1)) (history ⟨t, Finset.mem_Iic.mpr le_rfl⟩))

theorem enterStep_markov (a : ℕ → ℝ) (ha : ∀ t, 8 < a t) (t : ℕ) :
    IsMarkovKernel (enterStep a t) := by
  constructor
  intro x
  letI : IsMarkovKernel (nextKernel (a (t + 1))) := nextKernel_markov _ (ha _)
  exact inferInstanceAs (IsProbabilityMeasure (nextKernel (a (t + 1)) (x ⟨t, Finset.mem_Iic.mpr le_rfl⟩)))

/-- Law of the full trajectory from any specified initial state. -/
noncomputable def pathLaw (a : ℕ → ℝ) (ha : ∀ t, 8 < a t) (x : ℕ) : Measure (ℕ → ℕ) := by
  letI (t : ℕ) : IsMarkovKernel (enterStep a t) := enterStep_markov a ha t
  exact Kernel.traj (X := fun _ => ℕ) (enterStep a) 0 (fun _ => x)

instance pathLaw_prob (a : ℕ → ℝ) (ha : ∀ t, 8 < a t) (x : ℕ) :
    IsProbabilityMeasure (pathLaw a ha x) := by
  letI (t : ℕ) : IsMarkovKernel (enterStep a t) := enterStep_markov a ha t
  unfold pathLaw
  infer_instance


open Function

private theorem average_iterate_nonneg {a : ℝ} (ha : 8 < a) {f : ℕ → ℝ}
    (hn : 0 ≤ f) (d : ℕ) : 0 ≤ (average a)^[d] f := by
  have hbase : (average a)^[d] (fun _ => 0) = fun _ => 0 :=
    Function.iterate_fixed (average_const a 0) d
  have h := (average_mono ha).iterate d hn
  change (average a)^[d] (fun _ => 0) ≤ (average a)^[d] f at h
  rwa [hbase] at h

private theorem step_lintegral {a : ℝ} (ha : 8 < a) {f : ℕ → ℝ}
    (hf : ∀ y, 0 ≤ f y) (x : ℕ) :
    ∫⁻ y, ENNReal.ofReal (f y) ∂stepMeasure a x = ENNReal.ofReal (average a f x) := by
  simp only [stepMeasure, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul,
    lintegral_dirac, average]
  rw [← ENNReal.ofReal_mul (up_pos ha x).le, ← ENNReal.ofReal_mul (down_nonneg ha x),
    ← ENNReal.ofReal_mul (hold_nonneg ha x)]
  rw [← ENNReal.ofReal_add (mul_nonneg (up_pos ha x).le (hf _)) (mul_nonneg (down_nonneg ha x) (hf _)),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (up_pos ha x).le (hf _)) (mul_nonneg (down_nonneg ha x) (hf _)))
      (mul_nonneg (hold_nonneg ha x) (hf _))]

private theorem measurable_state (f : ℕ → ℝ≥0∞) (t : ℕ) :
    Measurable (fun path : ℕ → ℕ => f (path t)) :=
  (measurable_of_countable f).comp (measurable_pi_apply t)

set_option maxHeartbeats 1200000 in
/-- The conditional finite-time payoff under a constant stage is computed by
iteration of the explicit three-point averaging operator. -/
theorem conditional_endpoint (schedule : ℕ → ℝ) (hschedule : ∀ t, 8 < schedule t) {a : ℝ} (ha : 8 < a) (f : ℕ → ℝ)
    (hf : ∀ x, 0 ≤ f x) {s d : ℕ}
    (hconst : ∀ t, s ≤ t → t < s + d → schedule (t + 1) = a) (path : ℕ → ℕ) :
    Kernel.lmarginalPartialTraj (X := fun _ => ℕ) (enterStep schedule) s (s + d)
      (fun stream : ℕ → ℕ => ENNReal.ofReal (f (stream (s + d)))) path =
        ENNReal.ofReal ((average a)^[d] f (path s)) := by
  haveI (t : ℕ) : IsMarkovKernel (enterStep schedule t) := enterStep_markov schedule hschedule t
  induction d generalizing s path with
  | zero =>
    simp only [Nat.add_zero, Function.iterate_zero_apply]
    have h := Kernel.lmarginalPartialTraj_le (enterStep schedule) (a := s) (b := s)
      (f := fun stream : ℕ → ℕ => ENNReal.ofReal (f (stream s))) le_rfl
      (measurable_state (fun y => ENNReal.ofReal (f y)) s)
    rw [h]
  | succ d ih =>
    let target := s + (d + 1)
    have htarget : s + 1 + d = target := by dsimp [target]; omega
    have hfun : Kernel.lmarginalPartialTraj (X := fun _ => ℕ) (enterStep schedule) (s+1) target
        (fun stream : ℕ → ℕ => ENNReal.ofReal (f (stream target))) =
          fun stream : ℕ → ℕ => ENNReal.ofReal ((average a)^[d] f (stream (s + 1))) := by
      rw [← htarget]
      funext stream
      exact ih (fun t ht₀ ht₁ => hconst t (by omega) (by omega)) stream
    change Kernel.lmarginalPartialTraj (enterStep schedule) s target
        (fun stream : ℕ → ℕ => ENNReal.ofReal (f (stream target))) path = _
    have hcomp := Kernel.lmarginalPartialTraj_self (κ := enterStep schedule)
      (f := fun stream : ℕ → ℕ => ENNReal.ofReal (f (stream target)))
      (Nat.le_succ s) (show s + 1 ≤ target by dsimp [target]; omega)
      (measurable_state (fun y => ENNReal.ofReal (f y)) target)
    rw [← hcomp, hfun]
    rw [Kernel.lmarginalPartialTraj_succ (κ := enterStep schedule) s
      (f := fun stream : ℕ → ℕ => ENNReal.ofReal ((average a)^[d] f (stream (s + 1))))
      (measurable_state (fun x => ENNReal.ofReal ((average a)^[d] f x)) (s + 1)) path]
    simp only [Function.update_self]
    change ∫⁻ y, ENNReal.ofReal ((average a)^[d] f y) ∂stepMeasure (schedule (s + 1)) (path s) = _
    rw [hconst s le_rfl (by omega), step_lintegral ha (average_iterate_nonneg ha hf d),
      Function.iterate_succ_apply']


private theorem hitLow_nonneg {a : ℝ} (ha : 8 < a) (L d : ℕ) : 0 ≤ hitLow a L d := by
  intro x
  induction d generalizing x with
  | zero => rw [hitLow]; split <;> norm_num
  | succ d ih =>
    rw [hitLow]
    split
    · norm_num
    · have h : average a (fun _ => 0) x ≤ average a (hitLow a L d) x := (average_mono ha) ih x
      rwa [average_const] at h

/-- The event of at least one low position between two deterministic times. -/
def lowInterval (L s b : ℕ) : Set (ℕ → ℕ) :=
  {path | ∃ t : ℕ, s ≤ t ∧ t ≤ b ∧ path t ≤ L}

private theorem measurable_lowInterval (L s b : ℕ) : MeasurableSet (lowInterval L s b) := by
  have he : lowInterval L s b = ⋃ t : ℕ, ⋃ (_ : s ≤ t ∧ t ≤ b), {p : ℕ → ℕ | p t ≤ L} := by
    ext p
    simp only [lowInterval, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨t, hs, hb, hl⟩; exact ⟨t, ⟨hs, hb⟩, hl⟩
    · rintro ⟨t, ⟨hs, hb⟩, hl⟩; exact ⟨t, hs, hb, hl⟩
  rw [he]
  refine MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => ?_
  exact (MeasurableSet.of_discrete : MeasurableSet {x : ℕ | x ≤ L}).preimage (measurable_pi_apply t)

private noncomputable def hitPayoff (L s b : ℕ) (path : ℕ → ℕ) : ℝ≥0∞ :=
  (lowInterval L s b).indicator (fun _ => 1) path

private theorem measurable_hitPayoff (L s b : ℕ) : Measurable (hitPayoff L s b) :=
  measurable_const.indicator (measurable_lowInterval L s b)

private theorem marginal_congr_at_start (schedule : ℕ → ℝ) (hschedule : ∀ t, 8 < schedule t)
    {s b : ℕ} {f g : (ℕ → ℕ) → ℝ≥0∞} (mf : Measurable f) (mg : Measurable g)
    (path : ℕ → ℕ) (he : ∀ q, q s = path s → f q = g q) :
    Kernel.lmarginalPartialTraj (enterStep schedule) s b f path =
    Kernel.lmarginalPartialTraj (enterStep schedule) s b g path := by
  haveI (t : ℕ) : IsMarkovKernel (enterStep schedule t) := enterStep_markov schedule hschedule t
  rw [Kernel.lmarginalPartialTraj_eq_lintegral_map mf, Kernel.lmarginalPartialTraj_eq_lintegral_map mg]
  apply lintegral_congr
  intro q
  apply he
  simp [Function.updateFinset]

private theorem marginal_const_one (schedule : ℕ → ℝ) (hschedule : ∀ t, 8 < schedule t)
    (s b : ℕ) (path : ℕ → ℕ) :
    Kernel.lmarginalPartialTraj (enterStep schedule) s b (fun _ => 1) path = 1 := by
  haveI (t : ℕ) : IsMarkovKernel (enterStep schedule t) := enterStep_markov schedule hschedule t
  simp [Kernel.lmarginalPartialTraj]

set_option maxHeartbeats 1200000 in
/-- The conditional probability of any low position in a homogeneous finite interval. -/
theorem conditional_hit (schedule : ℕ → ℝ) (hschedule : ∀ t, 8 < schedule t) {a : ℝ} (ha : 8 < a)
    (L : ℕ) {s d : ℕ} (hconst : ∀ t, s ≤ t → t < s + d → schedule (t + 1) = a)
    (path : ℕ → ℕ) :
    Kernel.lmarginalPartialTraj (enterStep schedule) s (s + d) (hitPayoff L s (s+d)) path =
      ENNReal.ofReal (hitLow a L d (path s)) := by
  classical
  haveI (t : ℕ) : IsMarkovKernel (enterStep schedule t) := enterStep_markov schedule hschedule t
  induction d generalizing s path with
  | zero =>
    simp only [Nat.add_zero, hitLow]
    rw [Kernel.lmarginalPartialTraj_le (enterStep schedule) le_rfl (measurable_hitPayoff L s s)]
    have he : path ∈ lowInterval L s s ↔ path s ≤ L := by
      constructor
      · rintro ⟨t, hst, hts, hl⟩
        simpa [le_antisymm hts hst] using hl
      · exact fun hl => ⟨s, le_rfl, le_rfl, hl⟩
    by_cases h : path s ≤ L
    · simp [hitPayoff, Set.indicator_of_mem (he.mpr h), h]
    · simp [hitPayoff, Set.indicator_of_notMem (fun hh => h (he.mp hh)), h]
  | succ d ih =>
    let b := s + (d + 1)
    change Kernel.lmarginalPartialTraj (enterStep schedule) s b (hitPayoff L s b) path =
      ENNReal.ofReal (hitLow a L (d + 1) (path s))
    rw [hitLow]
    by_cases hlow : path s ≤ L
    · rw [if_pos hlow, ENNReal.ofReal_one, ← marginal_const_one schedule hschedule s b path]
      apply marginal_congr_at_start schedule hschedule (measurable_hitPayoff L s b) measurable_const
      intro q hq
      have hs : q ∈ lowInterval L s b := by
        exact ⟨s, le_rfl, by dsimp [b]; omega, hq.symm ▸ hlow⟩
      simp [hitPayoff, hs]
    · rw [if_neg hlow]
      have hchg : Kernel.lmarginalPartialTraj (enterStep schedule) s b (hitPayoff L s b) path =
          Kernel.lmarginalPartialTraj (enterStep schedule) s b (hitPayoff L (s+1) b) path := by
        apply marginal_congr_at_start schedule hschedule (measurable_hitPayoff L s b) (measurable_hitPayoff L (s+1) b)
        intro q hq
        have he : q ∈ lowInterval L s b ↔ q ∈ lowInterval L (s + 1) b := by
          constructor
          · rintro ⟨t, hs, ht, hh⟩
            have hne : t ≠ s := by rintro rfl; exact hlow (hq ▸ hh)
            exact ⟨t, by omega, ht, hh⟩
          · rintro ⟨t, hs, ht, hh⟩
            exact ⟨t, by omega, ht, hh⟩
        by_cases hm : q ∈ lowInterval L s b
        · simp [hitPayoff, Set.indicator_of_mem hm, Set.indicator_of_mem (he.mp hm)]
        · simp [hitPayoff, Set.indicator_of_notMem hm, Set.indicator_of_notMem (fun hh => hm (he.mpr hh))]
      rw [hchg]
      have hfit : s + 1 + d = b := by dsimp [b]; omega
      have hcont : Kernel.lmarginalPartialTraj (enterStep schedule) (s+1) b (hitPayoff L (s+1) b) =
          fun stream : ℕ → ℕ => ENNReal.ofReal (hitLow a L d (stream (s+1))) := by
        rw [← hfit]
        funext stream
        exact ih (fun t hs ht => hconst t (by omega) (by omega)) stream
      rw [← Kernel.lmarginalPartialTraj_self (κ := enterStep schedule) (Nat.le_succ s)
        (show s+1 ≤ b by dsimp [b]; omega) (measurable_hitPayoff L (s+1) b), hcont]
      rw [Kernel.lmarginalPartialTraj_succ (κ := enterStep schedule) s
        (f := fun stream : ℕ → ℕ => ENNReal.ofReal (hitLow a L d (stream (s+1))))
        (measurable_state (fun x => ENNReal.ofReal (hitLow a L d x)) (s+1)) path]
      simp only [Function.update_self]
      change ∫⁻ y, ENNReal.ofReal (hitLow a L d y) ∂stepMeasure (schedule (s+1)) (path s) = _
      rw [hconst s le_rfl (by omega), step_lintegral ha (hitLow_nonneg ha L d)]


open Finset Preorder

set_option maxHeartbeats 600000 in
/-- Marginalizing a finite-prefix payoff under the whole trajectory law. -/
theorem lintegral_pathLaw_prefix (schedule : ℕ → ℝ) (hschedule : ∀ t, 8 < schedule t)
    (x : ℕ) (f : (ℕ → ℕ) → ℝ≥0∞) (hf : Measurable f) {b : ℕ}
    (hdep : DependsOn f (↑(Finset.Iic b) : Set ℕ)) :
    ∫⁻ p, f p ∂pathLaw schedule hschedule x =
      Kernel.lmarginalPartialTraj (enterStep schedule) 0 b f (fun _ => x) := by
  haveI (t : ℕ) : IsMarkovKernel (enterStep schedule t) := enterStep_markov schedule hschedule t
  let start : ℕ → ℕ := fun _ => x
  change (∫⁻ p, f p ∂Kernel.traj (enterStep schedule) 0 (fun _ => x)) = _
  unfold Kernel.lmarginalPartialTraj
  change (∫⁻ p, f p ∂Kernel.traj (enterStep schedule) 0 (frestrictLe 0 start)) =
    ∫⁻ z : Finset.Iic b → ℕ, f (Function.updateFinset start (Finset.Iic b) z)
      ∂Kernel.partialTraj (enterStep schedule) 0 b (frestrictLe 0 start)
  rw [← Kernel.traj_map_frestrictLe_apply 0 b (frestrictLe 0 start)]
  have hm : Measurable (fun z : Finset.Iic b → ℕ => f (Function.updateFinset start (Finset.Iic b) z)) :=
    hf.comp measurable_updateFinset
  rw [lintegral_map hm (measurable_frestrictLe (X := fun _ => ℕ) b)]
  apply lintegral_congr
  intro p
  apply hdep
  intro i hi
  simp [Function.updateFinset, Finset.mem_coe.mp hi]

set_option maxHeartbeats 600000 in
/-- A deterministic checkpoint can condition the rest of a finite-prefix event. -/
theorem lintegral_pathLaw_condition (schedule : ℕ → ℝ) (hschedule : ∀ t, 8 < schedule t)
    (x : ℕ) (f : (ℕ → ℕ) → ℝ≥0∞) (hf : Measurable f) {s b : ℕ}
    (hsb : s ≤ b) (hdep : DependsOn f (↑(Finset.Iic b) : Set ℕ)) :
    ∫⁻ p, f p ∂pathLaw schedule hschedule x =
      ∫⁻ p, Kernel.lmarginalPartialTraj (enterStep schedule) s b f p ∂pathLaw schedule hschedule x := by
  haveI (t : ℕ) : IsMarkovKernel (enterStep schedule t) := enterStep_markov schedule hschedule t
  rw [lintegral_pathLaw_prefix schedule hschedule x f hf hdep,
    lintegral_pathLaw_prefix schedule hschedule x _
      (Kernel.measurable_lmarginalPartialTraj _ _ hf)
      (hdep.dependsOn_lmarginalPartialTraj s hf),
    Kernel.lmarginalPartialTraj_self (Nat.zero_le s) hsb hf]


private def lowAt (L t : ℕ) : Set (ℕ → ℕ) := {path | path t ≤ L}

private theorem lowAt_meas (L t : ℕ) : MeasurableSet (lowAt L t) :=
  (MeasurableSet.of_discrete : MeasurableSet {x : ℕ | x ≤ L}).preimage (measurable_pi_apply t)

private theorem lintegral_indicator_one_eq (μ : Measure (ℕ → ℕ)) {s : Set (ℕ → ℕ)} (hs : MeasurableSet s) :
    (∫⁻ p, s.indicator (fun _ => 1) p ∂μ) = μ s := by
  rw [lintegral_indicator hs, lintegral_const, one_mul]
  simp

private theorem point_indicator_eq (L t : ℕ) (path : ℕ → ℕ) :
    (lowAt L t).indicator (fun _ => (1 : ℝ≥0∞)) path = ENNReal.ofReal (if path t ≤ L then 1 else 0) := by
  by_cases h : path t ≤ L
  · simp [Set.indicator_of_mem (show path ∈ lowAt L t from h), h]
  · simp [Set.indicator_of_notMem (show path ∉ lowAt L t from h), h]

/-- A bound on the low-endpoint payoff is preserved after averaging over the prefix. -/
theorem pathLaw_low_endpoint_le (schedule : ℕ → ℝ) (hschedule : ∀ t, 8 < schedule t) {a ε : ℝ}
    (ha : 8 < a) {s d : ℕ} (L x₀ : ℕ)
    (hconst : ∀ t, s ≤ t → t < s + d → schedule (t+1) = a)
    (hbound : ∀ x, (average a)^[d] (fun y => if y ≤ L then 1 else 0) x ≤ ε) :
    pathLaw schedule hschedule x₀ (lowAt L (s+d)) ≤ ENNReal.ofReal ε := by
  let μ := pathLaw schedule hschedule x₀
  let f : (ℕ → ℕ) → ℝ≥0∞ := fun p => ENNReal.ofReal (if p (s+d) ≤ L then 1 else 0)
  have hmeas : Measurable f := measurable_state (fun y => ENNReal.ofReal (if y ≤ L then 1 else 0)) _
  have hdep : DependsOn f (↑(Finset.Iic (s+d)) : Set ℕ) := by
    intro p q h
    have he := h (s+d) (Finset.mem_coe.mpr (Finset.mem_Iic.mpr le_rfl))
    simp only [f, he]
  calc
    μ (lowAt L (s+d)) = ∫⁻ p, f p ∂μ := by
      dsimp only [f]
      simp_rw [← point_indicator_eq]
      exact (lintegral_indicator_one_eq μ (lowAt_meas L _)).symm
    _ = ∫⁻ p, Kernel.lmarginalPartialTraj (enterStep schedule) s (s+d) f p ∂μ :=
      lintegral_pathLaw_condition schedule hschedule x₀ f hmeas (Nat.le_add_right _ _) hdep
    _ ≤ ∫⁻ _, ENNReal.ofReal ε ∂μ := by
      apply lintegral_mono
      intro p
      change Kernel.lmarginalPartialTraj (enterStep schedule) s (s+d)
        (fun w : ℕ → ℕ => ENNReal.ofReal (if w (s+d) ≤ L then 1 else 0)) p ≤ ENNReal.ofReal ε
      rw [conditional_endpoint schedule hschedule ha (fun y : ℕ => if y ≤ L then 1 else 0)
        (fun y => by split <;> norm_num) hconst p]
      exact ENNReal.ofReal_le_ofReal (hbound (p s))
    _ = ENNReal.ofReal ε := by simp [μ]

private theorem hitPayoff_depends (L s b : ℕ) :
    DependsOn (hitPayoff L s b) (↑(Finset.Iic b) : Set ℕ) := by
  intro p q hpq
  have he : p ∈ lowInterval L s b ↔ q ∈ lowInterval L s b := by
    constructor
    · rintro ⟨t, hs, hb, hl⟩
      exact ⟨t, hs, hb, (hpq t (Finset.mem_coe.mpr (Finset.mem_Iic.mpr hb))) ▸ hl⟩
    · rintro ⟨t, hs, hb, hl⟩
      exact ⟨t, hs, hb, (hpq t (Finset.mem_coe.mpr (Finset.mem_Iic.mpr hb))).symm ▸ hl⟩
  by_cases hp : p ∈ lowInterval L s b
  · simp [hitPayoff, Set.indicator_of_mem hp, Set.indicator_of_mem (he.mp hp)]
  · simp [hitPayoff, Set.indicator_of_notMem hp, Set.indicator_of_notMem (fun h => hp (he.mpr h))]

/-- A low visit during a stage is bounded by the low-start probability plus the
scale-ratio bound for high starting positions. -/
theorem pathLaw_low_interval_le (schedule : ℕ → ℝ) (hschedule : ∀ t, 8 < schedule t) {a ε : ℝ}
    (ha : 8 < a) {s d : ℕ} (L R x₀ : ℕ)
    (hconst : ∀ t, s ≤ t → t < s + d → schedule (t+1) = a)
    (hbound : ∀ x ≥ R, scale a x ≤ ε * scale a L) :
    pathLaw schedule hschedule x₀ (lowInterval L s (s+d)) ≤
      pathLaw schedule hschedule x₀ (lowAt R s) + ENNReal.ofReal ε := by
  let μ := pathLaw schedule hschedule x₀
  let f := hitPayoff L s (s+d)
  calc
    μ (lowInterval L s (s+d)) = ∫⁻ p, f p ∂μ := (lintegral_indicator_one_eq μ (measurable_lowInterval L s _)).symm
    _ = ∫⁻ p, Kernel.lmarginalPartialTraj (enterStep schedule) s (s+d) f p ∂μ :=
      lintegral_pathLaw_condition schedule hschedule x₀ f (measurable_hitPayoff L s _)
        (Nat.le_add_right _ _) (hitPayoff_depends L s _)
    _ ≤ ∫⁻ p, (lowAt R s).indicator (fun _ => 1) p + ENNReal.ofReal ε ∂μ := by
      apply lintegral_mono
      intro p
      change Kernel.lmarginalPartialTraj (enterStep schedule) s (s+d) f p ≤
        (lowAt R s).indicator (fun _ => 1) p + ENNReal.ofReal ε
      by_cases hl : p s ≤ R
      · have hmem : p ∈ lowAt R s := hl
        rw [Set.indicator_of_mem hmem]
        apply le_trans _ (le_self_add : (1 : ℝ≥0∞) ≤ 1 + ENNReal.ofReal ε)
        rw [← marginal_const_one schedule hschedule s (s+d) p]
        apply Kernel.lmarginalPartialTraj_mono
        intro q
        change (lowInterval L s (s+d)).indicator (fun _ => (1 : ℝ≥0∞)) q ≤ 1
        by_cases hq : q ∈ lowInterval L s (s+d) <;> simp [hq]
      · have hmem : p ∉ lowAt R s := hl
        rw [Set.indicator_of_notMem hmem, zero_add]
        change Kernel.lmarginalPartialTraj (enterStep schedule) s (s+d) (hitPayoff L s (s+d)) p ≤ ENNReal.ofReal ε
        rw [conditional_hit schedule hschedule ha L hconst]
        apply ENNReal.ofReal_le_ofReal
        apply le_of_mul_le_mul_left _ (scale_pos ha L)
        exact (hitLow_le_scale ha L d (p s)).trans (by rw [mul_comm]; exact hbound _ (by omega))
    _ = μ (lowAt R s) + ENNReal.ofReal ε := by
      rw [lintegral_add_left (measurable_const.indicator (lowAt_meas R s)), lintegral_const,
        lintegral_indicator_one_eq μ (lowAt_meas R s)]
      simp [μ]


private theorem boundary_ge_index {T : ℕ → ℕ} (hT : StrictMono T) (n : ℕ) : n ≤ T n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact ih.trans_lt (hT (Nat.lt_succ_self n))

private theorem stage_index_exists {T : ℕ → ℕ} (hT : StrictMono T) (h0 : T 0 = 0) (t : ℕ) :
    ∃ n, T n ≤ t ∧ t < T (n + 1) := by
  have hit : ∃ n, t < T n := ⟨t + 1, (Nat.lt_succ_self t).trans_le (boundary_ge_index hT _)⟩
  have hfound := Nat.find_spec hit
  have hpos : 0 < Nat.find hit := by
    by_contra! h
    rw [Nat.le_zero.mp h, h0] at hfound
    omega
  let k := Nat.find hit - 1
  have hk : k + 1 = Nat.find hit := by omega
  refine ⟨k, ?_, hk ▸ hfound⟩
  exact Nat.le_of_not_gt (Nat.find_min hit (by omega : k < Nat.find hit))

noncomputable def stage {T : ℕ → ℕ} (hT : StrictMono T) (h0 : T 0 = 0) (t : ℕ) : ℕ :=
  Classical.choose (stage_index_exists hT h0 t)

theorem stage_spec {T : ℕ → ℕ} (hT : StrictMono T) (h0 : T 0 = 0) (t : ℕ) :
    T (stage hT h0 t) ≤ t ∧ t < T (stage hT h0 t + 1) :=
  Classical.choose_spec (stage_index_exists hT h0 t)

private theorem stage_le_of_pos {T : ℕ → ℕ} (hT : StrictMono T) (h0 : T 0 = 0) {n t : ℕ}
    (hn : T n ≤ t) : n ≤ stage hT h0 t := by
  by_contra! h
  exact (not_le_of_gt (stage_spec hT h0 t).2) ((hT.monotone (Nat.succ_le_of_lt h)).trans hn)

theorem stage_mono {T : ℕ → ℕ} (hT : StrictMono T) (h0 : T 0 = 0) :
    Monotone (stage hT h0) := by
  intro t u htu
  exact stage_le_of_pos hT h0 ((stage_spec hT h0 t).1.trans htu)

theorem stage_tendsto {T : ℕ → ℕ} (hT : StrictMono T) (h0 : T 0 = 0) :
    Tendsto (stage hT h0) atTop atTop := by
  refine tendsto_atTop.2 fun n => eventually_atTop.2 ⟨T n, ?_⟩
  exact fun _ h => stage_le_of_pos hT h0 h

/-- A low excursion at any time of a finite stage. -/
def badStage (T : ℕ → ℕ) (n : ℕ) : Set (ℕ → ℕ) :=
  {path | ∃ t, T n ≤ t ∧ t < T (n + 1) ∧ path t ≤ n}

/-- Summability permits finitely many unsuccessful stages on each almost-sure path. -/
theorem escape_of_summable_stages (μ : Measure (ℕ → ℕ)) {T : ℕ → ℕ}
    (hT : StrictMono T) (h0 : T 0 = 0) (hsum : (∑' n, μ (badStage T n)) ≠ ∞) :
    ∀ᵐ path ∂μ, Tendsto path atTop atTop := by
  filter_upwards [MeasureTheory.ae_eventually_notMem hsum] with path hpath
  obtain ⟨N, hN⟩ := eventually_atTop.1 hpath
  apply tendsto_atTop.2
  intro L
  refine eventually_atTop.2 ⟨T (max N L), ?_⟩
  intro t ht
  let n := stage hT h0 t
  have hlate : max N L ≤ n := stage_le_of_pos hT h0 ht
  have hwn := stage_spec hT h0 t
  have ht' : n < path t := lt_of_not_ge (fun hlow =>
    hN n ((le_max_left N L).trans hlate) ⟨t, hwn.1, hwn.2, hlow⟩)
  exact ((le_max_right N L).trans hlate).trans ht'.le

theorem measure_escape_eq_one (μ : Measure (ℕ → ℕ)) [IsProbabilityMeasure μ]
    {T : ℕ → ℕ} (hT : StrictMono T) (h0 : T 0 = 0)
    (hsum : (∑' n, μ (badStage T n)) ≠ ∞) :
    μ {path | Tendsto path atTop atTop} = 1 := by
  calc
    μ {path | Tendsto path atTop atTop} = μ Set.univ := by
      apply measure_congr
      filter_upwards [escape_of_summable_stages μ hT h0 hsum] with path hp
      change Tendsto path atTop atTop = True
      exact eq_true hp
    _ = 1 := measure_univ

private noncomputable def bias (k : ℕ) : ℝ := 9 + (k : ℝ)

private noncomputable def errorBudget (k : ℕ) : ℝ := (1 / 2 : ℝ)^k

private theorem bias_gt (k : ℕ) : 8 < bias k := by unfold bias; linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem budget_pos (k : ℕ) : 0 < errorBudget k := by unfold errorBudget; positivity

private theorem phase_level_exists (k : ℕ) : ∃ R : ℕ, k < R ∧ ∀ x ≥ R,
    scale (bias k) x ≤ errorBudget k * scale (bias k) k := by
  have hp := mul_pos (budget_pos k) (scale_pos (bias_gt k) k)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((scale_tendsto_zero (bias k)).eventually_lt_const hp)
  refine ⟨max N (k + 1), by omega, fun x hx => (hN x ((le_max_left _ _).trans hx)).le⟩

private theorem stage_eq_of_between {T : ℕ → ℕ} (hT : StrictMono T) (h0 : T 0 = 0)
    {k t : ℕ} (hlo : T k ≤ t) (hhi : t < T (k + 1)) : stage hT h0 t = k := by
  apply le_antisymm _ (stage_le_of_pos hT h0 hlo)
  by_contra! h
  exact (not_le_of_gt hhi) ((hT.monotone (Nat.succ_le_of_lt h)).trans (stage_spec hT h0 t).1)

/-- Choose each stage length deterministically, using the next stage's safe level.
No constraint is imposed on the outcome of any previous stage. -/
theorem deterministic_phase_plan :
    ∃ (T : ℕ → ℕ) (a : ℕ → ℝ) (R : ℕ → ℕ),
      StrictMono T ∧ T 0 = 0 ∧ (∀ t, 8 < a t) ∧ Monotone a ∧ Tendsto a atTop atTop ∧
      (∀ k t, T k ≤ t → t < T (k+1) → a (t+1) = bias k) ∧
      (∀ k x, R k ≤ x → scale (bias k) x ≤ errorBudget k * scale (bias k) k) ∧
      ∀ k x, ((average (bias k))^[T (k+1) - T k] (fun y => if y ≤ R (k+1) then 1 else 0)) x ≤
        errorBudget k := by
  classical
  choose R hRle hR using phase_level_exists
  choose D hDpos hD using fun k => homogeneous_checkpoint (bias_gt k) (budget_pos k) (R (k + 1))
  let T : ℕ → ℕ := fun n => Nat.rec 0 (fun k t => t + D k) n
  have hzero : T 0 = 0 := rfl
  have hrec (k : ℕ) : T (k + 1) = T k + D k := rfl
  have hstrict : StrictMono T := strictMono_nat_of_lt_succ (fun k => by rw [hrec]; exact Nat.lt_add_of_pos_right (hDpos k))
  let a : ℕ → ℝ := fun t => bias (stage hstrict hzero (t - 1))
  have hpos : ∀ t, 8 < a t := fun _ => bias_gt _
  have hm : Monotone a := by
    intro i j hij
    have hsub : i - 1 ≤ j - 1 := Nat.sub_le_sub_right hij _
    have hst := stage_mono hstrict hzero hsub
    change bias (stage hstrict hzero (i - 1)) ≤ bias (stage hstrict hzero (j - 1))
    unfold bias
    exact add_le_add le_rfl (by exact_mod_cast hst)
  have hlim : Tendsto a atTop atTop := by
    refine tendsto_atTop.2 fun y => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge y
    refine eventually_atTop.2 ⟨T n + 1, fun t ht => ?_⟩
    have hb := stage_le_of_pos hstrict hzero (show T n ≤ t - 1 by omega)
    change y ≤ bias (stage hstrict hzero (t - 1))
    have hc : (n : ℝ) ≤ stage hstrict hzero (t - 1) := by exact_mod_cast hb
    unfold bias
    linarith
  refine ⟨T, a, R, hstrict, hzero, hpos, hm, hlim, ?_, hR, ?_⟩
  · intro k t ht ht'
    change bias (stage hstrict hzero (t + 1 - 1)) = bias k
    rw [Nat.add_sub_cancel, stage_eq_of_between hstrict hzero ht ht']
  · intro k x
    rw [hrec, Nat.add_sub_cancel_left]
    exact hD k x


private theorem errorBudget_succ_le (k : ℕ) : errorBudget (k+1) ≤ errorBudget k := by
  unfold errorBudget
  rw [pow_succ]
  exact mul_le_of_le_one_right (by positivity) (by norm_num)

/-- With this deterministic schedule the path goes to infinity almost surely. -/
theorem exists_escaping_pathLaw :
    ∃ (a : ℕ → ℝ) (ha : ∀ t, 8 < a t), Monotone a ∧ Tendsto a atTop atTop ∧
      pathLaw a ha 0 {p | Tendsto p atTop atTop} = 1 := by
  obtain ⟨T, a, R, hT, hT0, ha, hmono, hlim, hconst, hscale, hend⟩ := deterministic_phase_plan
  let μ := pathLaw a ha 0
  have hend_time (k : ℕ) : T k + (T (k+1) - T k) = T (k+1) :=
    Nat.add_sub_of_le (hT.monotone (Nat.le_succ k))
  have hcheck (k : ℕ) : μ (lowAt (R (k+1)) (T (k+1))) ≤ ENNReal.ofReal (errorBudget k) := by
    have hb := pathLaw_low_endpoint_le a ha (bias_gt k) (s := T k) (d := T (k+1) - T k)
      (R (k+1)) 0 (fun t h₁ h₂ => hconst k t h₁ (by rwa [hend_time] at h₂)) (hend k)
    rwa [hend_time] at hb
  have hbad (k : ℕ) : μ (badStage T k) ≤ μ (lowAt (R k) (T k)) + ENNReal.ofReal (errorBudget k) := by
    have hb := pathLaw_low_interval_le a ha (bias_gt k) (s := T k) (d := T (k+1) - T k) k (R k) 0
      (fun t h₁ h₂ => hconst k t h₁ (by rwa [hend_time] at h₂)) (hscale k)
    rw [hend_time] at hb
    refine (measure_mono ?_).trans hb
    rintro p ⟨t, ht, ht', hlo⟩
    exact ⟨t, ht, ht'.le, hlo⟩
  let E := fun k => ENNReal.ofReal (errorBudget k)
  have hsumE : (∑' k, E k) ≠ ∞ := by
    change (∑' k, ENNReal.ofReal (errorBudget k)) ≠ ∞
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (budget_pos k).le) (by
      unfold errorBudget
      exact summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  have htail (k : ℕ) : μ (badStage T (k+1)) ≤ E k + E k := by
    exact (hbad (k+1)).trans (add_le_add (hcheck k) (ENNReal.ofReal_le_ofReal (errorBudget_succ_le k)))
  have hsumtail : (∑' k, μ (badStage T (k+1))) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum htail)
    rw [ENNReal.tsum_add, ENNReal.add_ne_top]
    exact ⟨hsumE, hsumE⟩
  have hsum : (∑' k, μ (badStage T k)) ≠ ∞ := by
    rw [tsum_eq_zero_add' ENNReal.summable, ENNReal.add_ne_top]
    exact ⟨measure_ne_top μ _, hsumtail⟩
  exact ⟨a, ha, hmono, hlim, measure_escape_eq_one μ hT hT0 hsum⟩


private noncomputable def transitionValue (a : ℝ) (x y : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (if y = x then hold a x else if y = x + 1 then up a x else if y + 1 = x then down a x else 0)

private def cylinder {n : ℕ} (seg : Fin (n + 1) → ℕ) : Set (ℕ → ℕ) :=
  {p | ∀ i : Fin (n + 1), p i.val = seg i}

private theorem cylinder_measurable {n : ℕ} (seg : Fin (n + 1) → ℕ) : MeasurableSet (cylinder seg) := by
  have he : cylinder seg = ⋂ i : Fin (n + 1), {p : ℕ → ℕ | p i.val = seg i} := by
    ext p
    simp [cylinder]
  rw [he]
  refine MeasurableSet.iInter fun i => ?_
  exact (MeasurableSet.singleton (seg i)).preimage (measurable_pi_apply i.val)

private theorem cylinder_indicator_depends {n : ℕ} (seg : Fin (n + 1) → ℕ) :
    DependsOn ((cylinder seg).indicator (fun _ => (1 : ℝ≥0∞))) (↑(Finset.Iic n) : Set ℕ) := by
  intro p q hpq
  have he : p ∈ cylinder seg ↔ q ∈ cylinder seg := by
    have h (i : Fin (n + 1)) : p i.val = q i.val := hpq i.val
      (Finset.mem_coe.mpr (Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.isLt)))
    exact ⟨fun hp i => (h i).symm.trans (hp i), fun hq i => (h i).trans (hq i)⟩
  by_cases hp : p ∈ cylinder seg
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (he.mp hp)]
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (fun hq => hp (he.mpr hq))]

private theorem cylinder_succ_iff {n : ℕ} (seg : Fin (n + 2) → ℕ) (p : ℕ → ℕ) :
    p ∈ cylinder seg ↔ p ∈ cylinder (fun i : Fin (n + 1) => seg i.castSucc) ∧ p (n + 1) = seg (Fin.last (n + 1)) := by
  constructor
  · intro hp
    exact ⟨fun i => hp i.castSucc, hp (Fin.last (n + 1))⟩
  · rintro ⟨hp, hf⟩ i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hf
    · exact hp j

private theorem cylinder_update_succ {n : ℕ} (seg : Fin (n + 2) → ℕ) (p : ℕ → ℕ) (y : ℕ) :
    Function.update p (n + 1) y ∈ cylinder seg ↔
      p ∈ cylinder (fun i : Fin (n + 1) => seg i.castSucc) ∧ y = seg (Fin.last (n + 1)) := by
  rw [cylinder_succ_iff, Function.update_self]
  have he : Function.update p (n + 1) y ∈ cylinder (fun i : Fin (n + 1) => seg i.castSucc) ↔
      p ∈ cylinder (fun i : Fin (n + 1) => seg i.castSucc) := by
    constructor
    · intro hp i
      exact (Function.update_of_ne i.isLt.ne _ _).symm.trans (hp i)
    · intro hp i
      exact (Function.update_of_ne i.isLt.ne _ _).trans (hp i)
  rw [he]

set_option maxHeartbeats 900000 in
private theorem pathLaw_cylinder_succ (schedule : ℕ → ℝ) (ha : ∀ t, 8 < schedule t)
    {n : ℕ} (seg : Fin (n + 2) → ℕ) (x₀ : ℕ) :
    pathLaw schedule ha x₀ (cylinder seg) =
      pathLaw schedule ha x₀ (cylinder (fun i : Fin (n + 1) => seg i.castSucc)) *
        transitionValue (schedule (n+1)) (seg (Fin.last n).castSucc) (seg (Fin.last (n + 1))) := by
  classical
  haveI (t : ℕ) : IsMarkovKernel (enterStep schedule t) := enterStep_markov schedule ha t
  let μ := pathLaw schedule ha x₀
  let S := cylinder seg
  let P := cylinder (fun i : Fin (n + 1) => seg i.castSucc)
  let y := seg (Fin.last (n + 1))
  let x := seg (Fin.last n).castSucc
  let w := transitionValue (schedule (n+1)) x y
  let f := S.indicator (fun _ => (1 : ℝ≥0∞))
  have hmf : Measurable f := measurable_const.indicator (cylinder_measurable seg)
  have hcond (p : ℕ → ℕ) :
      Kernel.lmarginalPartialTraj (enterStep schedule) n (n+1) f p = P.indicator (fun _ => w) p := by
    rw [Kernel.lmarginalPartialTraj_succ (κ := enterStep schedule) n hmf p]
    change (∫⁻ z, f (Function.update p (n+1) z) ∂stepMeasure (schedule (n+1)) (p n)) = _
    by_cases hp : p ∈ P
    · have hx : p n = x := hp (Fin.last n)
      rw [hx, Set.indicator_of_mem hp]
      calc
        _ = ∫⁻ z, ({y} : Set ℕ).indicator (fun _ => (1 : ℝ≥0∞)) z ∂stepMeasure (schedule (n+1)) x := by
          apply lintegral_congr
          intro z
          have he := cylinder_update_succ seg p z
          by_cases hz : z = y
          · have hfull : Function.update p (n+1) z ∈ S := he.mpr ⟨hp, hz⟩
            rw [show f (Function.update p (n+1) z) = 1 from Set.indicator_of_mem hfull _,
              Set.indicator_of_mem (Set.mem_singleton_iff.mpr hz)]
          · have hfull : Function.update p (n+1) z ∉ S := fun h => hz (he.mp h).2
            rw [show f (Function.update p (n+1) z) = 0 from Set.indicator_of_notMem hfull _,
              Set.indicator_of_notMem (fun h => hz (Set.mem_singleton_iff.mp h))]
        _ = w := by
          rw [lintegral_indicator (MeasurableSet.singleton y), lintegral_const, one_mul]
          simp only [Measure.restrict_apply_univ]
          exact stepMeasure_singleton _ _ _
    · rw [Set.indicator_of_notMem hp]
      have hf0 (z : ℕ) : f (Function.update p (n+1) z) = 0 :=
        Set.indicator_of_notMem (fun h => hp ((cylinder_update_succ seg p z).mp h).1) _
      simp [hf0]
  change μ S = μ P * w
  calc
    μ S = ∫⁻ p, f p ∂μ := (lintegral_indicator_one_eq μ (cylinder_measurable seg)).symm
    _ = ∫⁻ p, Kernel.lmarginalPartialTraj (enterStep schedule) n (n+1) f p ∂μ :=
      lintegral_pathLaw_condition schedule ha x₀ f hmf (Nat.le_succ n) (cylinder_indicator_depends seg)
    _ = ∫⁻ p, P.indicator (fun _ => w) p ∂μ := lintegral_congr hcond
    _ = μ P * w := by
      rw [lintegral_indicator (cylinder_measurable _), lintegral_const, Measure.restrict_apply_univ, mul_comm]

set_option maxHeartbeats 900000 in
/-- Cylinder probabilities satisfy the exact finite product formula. -/
theorem pathLaw_cylinder (schedule : ℕ → ℝ) (ha : ∀ t, 8 < schedule t)
    (x₀ n : ℕ) (seg : Fin (n + 1) → ℕ) :
    pathLaw schedule ha x₀ (cylinder seg) =
      if seg 0 = x₀ then
        ∏ i : Fin n, transitionValue (schedule (i.val + 1)) (seg i.castSucc) (seg i.succ)
      else 0 := by
  classical
  induction n with
  | zero =>
    let S := cylinder seg
    let f := S.indicator (fun _ => (1 : ℝ≥0∞))
    change pathLaw schedule ha x₀ S = _
    rw [← lintegral_indicator_one_eq _ (cylinder_measurable seg),
      lintegral_pathLaw_prefix schedule ha x₀ f (measurable_const.indicator (cylinder_measurable seg))
        (cylinder_indicator_depends seg), Kernel.lmarginalPartialTraj_le (enterStep schedule) le_rfl
        (measurable_const.indicator (cylinder_measurable seg))]
    by_cases h : seg 0 = x₀
    · have hs : (fun _ => x₀) ∈ cylinder seg := by intro i; simpa [Fin.eq_zero i] using h.symm
      simp [f, Set.indicator_of_mem hs, h]
    · have hs : (fun _ => x₀) ∉ cylinder seg := fun hp => h (hp 0).symm
      simp [f, Set.indicator_of_notMem hs, h]
  | succ n ih =>
    rw [pathLaw_cylinder_succ schedule ha seg x₀, ih, Fin.prod_univ_castSucc]
    change (if seg 0 = x₀ then _ else 0) * _ = _
    by_cases h : seg 0 = x₀
    · simp only [if_pos h, Fin.val_last, Fin.succ_last, Fin.val_castSucc, Fin.succ_castSucc]
    · simp [h]

end StairEscape


open StairEscape in
theorem OMA.solution : type_of% @OMA.S_arxiv_1808_10121.main := by
  obtain ⟨a, ha, hm, ht, he⟩ := exists_escaping_pathLaw
  refine ⟨a, fun n => (ha n).le, hm, ht, pathLaw a ha 0, inferInstance, ?_, he⟩
  intro n seg
  exact pathLaw_cylinder a ha 0 n seg
