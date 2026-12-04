import OMAStatements.S_mo_177018

/-!
Dense visiting gives both extremal geometry conclusions by targeting opposite
corners and configurations concentrated at the origin. The remaining
hypotheses concern the torus orbit and the two-molecule examples.
-/

namespace OMA.R_mo_177018_R1

open MeasureTheory OMA.S_mo_177018
open scoped BigOperators

theorem reflect_mem (r : ℝ) : reflect r ∈ Set.Icc 0 1 := by
  unfold reflect
  have lower := Int.fract_nonneg (r / 2)
  have upper := Int.fract_lt_one (r / 2)
  have absBound : |2 * Int.fract (r / 2) - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨sub_nonneg.mpr absBound, sub_le_self _ (abs_nonneg _)⟩

theorem separation_upper {d : ℕ} {a b : Fin d → ℝ}
    (ha : ∀ j, a j ∈ Set.Icc 0 1) (hb : ∀ j, b j ∈ Set.Icc 0 1) :
    separation a b ≤ Real.sqrt d := by
  unfold separation
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
      have h : |a j - b j| ≤ 1 := abs_le.mpr ⟨by linarith [(ha j).1, (hb j).2],
        by linarith [(ha j).2, (hb j).1]⟩
      nlinarith [sq_abs (a j - b j), abs_nonneg (a j - b j)]
    _ = _ := by simp

theorem separation_lower {d : ℕ} {a b : Fin d → ℝ} {q : ℝ}
    (nonnegative : 0 ≤ q) (distances : ∀ j, q ≤ b j - a j) :
    q * Real.sqrt d ≤ separation a b := by
  have bound : (d : ℝ) * q ^ 2 ≤ ∑ j, (a j - b j) ^ 2 := by
    calc
      _ = ∑ _ : Fin d, q ^ 2 := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
        have h := pow_le_pow_left₀ nonnegative (distances j) 2
        nlinarith
  unfold separation
  have h := Real.sqrt_le_sqrt bound
  rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq nonnegative, mul_comm] at h
  exact h

theorem farthest_from_others {n d : ℕ} (many : 2 ≤ n) (positiveDim : 0 < d)
    {x v : Configuration n d} (dense : VisitsEveryConfiguration x v) (i : Fin n) :
    IsLUB {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧
      ∀ j : Fin n, j ≠ i → r ≤ separation (position x v t i) (position x v t j)}
      (Real.sqrt d) := by
  classical
  have rootPositive : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast positiveDim)
  constructor
  · rintro r ⟨t, _, all⟩
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr many
    obtain ⟨j, ne⟩ := exists_ne i
    exact (all j ne).trans (separation_upper (fun k => reflect_mem _) fun k => reflect_mem _)
  · intro r upper
    by_contra! small
    let q := (max r 0 / Real.sqrt (d : ℝ) + 1) / 2
    have baseLess : max r 0 / Real.sqrt (d : ℝ) < 1 := by
      apply (div_lt_iff₀ rootPositive).mpr
      simpa using max_lt small rootPositive
    have qNonnegative : 0 ≤ q := by
      dsimp [q]
      have := div_nonneg (le_max_right r 0) rootPositive.le
      linarith
    have qSmall : q < 1 := by dsimp [q]; linarith
    have rLess : r < q * Real.sqrt (d : ℝ) := by
      apply (div_lt_iff₀ rootPositive).mp
      refine (div_le_div_of_nonneg_right (le_max_left r 0) rootPositive.le).trans_lt ?_
      dsimp [q]
      linarith
    let δ := (1 - q) / 2
    have δPositive : 0 < δ := by dsimp [δ]; linarith
    let corner : Configuration n d := fun j _ => if j = i then 0 else 1
    have cornerMem : corner ∈ unitCube n d := by
      intro j k
      by_cases hj : j = i <;> simp [corner, hj]
    obtain ⟨t, time, near⟩ := dense corner cornerMem δ δPositive
    have membership : q * Real.sqrt (d : ℝ) ∈
        {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧
          ∀ j : Fin n, j ≠ i → r ≤ separation (position x v t i) (position x v t j)} := by
      refine ⟨t, time, fun j ne => separation_lower qNonnegative ?_⟩
      intro k
      have nearI : |position x v t i k - 0| < δ := by simpa [corner] using near i k
      have nearJ : |position x v t j k - 1| < δ := by simpa [corner, ne] using near j k
      have iUpper := (abs_lt.mp nearI).2
      have jLower := (abs_lt.mp nearJ).1
      dsimp [δ] at *
      linarith
    exact (not_le_of_gt rLess) (upper membership)

theorem minimum_spread {n d : ℕ} (positiveDim : 0 < d)
    {x v : Configuration n d} (dense : VisitsEveryConfiguration x v) :
    IsGLB {vol : ℝ | ∃ t side : ℝ, 0 ≤ t ∧ 0 ≤ side ∧
      FitsInSubcube (position x v t) side ∧ vol = side ^ d} 0 := by
  constructor
  · rintro vol ⟨t, side, time, hside, fit, rfl⟩
    exact pow_nonneg hside d
  · intro a lower
    by_contra! aPositive
    let δ : ℝ := min 1 (a / 2)
    have δPositive : 0 < δ := lt_min zero_lt_one (by positivity)
    have δLeOne : δ ≤ 1 := min_le_left _ _
    have δSmall : δ < a := (min_le_right _ _).trans_lt (by linarith)
    let target : Configuration n d := fun _ _ => 0
    have htarget : target ∈ unitCube n d := by intro i j; simp [target]
    obtain ⟨t, time, near⟩ := dense target htarget δ δPositive
    have fit : FitsInSubcube (position x v t) δ := by
      refine ⟨fun _ => 0, fun j => ⟨le_rfl, by simpa using δLeOne, ?_⟩⟩
      intro i
      have nonnegative : 0 ≤ position x v t i j := (reflect_mem _).1
      have upper := (abs_lt.mp (near i j)).2
      exact ⟨nonnegative, by simpa [target] using upper.le⟩
    have aLe : a ≤ δ ^ d := lower ⟨t, δ, time, δPositive.le, fit, rfl⟩
    have powerLe : δ ^ d ≤ δ := by
      simpa using pow_le_pow_of_le_one δPositive.le δLeOne (Nat.one_le_iff_ne_zero.mpr positiveDim.ne')
    exact (not_le_of_gt δSmall) (aLe.trans powerLe)

def H1 : Prop := ∀ (n d : ℕ) (x v : Configuration n d), x ∈ unitCube n d →
  (VisitsEveryConfiguration x v ↔ NoIntegerRelation v)

def H2 : Prop := ∀ (x v : Configuration 2 2), x ∈ unitCube 2 2 →
  MeetsSpeedAndAngleConditions v → ∃ t : ℝ, 0 ≤ t ∧
    2 / 3 ≤ separation (position x v t 0) (position x v t 1)

def H3 : Prop := MeetsSpeedAndAngleConditions exampleVelocity

def H4 : Prop :=
  (∀ ε : ℝ, 0 < ε → 0 < volume {x : Configuration 2 2 |
    x ∈ unitCube 2 2 ∧ CollisionFree x exampleVelocity ∧ ∀ t : ℝ, 0 ≤ t →
      separation (position x exampleVelocity t 0) (position x exampleVelocity t 1) < 2 / 3 + ε}) ∧
  0 < volume {x : Configuration 2 2 |
    x ∈ unitCube 2 2 ∧ CollisionFree x exampleVelocity ∧ ∀ t : ℝ, 0 ≤ t →
      ¬ FitsInSubcube (position x exampleVelocity t) (1 / 20)}

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_177018.main := by
  intro dense separationTwo angleExample obstruction
  refine ⟨dense, ?_, separationTwo, angleExample, obstruction⟩
  intro n d hn hd x v hx independent
  have visits := (dense n d x v hx).mpr independent
  exact ⟨farthest_from_others hn hd visits, minimum_spread hd visits⟩

end OMA.R_mo_177018_R1

namespace LonelyMoleculeAngles

open OMA.S_mo_177018

def speedSquare (i : Fin 2) : ℕ := if i = 0 then 5 else 37

def coordinateSquareRatio (i j : Fin 2) : ℚ :=
  if i = 0 then (if j = 0 then 1 / 5 else 4 / 5)
  else (if j = 0 then 1 / 37 else 36 / 37)

theorem example_speed_sq (i : Fin 2) :
    (separation (exampleVelocity i) 0) ^ 2 = (speedSquare i : ℝ) := by
  fin_cases i <;> norm_num [separation, exampleVelocity, speedSquare, Fin.sum_univ_two]

theorem example_cos_sq (i j : Fin 2) :
    Real.cos (axisAngle exampleVelocity i j) ^ 2 = (coordinateSquareRatio i j : ℝ) := by
  let v := exampleVelocity i j
  let s := separation (exampleVelocity i) 0
  have vNonnegative : 0 ≤ v := by
    fin_cases i <;> fin_cases j <;> norm_num [v, exampleVelocity]
  have sNonnegative : 0 ≤ s := Real.sqrt_nonneg _
  have speed : s ^ 2 = (speedSquare i : ℝ) := example_speed_sq i
  have massPositive : (0 : ℝ) < speedSquare i := by
    fin_cases i <;> norm_num [speedSquare]
  have sPositive : 0 < s := by
    by_contra! notPos
    have zero : s = 0 := le_antisymm notPos sNonnegative
    rw [zero] at speed
    norm_num at speed
    linarith
  have componentLe : v ^ 2 ≤ s ^ 2 := by
    rw [speed]
    fin_cases i <;> fin_cases j <;> norm_num [v, exampleVelocity, speedSquare]
  have vLe : v ≤ s := (pow_le_pow_iff_left₀ vNonnegative sNonnegative (by decide : 2 ≠ 0)).mp componentLe
  change Real.cos (Real.arccos (v / s)) ^ 2 = _
  rw [Real.cos_arccos
    ((by norm_num : (-1 : ℝ) ≤ 0).trans (div_nonneg vNonnegative sNonnegative))
    ((div_le_one sPositive).mpr vLe), div_pow, speed]
  fin_cases i <;> fin_cases j <;> norm_num [v, exampleVelocity, speedSquare, coordinateSquareRatio]

theorem irrational_angle_of_double_cos {θ : ℝ} {q : ℚ}
    (hcos : Real.cos (2 * θ) = q)
    (excluded : (q : ℝ) ∉ ({-1, -1 / 2, 0, 1 / 2, 1} : Set ℝ)) :
    Irrational (θ / Real.pi) := by
  by_contra rational
  obtain ⟨r, hr⟩ := exists_rat_of_not_irrational rational
  have theta : θ = (r : ℝ) * Real.pi := (div_eq_iff Real.pi_ne_zero).mp hr
  have hRat : ∃ u : ℚ, 2 * θ = (u : ℝ) * Real.pi := by
    refine ⟨2 * r, ?_⟩
    rw [theta]
    push_cast
    ring
  have h := niven hRat ⟨q, hcos⟩
  exact excluded (hcos ▸ h)

theorem example_angles_distinct :
    Function.Injective (fun ij : Fin 2 × Fin 2 => axisAngle exampleVelocity ij.1 ij.2) := by
  have ratiosDistinct :
      Function.Injective (fun ij : Fin 2 × Fin 2 => coordinateSquareRatio ij.1 ij.2) := by
    decide +kernel
  intro ij kl h
  apply ratiosDistinct
  have eq := congrArg (fun θ : ℝ => Real.cos θ ^ 2) h
  rw [example_cos_sq, example_cos_sq] at eq
  exact_mod_cast eq

theorem example_angles_irrational (i j : Fin 2) :
    Irrational (axisAngle exampleVelocity i j / Real.pi) := by
  let q : ℚ := 2 * coordinateSquareRatio i j - 1
  apply irrational_angle_of_double_cos (q := q)
  · rw [Real.cos_two_mul, example_cos_sq]
    norm_num [q]
  · fin_cases i <;> fin_cases j <;> norm_num [q, coordinateSquareRatio]

end LonelyMoleculeAngles

open LonelyMoleculeAngles in
theorem LonelyMoleculeAngles.example_meets_conditions : OMA.R_mo_177018_R1.H3 := by
  refine ⟨?_, example_angles_distinct, example_angles_irrational⟩
  intro i j h
  have massDistinct : Function.Injective speedSquare := by decide +kernel
  apply massDistinct
  have eq := congrArg (fun s : ℝ => s ^ 2) h
  rw [example_speed_sq, example_speed_sq] at eq
  exact_mod_cast eq

namespace LonelyMolecule

private theorem shift_near_integer (x δ R : ℝ) (hd : 0 < δ) (hR : δ ≤ 2 * R) :
    ∃ n : ℕ, ∃ k : ℤ, |x + (n : ℝ) * δ - k| ≤ R := by
  let k := ⌈x + R⌉
  have hk : x + R ≤ (k : ℝ) := Int.le_ceil _
  let q := ((k : ℝ) - R - x) / δ
  have hq : 0 ≤ q := div_nonneg (by linarith) hd.le
  have hceil : 0 ≤ ⌈q⌉ := by exact_mod_cast hq.trans (Int.le_ceil q)
  let n := (⌈q⌉).toNat
  have hcast : (n : ℝ) = (⌈q⌉ : ℤ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg hceil)
  have hlow : q ≤ (n : ℝ) := by rw [hcast]; exact Int.le_ceil q
  have hhigh : (n : ℝ) < q + 1 := by rw [hcast]; exact Int.ceil_lt_add_one q
  have hprod : (k : ℝ) - R - x ≤ (n : ℝ) * δ := (div_le_iff₀ hd).mp hlow
  have hnext := mul_lt_mul_of_pos_right hhigh hd
  have hqδ : q * δ = (k : ℝ) - R - x := div_mul_cancel₀ _ hd.ne'
  refine ⟨n, k, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith
  · rw [add_mul, hqδ, one_mul] at hnext
    linarith

private theorem near_integer_half (x : ℝ) : ∃ k : ℤ, |x - k| ≤ 1 / 2 := by
  let k := ⌊x + 1 / 2⌋
  exact ⟨k, abs_le.mpr ⟨by linarith [Int.floor_le (x + 1 / 2)],
    by linarith [Int.lt_floor_add_one (x + 1 / 2)]⟩⟩

/-- Two increasing affine phases of different slopes can simultaneously lie
within one third of an odd integer at a nonnegative time. -/
theorem simultaneous_odd_centres (u v a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ (t : ℝ) (p q : ℤ), 0 ≤ t ∧
      |u + t * a - (2 * (p : ℝ) + 1)| ≤ 1 / 3 ∧
      |v + t * b - (2 * (q : ℝ) + 1)| ≤ 1 / 3 := by
  let r := b / a
  let R := (1 + r) / 6
  let p₀ := ⌈u / 2⌉
  let t₀ := (2 * (p₀ : ℝ) + 1 - u) / a
  let x := (v + t₀ * b - 1) / 2
  have hr : 1 < r := (lt_div_iff₀ ha).mpr (by simpa using hab)
  have h₀ : 1 ≤ t₀ * a := by
    dsimp [t₀]
    rw [div_mul_cancel₀ _ ha.ne']
    linarith [Int.le_ceil (u / 2)]
  have hnear : ∃ n : ℕ, ∃ k : ℤ, |x + (n : ℝ) * (r - 1) - k| ≤ R := by
    by_cases htwo : 2 ≤ r
    · obtain ⟨k, hk⟩ := near_integer_half x
      refine ⟨0, k, ?_⟩
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact hk.trans (by dsimp [R]; linarith)
    · exact shift_near_integer x (r - 1) R (by linarith) (by dsimp [R]; linarith)
  obtain ⟨n, k, hk⟩ := hnear
  let p := p₀ + (n : ℤ)
  let q := k + (n : ℤ)
  let t₁ := t₀ + 2 * (n : ℝ) / a
  let e := 2 * (q : ℝ) + 1 - (v + t₁ * b)
  let shift := e / (a + b)
  have hden : 0 < a + b := by linarith
  have hid : u + t₁ * a = 2 * (p : ℝ) + 1 := by
    dsimp [t₁, t₀, p]
    push_cast
    field_simp
    ring
  have he : e = -2 * (x + (n : ℝ) * (r - 1) - k) := by
    dsimp [e, q, t₁, x, r]
    push_cast
    field_simp
    ring
  have heBound : |e| ≤ 2 * R := by
    rw [he, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    linarith
  have hs : |shift * a| ≤ 1 / 3 := by
    rw [abs_mul, abs_of_pos ha, show |shift| = |e| / (a + b) by simp [shift, abs_div, abs_of_pos hden]]
    calc
      _ ≤ 2 * R / (a + b) * a := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right heBound hden.le) ha.le
      _ = _ := by dsimp [R, r]; field_simp; ring
  have hprod : shift * (a + b) = e := div_mul_cancel₀ _ hden.ne'
  refine ⟨t₁ + shift, p, q, ?_, ?_, ?_⟩
  · apply nonneg_of_mul_nonneg_left _ ha
    rw [add_mul]
    have ht₀ : t₀ ≤ t₁ := le_add_of_nonneg_right (by positivity : 0 ≤ 2 * (n : ℝ) / a)
    have ht : 1 ≤ t₁ * a := h₀.trans (mul_le_mul_of_nonneg_right ht₀ ha.le)
    linarith [(abs_le.mp hs).1]
  · rw [show u + (t₁ + shift) * a - (2 * (p : ℝ) + 1) = shift * a by linarith]
    exact hs
  · rw [show v + (t₁ + shift) * b - (2 * (q : ℝ) + 1) = -(shift * a) by
      dsimp [e] at hprod
      rw [mul_add] at hprod
      linarith, abs_neg]
    exact hs

end LonelyMolecule

namespace LonelyMolecule

open OMA.S_mo_177018

theorem reflect_add_evenInt (a : ℝ) (k : ℤ) : reflect (a + 2 * (k : ℝ)) = reflect a := by
  unfold reflect
  rw [show (a + 2 * (k : ℝ)) / 2 = a / 2 + k by ring, Int.fract_add_intCast]

theorem reflect_neg (a : ℝ) : reflect (-a) = reflect a := by
  unfold reflect
  rw [show -a / 2 = -(a / 2) by ring]
  by_cases h : Int.fract (a / 2) = 0
  · rw [Int.fract_neg_eq_zero.mpr h, h]
  · rw [Int.fract_neg h, show 2 * (1 - Int.fract (a / 2)) - 1 =
      -(2 * Int.fract (a / 2) - 1) by ring, abs_neg]

theorem reflect_range (a : ℝ) : reflect a ∈ Set.Icc 0 1 := by
  unfold reflect
  have hl := Int.fract_nonneg (a / 2)
  have hu := Int.fract_lt_one (a / 2)
  refine ⟨sub_nonneg.mpr (abs_le.mpr ⟨by linarith, by linarith⟩), ?_⟩
  linarith [abs_nonneg (2 * Int.fract (a / 2) - 1)]

theorem reflect_eq_abs_of_small (a : ℝ) (ha : |a| ≤ 1) : reflect a = |a| := by
  have idOn (u : ℝ) (h₀ : 0 ≤ u) (h₁ : u ≤ 1) : reflect u = u := by
    unfold reflect
    rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩, abs_of_nonpos (by linarith)]
    ring
  by_cases h : 0 ≤ a
  · rw [abs_of_nonneg h] at ha ⊢
    exact idOn a h ha
  · rw [abs_of_nonpos (le_of_not_ge h)] at ha ⊢
    exact (reflect_neg a).symm.trans (idOn (-a) (by linarith) ha)

theorem reflect_ge_of_near_odd (x : ℝ) (k : ℤ) (h : |x - (2 * (k : ℝ) + 1)| ≤ 1 / 3) :
    2 / 3 ≤ reflect x := by
  let y := x - 2 * (k : ℝ)
  have hxy : x = y + 2 * (k : ℝ) := by dsimp [y]; ring
  have hd : |y - 1| ≤ 1 / 3 := by
    change |x - 2 * (k : ℝ) - 1| ≤ _
    rw [show x - 2 * (k : ℝ) - 1 = x - (2 * (k : ℝ) + 1) by ring]
    exact h
  have hs := abs_le.mp hd
  rw [hxy, reflect_add_evenInt]
  unfold reflect
  rw [Int.fract_eq_self.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩,
    show 2 * (y / 2) - 1 = y - 1 by ring]
  linarith

theorem reflect_decompose (a : ℝ) :
    ∃ k : ℤ, a = 2 * (k : ℝ) + reflect a ∨ a = 2 * (k : ℝ) - reflect a := by
  let u := 2 * Int.fract (a / 2)
  let k := ⌊a / 2⌋
  have ha : a = 2 * (k : ℝ) + u := by simp only [u, k, Int.fract]; ring
  change ∃ k : ℤ, a = 2 * (k : ℝ) + (1 - |u - 1|) ∨ a = 2 * (k : ℝ) - (1 - |u - 1|)
  by_cases h : u ≤ 1
  · exact ⟨k, Or.inl (by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith)⟩
  · refine ⟨k + 1, Or.inr ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
    push_cast
    linarith

theorem reflect_pair_difference (a b : ℝ) :
    |reflect a - reflect b| = reflect (a + b) ∨ |reflect a - reflect b| = reflect (a - b) := by
  let d := reflect a - reflect b
  have hd : |d| ≤ 1 := by
    have ha := reflect_range a
    have hb := reflect_range b
    exact abs_le.mpr ⟨by dsimp [d]; linarith [ha.1, hb.2],
      by dsimp [d]; linarith [ha.2, hb.1]⟩
  have hpos := reflect_eq_abs_of_small d hd
  have hneg : reflect (-d) = |d| := (reflect_neg d).trans hpos
  obtain ⟨p, hp | hp⟩ := reflect_decompose a <;> obtain ⟨q, hq | hq⟩ := reflect_decompose b
  · have he : a - b = d + 2 * ((p - q : ℤ) : ℝ) := by dsimp [d]; push_cast; linarith
    exact Or.inr (by rw [he, reflect_add_evenInt, hpos])
  · have he : a + b = d + 2 * ((p + q : ℤ) : ℝ) := by dsimp [d]; push_cast; linarith
    exact Or.inl (by rw [he, reflect_add_evenInt, hpos])
  · have he : a + b = -d + 2 * ((p + q : ℤ) : ℝ) := by dsimp [d]; push_cast; linarith
    exact Or.inl (by rw [he, reflect_add_evenInt, hneg])
  · have he : a - b = -d + 2 * ((p - q : ℤ) : ℝ) := by dsimp [d]; push_cast; linarith
    exact Or.inr (by rw [he, reflect_add_evenInt, hneg])

theorem separation_of_good_sum_and_difference (a b : ℝ)
    (hadd : 2 / 3 ≤ reflect (a + b)) (hsub : 2 / 3 ≤ reflect (a - b)) :
    2 / 3 ≤ |reflect a - reflect b| := by
  rcases reflect_pair_difference a b with h | h
  · exact hadd.trans h.ge
  · exact hsub.trans h.ge

private noncomputable def orient (x a : ℝ) : ℝ := if 0 ≤ a then x else -x

private theorem reflect_orient (x a t : ℝ) :
    reflect (orient x a + t * |a|) = reflect (x + t * a) := by
  by_cases ha : 0 ≤ a
  · simp [orient, ha, abs_of_nonneg ha]
  · rw [orient, if_neg ha, abs_of_nonpos (le_of_not_ge ha),
      show -x + t * -a = -(x + t * a) by ring, reflect_neg]

theorem simultaneous_good_reflections (x y a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : |a| ≠ |b|) : ∃ t : ℝ, 0 ≤ t ∧ 2 / 3 ≤ reflect (x + t * a) ∧
      2 / 3 ≤ reflect (y + t * b) := by
  have hapos := abs_pos.mpr ha
  have hbpos := abs_pos.mpr hb
  rcases lt_or_gt_of_ne hab with h | h
  · obtain ⟨t, p, q, ht, hp, hq⟩ := simultaneous_odd_centres (orient x a) (orient y b) |a| |b| hapos h
    exact ⟨t, ht, reflect_orient x a t ▸ reflect_ge_of_near_odd _ p hp,
      reflect_orient y b t ▸ reflect_ge_of_near_odd _ q hq⟩
  · obtain ⟨t, p, q, ht, hp, hq⟩ := simultaneous_odd_centres (orient y b) (orient x a) |b| |a| hbpos h
    exact ⟨t, ht, reflect_orient x a t ▸ reflect_ge_of_near_odd _ q hq,
      reflect_orient y b t ▸ reflect_ge_of_near_odd _ p hp⟩

end LonelyMolecule


namespace LonelyMolecule

open OMA.S_mo_177018
open scoped BigOperators

theorem reflecting_pair_separation (x y p q : ℝ) (hp : p ≠ 0) (hq : q ≠ 0)
    (hpq : |p| ≠ |q|) : ∃ t : ℝ, 0 ≤ t ∧ 2 / 3 ≤ |reflect (x + t * p) - reflect (y + t * q)| := by
  have hdiff : p - q ≠ 0 := sub_ne_zero.mpr fun h => hpq (congrArg abs h)
  have hsum : p + q ≠ 0 := by
    intro h
    have he : p = -q := by linarith
    exact hpq (by simp [he])
  have hslope : |p - q| ≠ |p + q| := by
    intro h
    have hs : (p - q) ^ 2 = (p + q) ^ 2 := by
      have hsq : |p - q| ^ 2 = |p + q| ^ 2 := congrArg (fun z : ℝ => z ^ 2) h
      rwa [sq_abs, sq_abs] at hsq
    have hz : p * q = 0 := by nlinarith only [hs]
    exact mul_ne_zero hp hq hz
  obtain ⟨t, ht, hsub, hadd⟩ := simultaneous_good_reflections (x - y) (x + y) (p - q) (p + q)
    hdiff hsum hslope
  refine ⟨t, ht, separation_of_good_sum_and_difference _ _ ?_ ?_⟩
  · rw [show x + t * p + (y + t * q) = (x + y) + t * (p + q) by ring]
    exact hadd
  · rw [show x + t * p - (y + t * q) = (x - y) + t * (p - q) by ring]
    exact hsub

private theorem nonzero_coordinate_of_irrational_angle {v : Configuration 2 2}
    (h : MeetsSpeedAndAngleConditions v) (i j : Fin 2) : v i j ≠ 0 := by
  intro hz
  have hangle : axisAngle v i j / Real.pi = (1 / 2 : ℚ) := by
    rw [axisAngle, hz, zero_div, Real.arccos_zero]
    push_cast
    field_simp [Real.pi_ne_zero]
  exact (h.2.2 i j).ne_rat _ hangle

theorem pair_separation_two_thirds (x v : Configuration 2 2)
    (h : MeetsSpeedAndAngleConditions v) : ∃ t : ℝ, 0 ≤ t ∧
      2 / 3 ≤ separation (position x v t 0) (position x v t 1) := by
  have hv : ∃ j : Fin 2, |v 0 j| ≠ |v 1 j| := by
    by_contra! he
    have hsame : separation (v 0) 0 = separation (v 1) 0 := by
      unfold separation
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsq : |v 0 j| ^ 2 = |v 1 j| ^ 2 := congrArg (fun z : ℝ => z ^ 2) (he j)
      simpa only [Pi.zero_apply, sub_zero] using (show v 0 j ^ 2 = v 1 j ^ 2 by rwa [sq_abs, sq_abs] at hsq)
    exact (by decide : (0 : Fin 2) ≠ 1) (h.1 hsame)
  obtain ⟨j, hj⟩ := hv
  obtain ⟨t, ht, hc⟩ := reflecting_pair_separation (x 0 j) (x 1 j) (v 0 j) (v 1 j)
    (nonzero_coordinate_of_irrational_angle h 0 j) (nonzero_coordinate_of_irrational_angle h 1 j) hj
  refine ⟨t, ht, hc.trans ?_⟩
  change |position x v t 0 j - position x v t 1 j| ≤ separation (position x v t 0) (position x v t 1)
  unfold separation
  have hs := Real.sqrt_le_sqrt (Finset.single_le_sum (s := Finset.univ)
    (f := fun k => (position x v t 0 k - position x v t 1 k) ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ j))
  rwa [Real.sqrt_sq_eq_abs] at hs

end LonelyMolecule


namespace LonelyMolecule

open OMA.S_mo_177018

theorem reflect_of_unit (u : ℝ) (hu : u ∈ Set.Icc 0 1) : reflect u = u := by
  rw [reflect_eq_abs_of_small u (by simpa [abs_of_nonneg hu.1] using hu.2), abs_of_nonneg hu.1]

theorem reflect_two_sub (u : ℝ) : reflect (2 - u) = reflect u := by
  rw [show 2 - u = -u + 2 * ((1 : ℤ) : ℝ) by push_cast; ring,
    reflect_add_evenInt, reflect_neg]

theorem reflect_sub_evenInt (a : ℝ) (k : ℤ) : reflect (a - 2 * (k : ℝ)) = reflect a := by
  simpa only [Int.cast_neg, mul_neg, sub_eq_add_neg] using reflect_add_evenInt a (-k)

theorem reflect_le_dist_evenInt (a : ℝ) (j : ℤ) : reflect a ≤ |a - 2 * (j : ℝ)| := by
  let k := ⌊a / 2⌋
  let u := 2 * Int.fract (a / 2)
  have ha : a = 2 * (k : ℝ) + u := by simp only [k, u, Int.fract]; ring
  have hu₀ : 0 ≤ u := by dsimp [u]; linarith [Int.fract_nonneg (a / 2)]
  have hu₂ : u < 2 := by dsimp [u]; linarith [Int.fract_lt_one (a / 2)]
  have hleft : reflect a ≤ u := by
    change 1 - |u - 1| ≤ u
    linarith [neg_le_abs (u - 1)]
  have hright : reflect a ≤ 2 - u := by
    change 1 - |u - 1| ≤ 2 - u
    linarith [le_abs_self (u - 1)]
  by_cases hj : j ≤ k
  · have hj' : (j : ℝ) ≤ k := by exact_mod_cast hj
    exact hleft.trans ((by linarith : u ≤ a - 2 * (j : ℝ)).trans (le_abs_self _))
  · have hj' : (k : ℝ) + 1 ≤ j := by exact_mod_cast (show k + 1 ≤ j by omega)
    exact hright.trans ((by linarith : 2 - u ≤ -(a - 2 * (j : ℝ))).trans (neg_le_abs _))

theorem exists_reflect_distance (a : ℝ) : ∃ j : ℤ, |a - 2 * (j : ℝ)| = reflect a := by
  rcases reflect_decompose a with ⟨j, h | h⟩
  · exact ⟨j, by rw [show a - 2 * (j : ℝ) = reflect a by linarith, abs_of_nonneg (reflect_range a).1]⟩
  · exact ⟨j, by rw [show a - 2 * (j : ℝ) = -reflect a by linarith, abs_neg,
      abs_of_nonneg (reflect_range a).1]⟩

theorem reflect_abs_change_le (a b : ℝ) : |reflect a - reflect b| ≤ |a - b| := by
  have upper (x y : ℝ) : reflect x - reflect y ≤ |x - y| := by
    obtain ⟨k, hk⟩ := exists_reflect_distance y
    have htriangle := abs_add_le (x - y) (y - 2 * (k : ℝ))
    rw [show x - y + (y - 2 * (k : ℝ)) = x - 2 * (k : ℝ) by ring, hk] at htriangle
    linarith [(reflect_le_dist_evenInt x k).trans htriangle]
  have h := upper b a
  rw [abs_sub_comm b a] at h
  exact abs_le.mpr ⟨by linarith, upper a b⟩

private theorem reflect_three_of_unit (u : ℝ) (hu : u ∈ Set.Icc 0 1) :
    |u - reflect (3 * u)| ≤ 2 / 3 := by
  by_cases h₁ : 3 * u ≤ 1
  · rw [reflect_of_unit (3 * u) ⟨by linarith [hu.1], h₁⟩]
    exact abs_le.mpr ⟨by linarith, by linarith [hu.1]⟩
  · by_cases h₂ : 3 * u ≤ 2
    · rw [← reflect_two_sub, reflect_of_unit (2 - 3 * u) ⟨by linarith, by linarith⟩]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have h := reflect_sub_evenInt (3 * u) 1
      norm_num at h
      rw [← h, reflect_of_unit (3 * u - 2) ⟨by linarith, by linarith [hu.2]⟩]
      exact abs_le.mpr ⟨by linarith [hu.2], by linarith⟩

theorem reflect_three_bound (a : ℝ) : |reflect a - reflect (3 * a)| ≤ 2 / 3 := by
  have ht : reflect (3 * a) = reflect (3 * reflect a) := by
    rcases reflect_decompose a with ⟨k, h | h⟩
    · rw [show 3 * a = 3 * reflect a + 2 * ((3 * k : ℤ) : ℝ) by push_cast; linarith,
        reflect_add_evenInt]
    · rw [show 3 * a = -(3 * reflect a) + 2 * ((3 * k : ℤ) : ℝ) by push_cast; linarith,
        reflect_add_evenInt, reflect_neg]
  rw [ht]
  exact reflect_three_of_unit _ (reflect_range _)

end LonelyMolecule


namespace LonelyMolecule

open OMA.S_mo_177018
open scoped BigOperators

theorem separation_le_sum_coordinate_distances (a b : Fin 2 → ℝ) :
    separation a b ≤ |a 0 - b 0| + |a 1 - b 1| := by
  unfold separation
  rw [Fin.sum_univ_two]
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  nlinarith [sq_abs (a 0 - b 0), sq_abs (a 1 - b 1),
    mul_nonneg (abs_nonneg (a 0 - b 0)) (abs_nonneg (a 1 - b 1))]

theorem example_vertical_upper (C D t ρ : ℝ) (hC : |C - 1 / 6| ≤ ρ)
    (hD : |D - 1 / 2| ≤ ρ) :
    |reflect (C + 2 * t) - reflect (D + 6 * t)| ≤ 2 / 3 + 2 * ρ := by
  have hc := reflect_abs_change_le (C + 2 * t) (1 / 6 + 2 * t)
  have hd := reflect_abs_change_le (D + 6 * t) (1 / 2 + 6 * t)
  rw [show C + 2 * t - (1 / 6 + 2 * t) = C - 1 / 6 by ring] at hc
  rw [show D + 6 * t - (1 / 2 + 6 * t) = D - 1 / 2 by ring] at hd
  have href := reflect_three_bound (1 / 6 + 2 * t)
  rw [show 3 * (1 / 6 + 2 * t) = 1 / 2 + 6 * t by ring] at href
  have hcp := abs_le.mp (hc.trans hC)
  have hdp := abs_le.mp (hd.trans hD)
  have hrp := abs_le.mp href
  exact abs_le.mpr ⟨by linarith [hcp.1, hdp.2, hrp.1], by linarith [hcp.2, hdp.1, hrp.2]⟩

/-- A horizontal approach forces the shared horizontal phase close to an
even integer. The vertical phases then inherit a quantitative lower bound. -/
theorem example_not_both_close (A B C D t r : ℝ)
    (hab : |A - B| ≤ 1) (horiz : r < |A - B|)
    (verticalSub : 3 * r < reflect (C - D + 2 * (A + B)))
    (verticalAdd : 5 * r < reflect (C + D - 4 * (A + B))) :
    ¬ (|reflect (A + t) - reflect (B + t)| ≤ r ∧
      |reflect (C + 2 * t) - reflect (D + 6 * t)| ≤ r) := by
  rintro ⟨hL, hV⟩
  have hsum : reflect (A + B + 2 * t) ≤ r := by
    rcases reflect_pair_difference (A + t) (B + t) with h | h
    · rw [h, show A + t + (B + t) = A + B + 2 * t by ring] at hL
      exact hL
    · rw [h, show A + t - (B + t) = A - B by ring, reflect_eq_abs_of_small _ hab] at hL
      exact (not_le_of_gt horiz hL).elim
  obtain ⟨k, hk⟩ := exists_reflect_distance (A + B + 2 * t)
  let e := A + B + 2 * t - 2 * (k : ℝ)
  have he : |e| ≤ r := hk.trans_le hsum
  let subBase := C - D + 2 * (A + B)
  let addBase := C + D - 4 * (A + B)
  have hsub : reflect ((C + 2 * t) - (D + 6 * t)) = reflect (subBase - 2 * e) := by
    rw [show (C + 2 * t) - (D + 6 * t) = subBase - 2 * e + 2 * ((-2 * k : ℤ) : ℝ) by
      dsimp [subBase, e]; push_cast; ring, reflect_add_evenInt]
  have hadd : reflect ((C + 2 * t) + (D + 6 * t)) = reflect (addBase + 4 * e) := by
    rw [show (C + 2 * t) + (D + 6 * t) = addBase + 4 * e + 2 * ((4 * k : ℤ) : ℝ) by
      dsimp [addBase, e]; push_cast; ring, reflect_add_evenInt]
  have hSubShift : |reflect (subBase - 2 * e) - reflect subBase| ≤ 2 * r := by
    calc
      _ ≤ |subBase - 2 * e - subBase| := reflect_abs_change_le _ _
      _ = 2 * |e| := by rw [show subBase - 2 * e - subBase = -(2 * e) by ring, abs_neg, abs_mul]; norm_num
      _ ≤ _ := by linarith
  have hAddShift : |reflect (addBase + 4 * e) - reflect addBase| ≤ 4 * r := by
    calc
      _ ≤ |addBase + 4 * e - addBase| := reflect_abs_change_le _ _
      _ = 4 * |e| := by rw [show addBase + 4 * e - addBase = 4 * e by ring, abs_mul]; norm_num
      _ ≤ _ := by linarith
  rcases reflect_pair_difference (C + 2 * t) (D + 6 * t) with heq | heq
  · rw [heq, hadd] at hV
    change 5 * r < reflect addBase at verticalAdd
    linarith [(abs_le.mp hAddShift).1]
  · rw [heq, hsub] at hV
    change 3 * r < reflect subBase at verticalSub
    linarith [(abs_le.mp hSubShift).1]

end LonelyMolecule

namespace LonelyMolecule

open OMA.S_mo_177018 MeasureTheory Set
open scoped BigOperators

private theorem positive_neighborhood (c : Configuration 2 2) {ρ : ℝ} (hρ : 0 < ρ)
    {s : Set (Configuration 2 2)} (hs : ∀ x : Configuration 2 2,
      (∀ i j, |x i j - c i j| < ρ) → x ∈ s) : 0 < volume s := by
  let rect := pi univ (fun i : Fin 2 => pi univ (fun j : Fin 2 => Ioo (c i j - ρ) (c i j + ρ)))
  have hsub : rect ⊆ s := by
    intro x hx
    refine hs x fun i j => ?_
    have hij := Set.mem_pi.mp (Set.mem_pi.mp hx i (mem_univ i)) j (mem_univ j)
    exact abs_lt.mpr ⟨by linarith [hij.1], by linarith [hij.2]⟩
  apply lt_of_lt_of_le _ (measure_mono hsub)
  have hlen (i j : Fin 2) : (c i j + ρ) - (c i j - ρ) = 2 * ρ := by ring
  have hpos : 0 < ENNReal.ofReal (2 * ρ) := ENNReal.ofReal_pos.mpr (by positivity)
  unfold rect
  rw [volume_pi_pi]
  simp_rw [volume_pi_pi, Real.volume_Ioo, hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact lt_of_le_of_ne zero_le (Ne.symm (pow_ne_zero _ (pow_ne_zero _ hpos.ne')))

private theorem cube_of_close {c x : Configuration 2 2} {ρ : ℝ} (hρ : ρ ≤ 1 / 8)
    (hc : ∀ i j, c i j ∈ Icc (1 / 8 : ℝ) (7 / 8)) (hx : ∀ i j, |x i j - c i j| < ρ) :
    x ∈ unitCube 2 2 := by
  intro i j
  have bounds := abs_lt.mp (hx i j)
  exact ⟨by linarith [bounds.1, (hc i j).1], by linarith [bounds.2, (hc i j).2]⟩

private theorem reflect_lower_near (a b ρ : ℝ) (h : |a - b| ≤ ρ) :
    reflect b - ρ ≤ reflect a := by
  linarith [(abs_le.mp ((reflect_abs_change_le a b).trans h)).1]

private theorem example_positions_no_close (x : Configuration 2 2) (t r : ℝ)
    (h₁ : |x 0 0 - x 1 0| ≤ 1) (h₂ : r < |x 0 0 - x 1 0|)
    (h₃ : 3 * r < reflect (x 0 1 - x 1 1 + 2 * (x 0 0 + x 1 0)))
    (h₄ : 5 * r < reflect (x 0 1 + x 1 1 - 4 * (x 0 0 + x 1 0))) :
    ¬ (|position x exampleVelocity t 0 0 - position x exampleVelocity t 1 0| ≤ r ∧
      |position x exampleVelocity t 0 1 - position x exampleVelocity t 1 1| ≤ r) := by
  simpa [position, exampleVelocity, mul_comm] using
    example_not_both_close (x 0 0) (x 1 0) (x 0 1) (x 1 1) t r h₁ h₂ h₃ h₄

private theorem collision_free_of_no_close (x : Configuration 2 2) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ t : ℝ, ¬ (|position x exampleVelocity t 0 0 - position x exampleVelocity t 1 0| ≤ r ∧
      |position x exampleVelocity t 0 1 - position x exampleVelocity t 1 1| ≤ r)) :
    CollisionFree x exampleVelocity := by
  intro t _ i j hne he
  have hzero : position x exampleVelocity t 0 = position x exampleVelocity t 1 := by
    fin_cases i <;> fin_cases j
    · contradiction
    · exact he
    · exact he.symm
    · contradiction
  apply h t
  simp [hzero, hr]

theorem positive_volume_sharp_examples (ε : ℝ) (he : 0 < ε) :
    0 < volume {x : Configuration 2 2 | x ∈ unitCube 2 2 ∧ CollisionFree x exampleVelocity ∧
      ∀ t : ℝ, 0 ≤ t → separation (position x exampleVelocity t 0) (position x exampleVelocity t 1) <
        2 / 3 + ε} := by
  let δ : ℝ := min (ε / 12) (1 / 48)
  let ρ := δ / 4
  let c : Configuration 2 2 := ![![1 / 4 - δ, 1 / 6], ![1 / 4 + δ, 1 / 2]]
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hde : δ ≤ ε / 12 := min_le_left _ _
  have hd₁ : δ ≤ 1 / 48 := min_le_right _ _
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρsmall : ρ ≤ 1 / 192 := by dsimp [ρ]; linarith
  have hρd : ρ < δ := by dsimp [ρ]; linarith
  apply positive_neighborhood c hρ
  intro x hx
  have hA := abs_lt.mp (hx 0 0)
  have hB := abs_lt.mp (hx 1 0)
  have hC := abs_lt.mp (hx 0 1)
  have hD := abs_lt.mp (hx 1 1)
  norm_num [c] at hA hB hC hD
  have hc : ∀ i j, c i j ∈ Icc (1 / 8 : ℝ) (7 / 8) := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [c, Set.mem_Icc] <;> constructor <;> linarith
  refine ⟨cube_of_close (by linarith) hc hx, ?_, ?_⟩
  · apply collision_free_of_no_close x le_rfl
    intro t
    apply example_positions_no_close
    · exact abs_le.mpr ⟨by linarith [hA.1, hB.2], by linarith [hA.2, hB.1]⟩
    · exact abs_pos.mpr (by linarith [hA.2, hB.1])
    · have h := reflect_lower_near (x 0 1 - x 1 1 + 2 * (x 0 0 + x 1 0)) (2 / 3) (6 * ρ)
        (abs_le.mpr ⟨by linarith [hA.1, hB.1, hC.1, hD.2], by linarith [hA.2, hB.2, hC.2, hD.1]⟩)
      rw [reflect_of_unit _ (by norm_num [Set.mem_Icc])] at h
      linarith
    · have h := reflect_lower_near (x 0 1 + x 1 1 - 4 * (x 0 0 + x 1 0)) (-4 / 3) (10 * ρ)
        (abs_le.mpr ⟨by linarith [hA.2, hB.2, hC.1, hD.1], by linarith [hA.1, hB.1, hC.2, hD.2]⟩)
      have href : reflect (-4 / 3) = 2 / 3 := by
        rw [show (-4 / 3 : ℝ) = 2 / 3 + 2 * ((-1 : ℤ) : ℝ) by norm_num,
          reflect_add_evenInt, reflect_of_unit _ (by norm_num [Set.mem_Icc])]
      rw [href] at h
      linarith
  · intro t _
    have hl := separation_le_sum_coordinate_distances (position x exampleVelocity t 0)
      (position x exampleVelocity t 1)
    have hx' := reflect_abs_change_le (x 0 0 + t) (x 1 0 + t)
    rw [show x 0 0 + t - (x 1 0 + t) = x 0 0 - x 1 0 by ring] at hx'
    have hxBounds : |x 0 0 - x 1 0| ≤ 2 * δ + 2 * ρ :=
      abs_le.mpr ⟨by linarith [hA.1, hB.2], by linarith [hA.2, hB.1, hd]⟩
    have hhor : |position x exampleVelocity t 0 0 - position x exampleVelocity t 1 0| ≤ 2 * δ + 2 * ρ := by
      simpa [position, exampleVelocity] using hx'.trans hxBounds
    have hvert : |position x exampleVelocity t 0 1 - position x exampleVelocity t 1 1| ≤ 2 / 3 + 2 * ρ := by
      have hv := example_vertical_upper (x 0 1) (x 1 1) t ρ
        (abs_le.mpr ⟨by linarith [hC.1], by linarith [hC.2]⟩)
        (abs_le.mpr ⟨by linarith [hD.1], by linarith [hD.2]⟩)
      simpa [position, exampleVelocity, mul_comm] using hv
    dsimp [ρ] at hhor hvert
    linarith

theorem positive_volume_spread_examples :
    0 < volume {x : Configuration 2 2 | x ∈ unitCube 2 2 ∧ CollisionFree x exampleVelocity ∧
      ∀ t : ℝ, 0 ≤ t → ¬ FitsInSubcube (position x exampleVelocity t) (1 / 20)} := by
  let c : Configuration 2 2 := ![![1 / 4, 1 / 4], ![3 / 4, 3 / 4]]
  let ρ : ℝ := 1 / 1000
  apply positive_neighborhood (ρ := ρ) c (by norm_num [ρ])
  intro x hx
  have hA := abs_lt.mp (hx 0 0)
  have hB := abs_lt.mp (hx 1 0)
  have hC := abs_lt.mp (hx 0 1)
  have hD := abs_lt.mp (hx 1 1)
  norm_num [c, ρ] at hA hB hC hD
  have hc : ∀ i j, c i j ∈ Icc (1 / 8 : ℝ) (7 / 8) := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [c, Set.mem_Icc]
  have hn (t : ℝ) : ¬ (|position x exampleVelocity t 0 0 - position x exampleVelocity t 1 0| ≤ 1 / 20 ∧
        |position x exampleVelocity t 0 1 - position x exampleVelocity t 1 1| ≤ 1 / 20) := by
    apply example_positions_no_close
    · exact abs_le.mpr ⟨by linarith [hA.1, hB.2], by linarith [hA.2, hB.1]⟩
    · linarith [neg_le_abs (x 0 0 - x 1 0), hA.2, hB.1]
    · have h := reflect_lower_near (x 0 1 - x 1 1 + 2 * (x 0 0 + x 1 0)) (3 / 2) (6 * ρ)
        (abs_le.mpr ⟨by dsimp [ρ]; linarith [hA.1, hB.1, hC.1, hD.2],
          by dsimp [ρ]; linarith [hA.2, hB.2, hC.2, hD.1]⟩)
      have href : reflect (3 / 2) = 1 / 2 := by
        rw [← reflect_two_sub, show (2 - 3 / 2 : ℝ) = 1 / 2 by norm_num,
          reflect_of_unit _ (by norm_num [Set.mem_Icc])]
      rw [href] at h
      dsimp [ρ] at h
      linarith
    · have h := reflect_lower_near (x 0 1 + x 1 1 - 4 * (x 0 0 + x 1 0)) (-3) (10 * ρ)
        (abs_le.mpr ⟨by dsimp [ρ]; linarith [hA.2, hB.2, hC.1, hD.1],
          by dsimp [ρ]; linarith [hA.1, hB.1, hC.2, hD.2]⟩)
      have href : reflect (-3) = 1 := by
        rw [show (-3 : ℝ) = 1 + 2 * ((-2 : ℤ) : ℝ) by norm_num,
          reflect_add_evenInt, reflect_of_unit _ (by norm_num [Set.mem_Icc])]
      rw [href] at h
      dsimp [ρ] at h
      linarith
  refine ⟨cube_of_close (by norm_num [ρ]) hc hx, collision_free_of_no_close x (by norm_num) hn, ?_⟩
  intro t _ ⟨p, hp⟩
  apply hn t
  have bound (j : Fin 2) : |position x exampleVelocity t 0 j - position x exampleVelocity t 1 j| ≤ 1 / 20 := by
    have h₀ := (hp j).2.2 0
    have h₁ := (hp j).2.2 1
    exact abs_le.mpr ⟨by linarith [h₀.1, h₁.2], by linarith [h₀.2, h₁.1]⟩
  exact ⟨bound 0, bound 1⟩

end LonelyMolecule

namespace LonelyMolecule

open OMA.S_mo_177018
open scoped BigOperators

private abbrev Weights (n d : ℕ) := Fin n → Fin d → ℤ

private def phaseSum {n d : ℕ} (c : Weights n d) (x : Configuration n d) : ℝ :=
  ∑ i, ∑ j, (c i j : ℝ) * x i j

private theorem signed_position_congruence {n d : ℕ} (x v : Configuration n d)
    (c : Weights n d) (hc : phaseSum c v = 0) (t : ℝ) :
    ∃ signs : Configuration n d, (∀ i j, signs i j = 1 ∨ signs i j = -1) ∧
      reflect (phaseSum c (fun i j => signs i j * position x v t i j)) = reflect (phaseSum c x) := by
  have hrep (i : Fin n) (j : Fin d) : ∃ (k : ℤ) (s : ℝ), (s = 1 ∨ s = -1) ∧
      x i j + t * v i j = 2 * (k : ℝ) + s * position x v t i j := by
    obtain ⟨k, hp | hn⟩ := reflect_decompose (x i j + t * v i j)
    · exact ⟨k, 1, Or.inl rfl, by simpa [position] using hp⟩
    · exact ⟨k, -1, Or.inr rfl, by simpa [position, sub_eq_add_neg] using hn⟩
  choose k signs hs hrep using hrep
  have hstay : phaseSum c (fun i j => x i j + t * v i j) = phaseSum c x := by
    unfold phaseSum at hc ⊢
    simp only [mul_add, Finset.sum_add_distrib]
    simp_rw [mul_left_comm _ t, ← Finset.mul_sum]
    rw [hc, mul_zero, add_zero]
  have he : phaseSum c x = phaseSum c (fun i j => signs i j * position x v t i j) +
      2 * ((∑ i, ∑ j, c i j * k i j : ℤ) : ℝ) := by
    calc
      _ = phaseSum c (fun i j => x i j + t * v i j) := hstay.symm
      _ = ∑ i, ∑ j, ((c i j : ℝ) * (signs i j * position x v t i j) +
          2 * ((c i j * k i j : ℤ) : ℝ)) := by
        unfold phaseSum
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        dsimp only
        rw [hrep]
        push_cast
        ring
      _ = _ := by simp only [phaseSum, Finset.sum_add_distrib, Int.cast_sum, ← Finset.mul_sum]
  exact ⟨signs, hs, by nth_rw 1 [he]; rw [reflect_add_evenInt]⟩

private theorem phaseSum_abs_sub_le {n d : ℕ} (c : Weights n d)
    (x y signs : Configuration n d) (hs : ∀ i j, signs i j = 1 ∨ signs i j = -1)
    (ε : ℝ) (hxy : ∀ i j, |x i j - y i j| ≤ ε) :
    |phaseSum c (fun i j => signs i j * x i j) - phaseSum c (fun i j => signs i j * y i j)| ≤
      (∑ i, ∑ j, |(c i j : ℝ)|) * ε := by
  unfold phaseSum
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |∑ j, ((c i j : ℝ) * (signs i j * x i j) - (c i j : ℝ) * (signs i j * y i j))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |(c i j : ℝ)| * ε := by
      refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun j _ => ?_
      rw [show (c i j : ℝ) * (signs i j * x i j) - (c i j : ℝ) * (signs i j * y i j) =
        (c i j : ℝ) * signs i j * (x i j - y i j) by ring, abs_mul, abs_mul]
      have hj : |signs i j| = 1 := by rcases hs i j with h | h <;> simp [h]
      rw [hj, mul_one]
      exact mul_le_mul_of_nonneg_left (hxy i j) (abs_nonneg _)
    _ = _ := by simp_rw [Finset.sum_mul]

theorem visits_implies_no_integer_relation {n d : ℕ} {x v : Configuration n d}
    (visits : VisitsEveryConfiguration x v) : NoIntegerRelation v := by
  classical
  intro c hc i j
  by_contra hne
  let mass := ∑ k, ∑ l, |(c k l : ℝ)|
  let ε := (1 / 8 : ℝ) / (mass + 1)
  have hm : 0 ≤ mass := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hmass : mass * ε ≤ 1 / 8 := by
    dsimp only [ε]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < mass + 1)]
    linarith
  have approx (y : Configuration n d) (hy : y ∈ unitCube n d) :
      ∃ signs : Configuration n d, (∀ k l, signs k l = 1 ∨ signs k l = -1) ∧
        |reflect (phaseSum c x) - reflect (phaseSum c (fun k l => signs k l * y k l))| ≤ 1 / 8 := by
    obtain ⟨t, _, ht⟩ := visits y hy ε hε
    obtain ⟨s, hs, hphase⟩ := signed_position_congruence x v c hc t
    refine ⟨s, hs, ?_⟩
    rw [← hphase]
    exact (reflect_abs_change_le _ _).trans
      ((phaseSum_abs_sub_le c (position x v t) y s hs ε (fun k l => (ht k l).le)).trans hmass)
  obtain ⟨s₀, _, hz⟩ := approx 0 (by intro k l; simp [Set.mem_Icc])
  have zeroPhase : phaseSum c (fun k l => s₀ k l * (0 : Configuration n d) k l) = 0 := by
    simp [phaseSum]
  rw [zeroPhase, reflect_of_unit 0 (by norm_num [Set.mem_Icc]), sub_zero] at hz
  let z : ℝ := (1 / 2) / |(c i j : ℝ)|
  have hcast : (c i j : ℝ) ≠ 0 := by exact_mod_cast hne
  have hpos : 0 < |(c i j : ℝ)| := abs_pos.mpr hcast
  have hlarge : 1 ≤ |(c i j : ℝ)| := by
    have hint : (1 : ℤ) ≤ |c i j| := Int.one_le_abs hne
    exact_mod_cast hint
  have hz₀ : 0 ≤ z := div_nonneg (by norm_num) hpos.le
  have hz₁ : z ≤ 1 := (div_le_iff₀ hpos).2 (by linarith)
  let y : Configuration n d := fun k l => if k = i ∧ l = j then z else 0
  have hy : y ∈ unitCube n d := by
    intro k l
    by_cases h : k = i ∧ l = j <;> simp [y, h, Set.mem_Icc, hz₀, hz₁]
  obtain ⟨s, hs, hnear⟩ := approx y hy
  have hsSum : phaseSum c (fun k l => s k l * y k l) = (c i j : ℝ) * (s i j * z) := by
    unfold phaseSum
    simp [y, ite_and, mul_ite, Finset.sum_ite_eq']
  have hsabs : |s i j| = 1 := by rcases hs i j with h | h <;> simp [h]
  have hval : |(c i j : ℝ) * (s i j * z)| = 1 / 2 := by
    rw [abs_mul, abs_mul, hsabs, abs_of_nonneg hz₀, one_mul]
    dsimp only [z]
    rw [← mul_div_assoc]
    exact mul_div_cancel_left₀ _ hpos.ne'
  have href := reflect_eq_abs_of_small ((c i j : ℝ) * (s i j * z)) (by rw [hval]; norm_num)
  rw [hsSum, href, hval] at hnear
  linarith [(abs_le.mp hz).2, (abs_le.mp hnear).1]

end LonelyMolecule

namespace LonelyMolecule

open MeasureTheory Set UnitAddTorus TopologicalSpace

private theorem mFourier_add_points {ι : Type*} [Fintype ι]
    (c : ι → ℤ) (x y : UnitAddTorus ι) :
    mFourier c (x + y) = mFourier c x * mFourier c y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, zsmul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private noncomputable def compactIntegral {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] : C(X, ℂ) →L[ℂ] ℂ :=
  (L1.integralCLM' (μ := μ) ℂ).comp (ContinuousMap.toLp 1 μ ℂ)

private theorem compactIntegral_apply {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : C(X, ℂ)) :
    compactIntegral μ f = ∫ x, f x ∂μ := by
  change L1.integralCLM' ℂ (ContinuousMap.toLp 1 μ ℂ f) = _
  rw [← L1.integral_eq', L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 1) μ f)

theorem closed_torus_subgroup_eq_top_of_characters {ι : Type*} [Fintype ι]
    (H : AddSubgroup (UnitAddTorus ι)) (hclosed : IsClosed (H : Set (UnitAddTorus ι)))
    (hchars : ∀ c : ι → ℤ, c ≠ 0 → ∃ x : H, mFourier c x.1 ≠ 1) : H = ⊤ := by
  let T := UnitAddTorus ι
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp hclosed.isCompact
  let _ : MeasurableSpace H := borel H
  let _ : BorelSpace H := ⟨rfl⟩
  let μ : Measure H := Measure.addHaarMeasure (⊤ : PositiveCompacts H)
  let _ : IsProbabilityMeasure μ := ⟨by
    change Measure.addHaarMeasure (⊤ : PositiveCompacts H) univ = 1
    rw [← PositiveCompacts.coe_top, Measure.addHaarMeasure_self]⟩
  have _ : Measure.IsAddHaarMeasure μ := Measure.isAddHaarMeasure_addHaarMeasure _
  let A (z : T) : C(T, ℂ) →L[ℂ] ℂ :=
    (compactIntegral μ).comp (ContinuousMap.compCLM (R := ℂ) ℂ
      ⟨fun x : H => z + (x : T), continuous_const.add continuous_subtype_val⟩)
  have hA (z : T) (f : C(T, ℂ)) : A z f = ∫ x : H, f (z + x) ∂μ := by
    exact compactIntegral_apply μ _
  have hvanish (c : ι → ℤ) (hc : c ≠ 0) : (∫ x : H, mFourier c (x : T) ∂μ) = 0 := by
    obtain ⟨a, ha⟩ := hchars c hc
    have hinv := integral_add_left_eq_self (μ := μ) (fun x : H => mFourier c (x : T)) a
    simp only [AddSubgroup.coe_add, mFourier_add_points, integral_const_mul] at hinv
    exact (mul_eq_zero.mp (show (mFourier c (a : T) - 1) *
      (∫ x : H, mFourier c (x : T) ∂μ) = 0 by linear_combination hinv)).resolve_left
      (sub_ne_zero.mpr ha)
  have heq (z : T) : A z = A 0 := by
    apply ContinuousLinearMap.ext_on
      (s := range (mFourier (d := ι)))
    · rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
        span_mFourier_closure_eq_top, Submodule.top_coe]
    · rintro _ ⟨c, rfl⟩
      by_cases hc : c = 0
      · simp [hA, hc, mFourier_zero]
      · rw [hA, hA]
        have hl (u : UnitAddTorus ι) :
            (∫ x : H, mFourier c (u + (x : UnitAddTorus ι)) ∂μ) = 0 := by
          simp_rw [mFourier_add_points, integral_const_mul, hvanish c hc, mul_zero]
        exact (hl z).trans (hl 0).symm
  apply top_unique
  intro z _
  by_contra hz
  let f : C(T, ℂ) := ⟨fun x => (Metric.infDist x (H : Set T) : ℂ),
    Complex.continuous_ofReal.comp (Metric.continuous_infDist_pt _)⟩
  have hzero : A 0 f = 0 := by
    rw [hA]
    simp [f, Metric.infDist_zero_of_mem, Subtype.coe_prop]
  have hzint : (∫ x : H, Metric.infDist (z + (x : T)) (H : Set T) ∂μ) = 0 := by
    have h := DFunLike.congr_fun (heq z) f
    rw [hzero, hA] at h
    change (∫ x : H, (Metric.infDist (z + (x : T)) (H : Set T) : ℂ) ∂μ) = 0 at h
    rw [integral_complex_ofReal] at h
    exact_mod_cast h
  let g (x : H) := Metric.infDist (z + (x : T)) (H : Set T)
  have hg : Continuous g := (Metric.continuous_infDist_pt _).comp
    (continuous_const.add continuous_subtype_val)
  have ha : g =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => Metric.infDist_nonneg)
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g))).mp hzint
  have hgzero := Measure.eq_of_ae_eq ha hg continuous_const
  have hpos : 0 < g 0 := by
    simpa [g] using (hclosed.notMem_iff_infDist_pos ⟨0, H.zero_mem⟩).mp hz
  exact hpos.ne' (congrFun hgzero 0)

end LonelyMolecule

namespace LonelyMolecule

open Set UnitAddTorus
open scoped BigOperators

def torusFlow {ι : Type*} (v : ι → ℝ) : ℝ →+ UnitAddTorus ι where
  toFun t i := ((t * v i : ℝ) : UnitAddCircle)
  map_zero' := by ext i; simp
  map_add' t s := by ext i; simp [add_mul]

private theorem mFourier_flow {ι : Type*} [Fintype ι] (v : ι → ℝ) (c : ι → ℤ) (t : ℝ) :
    mFourier c (torusFlow v t) =
      Complex.exp (2 * Real.pi * Complex.I * (((t * ∑ i, (c i : ℝ) * v i : ℝ)) : ℂ)) := by
  simp only [mFourier, ContinuousMap.coe_mk, torusFlow, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    fourier_coe_apply, ← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dense_torusFlow_nonnegative {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (h : ∀ c : ι → ℤ, c ≠ 0 → (∑ i, (c i : ℝ) * v i) ≠ 0) :
    Dense (torusFlow v '' Ici (0 : ℝ)) := by
  let φ := torusFlow v
  let H := φ.range.topologicalClosure
  have ht : H = ⊤ := by
    apply closed_torus_subgroup_eq_top_of_characters H
      (AddSubgroup.isClosed_topologicalClosure φ.range)
    intro c hc
    let σ := ∑ i, (c i : ℝ) * v i
    let t : ℝ := (1 / 2) / σ
    have hσ : σ ≠ 0 := h c hc
    have hts : t * σ = 1 / 2 := div_mul_cancel₀ _ hσ
    refine ⟨⟨φ t, AddSubgroup.le_topologicalClosure _ ⟨t, rfl⟩⟩, ?_⟩
    change mFourier c (torusFlow v t) ≠ 1
    rw [mFourier_flow, hts]
    rw [show (2 : ℂ) * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
    norm_num
  have hmem (t : ℝ) : φ t ∈ closure (φ '' Ici (0 : ℝ)) := by
    by_cases hp : 0 ≤ t
    · exact subset_closure ⟨t, hp, rfl⟩
    have hneg : φ t ∈ closure (range fun k : ℤ => k • φ (-t)) := by
      apply subset_closure
      exact ⟨-1, by simp⟩
    rw [closure_range_zsmul_eq_nsmul] at hneg
    refine closure_mono ?_ hneg
    rintro _ ⟨k, rfl⟩
    have htime : 0 ≤ -t := neg_nonneg.mpr (le_of_lt (lt_of_not_ge hp))
    refine ⟨(k : ℝ) * (-t), mul_nonneg (Nat.cast_nonneg k) htime, ?_⟩
    simpa only [nsmul_eq_mul] using φ.map_nsmul k (-t)
  intro x
  have hx : x ∈ H := by simp [ht]
  have hsubset : (φ.range : Set (UnitAddTorus ι)) ⊆ closure (φ '' Ici (0 : ℝ)) := by
    rintro _ ⟨t, rfl⟩
    exact hmem t
  exact closure_minimal hsubset isClosed_closure hx

end LonelyMolecule

namespace LonelyMolecule

open OMA.S_mo_177018 Set Topology
open scoped BigOperators

private theorem reflect_periodic_half : Function.Periodic (fun u : ℝ => reflect (2 * u)) 1 := by
  intro u
  change reflect (2 * (u + 1)) = reflect (2 * u)
  rw [show 2 * (u + 1) = 2 * u + 2 * ((1 : ℤ) : ℝ) by norm_num; ring,
    reflect_add_evenInt]

private noncomputable def circleReflect : UnitAddCircle → ℝ := reflect_periodic_half.lift

private theorem circleReflect_coe (u : ℝ) : circleReflect (u : UnitAddCircle) = reflect (2 * u) :=
  reflect_periodic_half.lift_coe u

private theorem continuous_circleReflect : Continuous circleReflect := by
  have hl : LipschitzWith 1 reflect := LipschitzWith.of_dist_le_mul fun a b => by
    simpa [Real.dist_eq] using reflect_abs_change_le a b
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  change Continuous (fun u : ℝ => circleReflect (u : UnitAddCircle))
  simp_rw [circleReflect_coe]
  exact hl.continuous.comp (continuous_const.mul continuous_id)

theorem no_integer_relation_implies_visits {n d : ℕ} {x v : Configuration n d}
    (hv : NoIntegerRelation v) : VisitsEveryConfiguration x v := by
  intro y hy ε hε
  let ι := Fin n × Fin d
  let w (a : ι) := v a.1 a.2
  have hfreq (c : ι → ℤ) (hc : c ≠ 0) : (∑ a, (c a : ℝ) * w a) ≠ 0 := by
    intro hsum
    change (∑ a : Fin n × Fin d, (c a : ℝ) * v a.1 a.2) = 0 at hsum
    have hs : ∑ i, ∑ j, (c (i, j) : ℝ) * v i j = 0 := by
      simpa only [Fintype.sum_prod_type] using hsum
    apply hc
    funext a
    exact hv (fun i j => c (i, j)) hs a.1 a.2
  have hdense := dense_torusFlow_nonnegative w hfreq
  let start (a : ι) : UnitAddCircle := ((x a.1 a.2 / 2 : ℝ) : UnitAddCircle)
  let U : Set (UnitAddTorus ι) := ⋂ a : ι,
    {z | |circleReflect (start a + z a) - y a.1 a.2| < ε}
  have hU : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro a
    apply isOpen_lt _ continuous_const
    exact ((continuous_circleReflect.comp (continuous_const.add (continuous_apply a))).sub
      continuous_const).abs
  let target (a : ι) : UnitAddCircle := (((y a.1 a.2 - x a.1 a.2) / 2 : ℝ) : UnitAddCircle)
  have ht : target ∈ U := by
    apply mem_iInter.mpr
    intro a
    change |circleReflect (start a + target a) - y a.1 a.2| < ε
    rw [show start a + target a = ((y a.1 a.2 / 2 : ℝ) : UnitAddCircle) by
      dsimp [start, target]
      rw [← AddCircle.coe_add]
      congr 1
      ring, circleReflect_coe, show 2 * (y a.1 a.2 / 2) = y a.1 a.2 by ring,
      reflect_of_unit _ (hy a.1 a.2), sub_self, abs_zero]
    exact hε
  obtain ⟨z, ⟨t, ht₀, rfl⟩, hz⟩ := hdense.exists_mem_open hU ⟨target, ht⟩
  refine ⟨2 * t, by exact mul_nonneg (by norm_num) ht₀, ?_⟩
  intro i j
  have hz' := mem_iInter.mp hz (i, j)
  change |circleReflect (start (i, j) + torusFlow w t (i, j)) - y i j| < ε at hz'
  rw [show start (i, j) + torusFlow w t (i, j) =
      (((x i j + (2 * t) * v i j) / 2 : ℝ) : UnitAddCircle) by
    change (↑(x i j / 2) : UnitAddCircle) + ↑(t * v i j) = _
    rw [← AddCircle.coe_add]
    congr 1
    ring, circleReflect_coe, show 2 * ((x i j + (2 * t) * v i j) / 2) =
      x i j + (2 * t) * v i j by ring] at hz'
  exact hz'

end LonelyMolecule

theorem OMA.solution : type_of% @OMA.S_mo_177018.main := by
  apply OMA.R_mo_177018_R1.main
  · intro n d x v _
    exact ⟨LonelyMolecule.visits_implies_no_integer_relation,
      LonelyMolecule.no_integer_relation_implies_visits⟩
  · intro x v _ h
    exact LonelyMolecule.pair_separation_two_thirds x v h
  · exact LonelyMoleculeAngles.example_meets_conditions
  · exact ⟨LonelyMolecule.positive_volume_sharp_examples,
      LonelyMolecule.positive_volume_spread_examples⟩
