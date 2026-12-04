import OMAStatements.S_mo_362215

open Filter Polynomial UniqueFactorizationMonoid Module
open scoped BigOperators Matrix NumberField Topology

namespace Gleason

noncomputable def orbit (R : Type*) [CommRing R] : ℕ → R[X]
  | 0 => 0
  | n + 1 => orbit R n ^ 2 + X

theorem map_orbit {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (orbit R n).map f = orbit S n := by
  induction n with
  | zero => simp [orbit]
  | succ n ih => simp [orbit, ih]

theorem orbit_monic_degree (R : Type*) [CommRing R] [IsDomain R] (n : ℕ) :
    (orbit R (n + 1)).Monic ∧ (orbit R (n + 1)).natDegree = 2 ^ n := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
      obtain ⟨hm, hd⟩ := ih
      have hpow : (orbit R (n + 1) ^ 2).natDegree = 2 ^ (n + 1) := by
        rw [natDegree_pow, hd, pow_succ, mul_comm]
      have hlt : (X : R[X]).natDegree < (orbit R (n + 1) ^ 2).natDegree := by
        rw [natDegree_X, hpow, pow_succ]
        have h : 0 < 2 ^ n := by positivity
        omega
      have hdeg : (X : R[X]).degree < (orbit R (n + 1) ^ 2).degree :=
        Polynomial.degree_lt_degree hlt
      exact ⟨(hm.pow 2).add_of_left hdeg, (natDegree_add_eq_left_of_natDegree_lt hlt).trans hpow⟩

theorem mod_two_derivative (n : ℕ) : (orbit (ZMod 2) (n + 1)).derivative = 1 := by
  rw [orbit, derivative_add, derivative_pow, derivative_X]
  have ht : (2 : ZMod 2) = 0 := by decide
  simp [ht]

theorem orbit_mod_two_separable (n : ℕ) : (orbit (ZMod 2) (n + 1)).Separable := by
  unfold Separable
  rw [mod_two_derivative]
  exact isCoprime_one_right

theorem monic_squarefree_of_reduction {R S : Type*} [CommRing R] [IsDomain R]
    [Field S] (map : R →+* S) {f : R[X]} (hm : f.Monic) (hs : Squarefree (f.map map)) :
    Squarefree f := by
  intro p hpd
  have hlc : IsUnit p.leadingCoeff := by
    obtain ⟨q, hq⟩ := hpd
    have h : p.leadingCoeff * (p.leadingCoeff * q.leadingCoeff) = 1 := by
      have hfm := hm.leadingCoeff
      rw [hq, leadingCoeff_mul, leadingCoeff_mul] at hfm
      simpa only [mul_assoc] using hfm
    exact isUnit_iff_exists_inv'.mpr ⟨_, (mul_comm _ _).trans h⟩
  have hdeg : (p.map map).natDegree = p.natDegree := natDegree_map_eq_of_isUnit_leadingCoeff map hlc
  have hunit : IsUnit (p.map map) := hs _ (by
    obtain ⟨q, hq⟩ := hpd
    exact ⟨q.map map, by rw [hq, Polynomial.map_mul, Polynomial.map_mul]⟩)
  have hz : p.natDegree = 0 := by
    rw [← hdeg]
    exact natDegree_eq_of_degree_eq_some (isUnit_iff_degree_eq_zero.mp hunit)
  rw [eq_C_of_natDegree_eq_zero hz, isUnit_C]
  simpa only [leadingCoeff, hz] using hlc

theorem orbit_squarefree (n : ℕ) : Squarefree (orbit ℤ (n + 1)) := by
  apply monic_squarefree_of_reduction (Int.castRingHom (ZMod 2)) (orbit_monic_degree ℤ n).1
  rw [map_orbit]
  exact (orbit_mod_two_separable n).squarefree

noncomputable def orbitStep {R : Type*} [Ring R] (c : R) (x : R) : R := x ^ 2 + c

theorem eval₂_orbit {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (c : S) (n : ℕ) :
    (orbit R n).eval₂ f c = (orbitStep c)^[n] 0 := by
  induction n with
  | zero => simp [orbit]
  | succ n ih => simp [orbit, Function.iterate_succ_apply', orbitStep, eval₂_pow, ih]

abbrev Quot (p : ℤ[X]) := ℤ[X] ⧸ Ideal.span {p}

noncomputable def quotientMap (p : ℤ[X]) : ℤ[X] →+* Quot p := Ideal.Quotient.mk _

noncomputable def factorPeriod (p : ℤ[X]) : ℕ :=
  Function.minimalPeriod (orbitStep (quotientMap p X)) 0

theorem orbit_dvd_iff_period_dvd (p : ℤ[X]) (n : ℕ) :
    p ∣ orbit ℤ n ↔ factorPeriod p ∣ n := by
  rw [factorPeriod, ← Function.isPeriodicPt_iff_minimalPeriod_dvd]
  have hv : quotientMap p (orbit ℤ n) = (orbitStep (quotientMap p X))^[n] 0 := by
    induction n with
    | zero => simp [orbit]
    | succ n ih => simp [orbit, map_pow, Function.iterate_succ_apply', orbitStep, ih]
  change p ∣ orbit ℤ n ↔ _ = 0
  rw [← hv]
  change p ∣ orbit ℤ n ↔ Ideal.Quotient.mk (Ideal.span {p}) (orbit ℤ n) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

theorem eval_norm_le_two_of_root {n : ℕ} (hn : 0 < n) (c : ℂ)
    (hroot : (orbit ℤ n).eval₂ (Int.castRingHom ℂ) c = 0) : ‖c‖ ≤ 2 := by
  by_contra! hc
  have hlower (k : ℕ) : ‖c‖ ≤ ‖(orbitStep c)^[k + 1] 0‖ := by
    induction k with
    | zero => simp [orbitStep]
    | succ k ih =>
        let w := (orbitStep c)^[k + 1] 0
        have hw : ‖c‖ ≤ ‖w‖ := ih
        have ht : ‖w‖ ^ 2 - ‖c‖ ≤ ‖w ^ 2 + c‖ := by
          have hh := norm_sub_le (w ^ 2 + c) c
          rw [add_sub_cancel_right, norm_pow] at hh
          linarith
        have hg : ‖w‖ ≤ ‖w‖ ^ 2 - ‖c‖ := by nlinarith [norm_nonneg w]
        rw [Function.iterate_succ_apply']
        exact hw.trans (hg.trans ht)
  rw [eval₂_orbit] at hroot
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := hlower k
  rw [hroot, norm_zero] at h
  linarith

private theorem orbit_monic {n : ℕ} (hn : n ≠ 0) : (orbit ℤ n).Monic := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact (orbit_monic_degree ℤ k).1

noncomputable def orbitFactors (n : ℕ) : Finset ℤ[X] := by
  classical
  exact (normalizedFactors (orbit ℤ n)).toFinset

noncomputable def periodFactors (n : ℕ) : Finset ℤ[X] :=
  (orbitFactors n).filter fun p => factorPeriod p = n

noncomputable def gleason (n : ℕ) : ℤ[X] := ∏ p ∈ periodFactors n, p

theorem mem_orbitFactors_iff {n : ℕ} (hn : n ≠ 0) (p : ℤ[X]) :
    p ∈ orbitFactors n ↔ Irreducible p ∧ normalize p = p ∧ p ∣ orbit ℤ n := by
  unfold orbitFactors
  rw [Multiset.mem_toFinset, mem_normalizedFactors_iff' (orbit_monic hn).ne_zero]

theorem orbitFactors_monic {n : ℕ} (hn : n ≠ 0) {p : ℤ[X]} (hp : p ∈ orbitFactors n) :
    p.Monic := by
  obtain ⟨_, hpNorm, q, hq⟩ := (mem_orbitFactors_iff hn p).mp hp
  have hlc : IsUnit p.leadingCoeff := by
    have hh := (orbit_monic hn).leadingCoeff
    rw [hq, leadingCoeff_mul] at hh
    exact isUnit_iff_exists_inv'.mpr ⟨q.leadingCoeff, (mul_comm _ _).trans hh⟩
  change leadingCoeff p = 1
  calc
    leadingCoeff p = leadingCoeff (normalize p) := congrArg leadingCoeff hpNorm.symm
    _ = normalize (leadingCoeff p) := leadingCoeff_normalize p
    _ = 1 := normalize_eq_one.mpr hlc

private theorem prod_orbitFactors {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ orbitFactors n, p) = orbit ℤ n := by
  classical
  have hMonic := orbit_monic hn
  have hs : Squarefree (orbit ℤ n) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact orbit_squarefree k
  have hNodup := (squarefree_iff_nodup_normalizedFactors hMonic.ne_zero).mp hs
  rw [orbitFactors, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hNodup.dedup]
  change ((normalizedFactors (orbit ℤ n)).map (fun (p : ℤ[X]) => p)).prod = _
  rw [Multiset.map_id', prod_normalizedFactors_eq hMonic.ne_zero, hMonic.normalize_eq_self]

private theorem factor_partition {n : ℕ} (hn : n ≠ 0) :
    n.divisors.biUnion periodFactors = orbitFactors n := by
  classical
  ext p
  rw [Finset.mem_biUnion, mem_orbitFactors_iff hn]
  constructor
  · rintro ⟨d, hd, hmember⟩
    obtain ⟨hfactor, hperiod⟩ := Finset.mem_filter.mp hmember
    obtain ⟨hirr, hnorm, _⟩ := (mem_orbitFactors_iff (Nat.pos_of_mem_divisors hd).ne' p).mp hfactor
    refine ⟨hirr, hnorm, (orbit_dvd_iff_period_dvd p n).mpr ?_⟩
    rw [hperiod]
    exact Nat.dvd_of_mem_divisors hd
  · rintro ⟨hirr, hnorm, hdiv⟩
    let d := factorPeriod p
    have hdn : d ∣ n := (orbit_dvd_iff_period_dvd p n).mp hdiv
    have hd : d ∈ n.divisors := Nat.mem_divisors.mpr ⟨hdn, hn⟩
    have hdiv' : p ∣ orbit ℤ d := (orbit_dvd_iff_period_dvd p d).mpr dvd_rfl
    exact ⟨d, hd, Finset.mem_filter.mpr ⟨(mem_orbitFactors_iff (Nat.pos_of_mem_divisors hd).ne' p).mpr
      ⟨hirr, hnorm, hdiv'⟩, rfl⟩⟩

theorem gleason_zero : gleason 0 = 1 := by
  classical
  simp [gleason, periodFactors, orbitFactors, orbit]

theorem gleason_monic {n : ℕ} (hn : n ≠ 0) : (gleason n).Monic := by
  apply monic_prod_of_monic
  exact fun p hp => orbitFactors_monic hn (Finset.mem_filter.mp hp).1

theorem gleason_product {n : ℕ} (hn : n ≠ 0) : (∏ d ∈ n.divisors, gleason d) = orbit ℤ n := by
  classical
  have hsep : Set.PairwiseDisjoint (↑n.divisors) periodFactors := by
    intro a _ b _ hab
    change Disjoint (periodFactors a) (periodFactors b)
    rw [Finset.disjoint_left]
    intro p hpa hpb
    exact hab ((Finset.mem_filter.mp hpa).2.symm.trans (Finset.mem_filter.mp hpb).2)
  change (∏ d ∈ n.divisors, ∏ p ∈ periodFactors d, p) = orbit ℤ n
  rw [← Finset.prod_biUnion hsep, factor_partition hn, prod_orbitFactors hn]

theorem gleason_dvd_orbit {n : ℕ} (hn : n ≠ 0) : gleason n ∣ orbit ℤ n := by
  rw [← gleason_product hn]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self n hn)

theorem gleason_roots_bounded {n : ℕ} (hn : 0 < n) {c : ℂ}
    (hc : (gleason n).eval₂ (Int.castRingHom ℂ) c = 0) : ‖c‖ ≤ 2 := by
  obtain ⟨q, hq⟩ := gleason_dvd_orbit hn.ne'
  apply eval_norm_le_two_of_root hn c
  rw [hq, eval₂_mul, hc, zero_mul]

/-- A monic integer polynomial with separable reduction modulo two has nonzero discriminant. -/
theorem discr_ne_zero_of_separable_mod_two (p : ℤ[X]) (hm : p.Monic)
    (hsep : (p.map (Int.castRingHom (ZMod 2))).Separable) : p.discr ≠ 0 := by
  by_cases hdeg : p.natDegree = 0
  · obtain rfl := eq_one_of_monic_natDegree_zero hm hdeg
    simpa only [← C_1, discr_C] using (one_ne_zero : (1 : ℤ) ≠ 0)
  have hpdeg : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)
  intro hzero
  let φ := Int.castRingHom (ZMod 2)
  let p₂ := p.map φ
  have hm₂ : p₂.Monic := hm.map φ
  have hn₂ : p₂.natDegree = p.natDegree := hm.natDegree_map φ
  have hres : p.resultant p.derivative p.natDegree (p.natDegree - 1) = 0 := by
    rw [resultant_deriv hpdeg, hzero, mul_zero]
  have hres₂ : p₂.resultant p₂.derivative p₂.natDegree (p₂.natDegree - 1) = 0 := by
    rw [hn₂, show p₂.derivative = p.derivative.map φ from derivative_map p φ,
      resultant_map_map, hres, map_zero]
  have hdle := natDegree_derivative_le p₂
  have hpad : p₂.resultant p₂.derivative p₂.natDegree (p₂.natDegree - 1) =
      p₂.resultant p₂.derivative := by
    let slack := p₂.natDegree - 1 - p₂.derivative.natDegree
    calc
      _ = p₂.resultant p₂.derivative p₂.natDegree (p₂.derivative.natDegree + slack) := by
        rw [show p₂.derivative.natDegree + slack = _ from Nat.add_sub_of_le hdle]
      _ = _ := by
        rw [resultant_add_right_deg _ _ _ _ _ le_rfl, coeff_natDegree, hm₂.leadingCoeff, one_pow, one_mul]
  exact ((isUnit_resultant_iff_isCoprime hm₂).mpr hsep).ne_zero (hpad.symm.trans hres₂)

theorem gleason_discr_ne_zero {n : ℕ} (hn : 0 < n) : (gleason n).discr ≠ 0 := by
  apply discr_ne_zero_of_separable_mod_two _ (gleason_monic hn.ne')
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  apply (orbit_mod_two_separable k).of_dvd
  rw [← map_orbit (Int.castRingHom (ZMod 2))]
  exact Polynomial.map_dvd _ (gleason_dvd_orbit (Nat.succ_ne_zero _))

theorem intCast_resultant_eq_root_product (p g : ℤ[X]) (hm : p.Monic) {n : ℕ}
    (hg : g.natDegree ≤ n) :
    (p.resultant g p.natDegree n : ℂ) =
      (((p.map (Int.castRingHom ℂ)).roots).map (g.map (Int.castRingHom ℂ)).eval).prod := by
  let f := Int.castRingHom ℂ
  change f _ = _
  rw [← resultant_map_map, ← hm.natDegree_map f,
    resultant_eq_prod_eval _ _ _ (natDegree_map_le.trans hg) (IsAlgClosed.splits _),
    (hm.map f).leadingCoeff, one_pow, one_mul]

theorem norm_derivative_root_product (p : ℤ[X]) (hm : p.Monic) :
    ‖(((p.map (Int.castRingHom ℂ)).roots).map (p.map (Int.castRingHom ℂ)).derivative.eval).prod‖ =
      |(p.discr : ℝ)| := by
  by_cases hd : p.natDegree = 0
  · obtain rfl := eq_one_of_monic_natDegree_zero hm hd
    have hdisc : (1 : ℤ[X]).discr = 1 := by simpa only [C_1] using (discr_C (1 : ℤ))
    simp [hdisc]
  have h := intCast_resultant_eq_root_product p p.derivative hm (natDegree_derivative_le p)
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)), hm.leadingCoeff,
    mul_one, ← derivative_map] at h
  have hn := congrArg (fun z : ℂ => ‖z‖) h
  simpa [norm_mul, norm_pow, Complex.norm_intCast] using hn.symm

theorem abs_discr_mul_le (p q : ℤ[X]) (hp : p.Monic) (hq : q.Monic)
    (hdisc : (p * q).discr ≠ 0) :
    |(p.discr : ℝ)| * |(q.discr : ℝ)| ≤ |((p * q).discr : ℝ)| := by
  let f := Int.castRingHom ℂ
  let P := p.map f
  let Q := q.map f
  have hP := hp.map f
  have hQ := hq.map f
  have he (r : ℂ[X]) (x : ℂ) (hx : x ∈ r.roots) : r.eval x = 0 := by
    by_cases hr : r = 0
    · simp [hr]
    · exact (mem_roots hr).mp hx
  have leftEval : (P.roots.map (P * Q).derivative.eval) =
      P.roots.map (fun x => P.derivative.eval x * Q.eval x) := by
    apply Multiset.map_congr rfl
    intro x hx
    simp [derivative_mul, he P x hx]
  have rightEval : (Q.roots.map (P * Q).derivative.eval) =
      Q.roots.map (fun x => P.eval x * Q.derivative.eval x) := by
    apply Multiset.map_congr rfl
    intro x hx
    simp [derivative_mul, he Q x hx]
  have crossLeft := intCast_resultant_eq_root_product p q hp (le_refl q.natDegree)
  have crossRight := intCast_resultant_eq_root_product q p hq (le_refl p.natDegree)
  have h := (norm_derivative_root_product (p * q) (hp.mul hq)).symm
  change _ = ‖(((p * q).map f).roots.map ((p * q).map f).derivative.eval).prod‖ at h
  rw [Polynomial.map_mul] at h
  change _ = ‖((P * Q).roots.map (P * Q).derivative.eval).prod‖ at h
  rw [roots_mul (mul_ne_zero hP.ne_zero hQ.ne_zero), Multiset.map_add, Multiset.prod_add, leftEval, rightEval,
    Multiset.prod_map_mul, Multiset.prod_map_mul, ← crossLeft, ← crossRight] at h
  simp only [norm_mul, Complex.norm_intCast] at h
  rw [norm_derivative_root_product p hp, norm_derivative_root_product q hq] at h
  have hLeft : p.resultant q p.natDegree q.natDegree ≠ 0 := by
    intro hz
    simp [hz] at h
    exact hdisc h
  have hRight : q.resultant p q.natDegree p.natDegree ≠ 0 := by
    intro hz
    simp [hz] at h
    exact hdisc h
  have hLeft' : (1 : ℝ) ≤ |(p.resultant q p.natDegree q.natDegree : ℝ)| := by
    exact_mod_cast Int.one_le_abs hLeft
  have hRight' : (1 : ℝ) ≤ |(q.resultant p q.natDegree p.natDegree : ℝ)| := by
    exact_mod_cast Int.one_le_abs hRight
  rw [h]
  calc
    _ = (|(p.discr : ℝ)| * 1) * (1 * |(q.discr : ℝ)|) := by simp
    _ ≤ _ := by gcongr

private theorem norm_product_bound {α : Type*} (s : Multiset α) (f : α → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x ∈ s, ‖f x‖ ≤ C) :
    ‖(s.map f).prod‖ ≤ C ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
      exact mul_le_mul (h x (Multiset.mem_cons_self _ _))
        (ih fun y hy => h y (Multiset.mem_cons_of_mem hy)) (norm_nonneg _) hC

private theorem derivative_eval_norm_le (p : ℂ[X]) (hm : p.Monic)
    (hroot : ∀ z, p.eval z = 0 → ‖z‖ ≤ 2) {x : ℂ} (hx : p.eval x = 0) :
    ‖p.derivative.eval x‖ ≤ (4 : ℝ) ^ p.natDegree := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hx
  have hqm : q.Monic := (monic_X_sub_C x).of_mul_monic_left (hq ▸ hm)
  have hqd : q.natDegree ≤ p.natDegree := natDegree_le_of_dvd ⟨X - C x, by rw [hq, mul_comm]⟩ hm.ne_zero
  have heval : p.derivative.eval x = q.eval x := by
    rw [hq, derivative_mul]
    simp
  rw [heval, (IsAlgClosed.splits q).eval_eq_prod_roots_of_monic hqm]
  have hcast := norm_product_bound q.roots (fun z => x - z) (C := 4) (by norm_num) ?_
  · rw [← (IsAlgClosed.splits q).natDegree_eq_card_roots] at hcast
    exact hcast.trans (pow_le_pow_right₀ (by norm_num) hqd)
  · intro z hz
    have hqroot := (mem_roots hqm.ne_zero).mp hz
    have hzroot : p.eval z = 0 := by rw [hq, eval_mul, show q.eval z = 0 from hqroot, mul_zero]
    exact (norm_sub_le x z).trans (by linarith [hroot x hx, hroot z hzroot])

/-- Root bounds control the absolute discriminant through the monic resultant formula. -/
theorem discr_le_of_roots_le_two (p : ℤ[X]) (hm : p.Monic)
    (hroot : ∀ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z = 0 → ‖z‖ ≤ 2) :
    |(p.discr : ℝ)| ≤ (4 : ℝ) ^ (p.natDegree * p.natDegree) := by
  let φ := Int.castRingHom ℂ
  let q := p.map φ
  have hq : q.Monic := hm.map φ
  have hdeg : q.natDegree = p.natDegree := hm.natDegree_map φ
  have hqroot (z : ℂ) (hr : q.eval z = 0) : ‖z‖ ≤ 2 := by
    apply hroot
    simpa [q, φ, eval_map] using hr
  have hnorm' := norm_derivative_root_product p hm
  rw [← hnorm', pow_mul, ← hdeg, (IsAlgClosed.splits q).natDegree_eq_card_roots]
  apply norm_product_bound _ _ (by positivity)
  intro x hx
  have hxroot : q.eval x = 0 := (mem_roots hq.ne_zero).mp hx
  have hb := derivative_eval_norm_le q hq hqroot hxroot
  simpa [q, φ, derivative_map, (IsAlgClosed.splits q).natDegree_eq_card_roots] using hb

theorem gleason_upper_bound {n : ℕ} (hn : 0 < n) :
    Real.log |((gleason n).discr : ℝ)| ≤ Real.log 4 * (4 : ℝ) ^ n := by
  have hm := gleason_monic hn.ne'
  have hq := discr_le_of_roots_le_two (gleason n) hm fun _ hz => gleason_roots_bounded hn hz
  have hpos : 0 < |((gleason n).discr : ℝ)| := abs_pos.mpr (by exact_mod_cast gleason_discr_ne_zero hn)
  have hlog := Real.log_le_log hpos hq
  rw [Real.log_pow] at hlog
  have hdeg : (gleason n).natDegree ≤ 2 ^ n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hd := natDegree_le_of_dvd (gleason_dvd_orbit (Nat.succ_ne_zero _)) (orbit_monic_degree ℤ k).1.ne_zero
    rw [(orbit_monic_degree ℤ k).2] at hd
    exact hd.trans (pow_le_pow_right₀ (by decide) (Nat.le_succ k))
  have hs : ((gleason n).natDegree : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hdeg
  push_cast at hlog
  calc
    _ ≤ ((gleason n).natDegree : ℝ) * ((gleason n).natDegree : ℝ) * Real.log 4 := hlog
    _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n * Real.log 4 := by gcongr
    _ = Real.log 4 * (4 : ℝ) ^ n := by rw [← mul_pow]; norm_num [mul_comm]

private theorem sum_shifted_twos (m : ℕ) :
    (∑ d ∈ Finset.range (m + 1), (2 : ℕ) ^ (d - 1)) = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.add_sub_cancel, pow_succ]
      omega

private theorem orbit_natDegree {n : ℕ} (hn : 0 < n) : (orbit ℤ n).natDegree = 2 ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using (orbit_monic_degree ℤ k).2

private theorem gleason_degree_le {n : ℕ} (hn : 0 < n) :
    (gleason n).natDegree ≤ 2 ^ (n - 1) := by
  rw [← orbit_natDegree hn]
  exact natDegree_le_of_dvd (gleason_dvd_orbit hn.ne') (by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact (orbit_monic_degree ℤ k).1.ne_zero)

/-- The factor of exact period n has a fixed positive fraction of the total degree. -/
theorem gleason_degree_lower {n : ℕ} (hn : 3 ≤ n) :
    (2 : ℕ) ^ (n - 2) ≤ (gleason n).natDegree := by
  classical
  have hn0 : 0 < n := by omega
  let rest := n.divisors.erase n
  have hrest : rest ⊆ Finset.range (n / 2 + 1) := by
    intro d hd
    have hn_d := (Finset.mem_erase.mp hd).1
    have hdiv := (Finset.mem_erase.mp hd).2
    obtain ⟨k, hk⟩ := Nat.dvd_of_mem_divisors hdiv
    have hk0 : k ≠ 0 := by intro h; simp [h, hn0.ne'] at hk
    have hk1 : k ≠ 1 := by intro h; exact hn_d (by simpa [h] using hk.symm)
    have htwo : 2 ≤ k := by omega
    have hmul := Nat.mul_le_mul_left d htwo
    rw [← hk] at hmul
    apply Finset.mem_range.mpr
    omega
  have hsumRest : (∑ d ∈ rest, (gleason d).natDegree) ≤ 2 ^ (n / 2) := by
    calc
      _ ≤ ∑ d ∈ rest, (2 : ℕ) ^ (d - 1) := Finset.sum_le_sum fun _ hd =>
        gleason_degree_le (Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hd))
      _ ≤ ∑ d ∈ Finset.range (n / 2 + 1), (2 : ℕ) ^ (d - 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hrest fun _ _ _ => Nat.zero_le _
      _ = _ := sum_shifted_twos _
  have hsum : (∑ d ∈ n.divisors, (gleason d).natDegree) = 2 ^ (n - 1) := by
    rw [← natDegree_prod_of_monic _ _ (fun d hd => gleason_monic (Nat.pos_of_mem_divisors hd).ne'),
      gleason_product hn0.ne', orbit_natDegree hn0]
  have hsplit := Finset.sum_erase_add _ (fun d => (gleason d).natDegree) (Nat.mem_divisors_self n hn0.ne')
  change (∑ d ∈ rest, (gleason d).natDegree) + (gleason n).natDegree = _ at hsplit
  rw [hsum, show n - 1 = (n - 2) + 1 by omega, pow_succ] at hsplit
  have hp : (2 : ℕ) ^ (n / 2) ≤ 2 ^ (n - 2) := pow_le_pow_right₀ (by decide) (by omega)
  omega

private theorem orbit_step_eval (n : ℕ) (a : ℤ) :
    (orbit ℤ (n + 1)).eval a = (orbit ℤ n).eval a ^ 2 + a := by
  simp [orbit, eval_pow]

private theorem integer_periodic_parameter {a : ℤ} {n : ℕ} (hn : 0 < n)
    (h : (orbit ℤ n).eval a = 0) : a = 0 ∨ a = -1 := by
  by_contra! ha
  have h1 : (orbit ℤ 1).eval a = a := by simp [orbit]
  rcases lt_trichotomy 0 a with hpos | heq | hneg
  · have hge : ∀ k : ℕ, a ≤ (orbit ℤ (k + 1)).eval a := by
      intro k
      cases k with
      | zero => rw [h1]
      | succ k => rw [orbit_step_eval]; linarith [sq_nonneg ((orbit ℤ (k + 1)).eval a)]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact (not_le_of_gt hpos) (h ▸ hge k)
  · exact ha.1 heq.symm
  · have ha2 : a ≤ -2 := by omega
    have ht : 0 ≤ a * (a + 2) := mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hge : ∀ k : ℕ, -a ≤ (orbit ℤ (k + 2)).eval a := by
      intro k
      induction k with
      | zero => rw [orbit_step_eval, h1]; nlinarith
      | succ k ih =>
          rw [show k.succ + 2 = k + 2 + 1 by omega, orbit_step_eval]
          let x := (orbit ℤ (k + 2)).eval a
          have hx : 0 ≤ (x + a) * (x - a) := mul_nonneg (by dsimp [x]; omega) (by dsimp [x]; omega)
          change -a ≤ x ^ 2 + a
          nlinarith
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    cases k with
    | zero => rw [h1] at h; omega
    | succ k =>
        have hk : k.succ.succ = k + 2 := by omega
        rw [hk] at h
        have hh := hge k
        omega

theorem periodFactor_natDegree {n : ℕ} (hn : 3 ≤ n) {p : ℤ[X]} (hp : p ∈ periodFactors n) :
    1 < p.natDegree := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨hpO, hperiod⟩ := Finset.mem_filter.mp hp
  obtain ⟨hirr, _, hdiv⟩ := (mem_orbitFactors_iff hn0 p).mp hpO
  have hm := orbitFactors_monic hn0 hpO
  have hd0 : p.natDegree ≠ 0 := by
    intro h
    exact hirr.not_isUnit (eq_one_of_monic_natDegree_zero hm h ▸ isUnit_one)
  by_contra! hd
  have hd1 : p.natDegree = 1 := by omega
  let a := - p.coeff 0
  have heq : p = X - C a := by
    rw [hm.eq_X_add_C hd1]
    simp [a]
  have hroot : (orbit ℤ n).eval a = 0 := dvd_iff_isRoot.mp (heq ▸ hdiv)
  rcases integer_periodic_parameter (by omega) hroot with h0 | hneg
  · have hdiv1 : p ∣ orbit ℤ 1 := by
      rw [heq, dvd_iff_isRoot, IsRoot.def, h0]
      simp [orbit]
    have h := (orbit_dvd_iff_period_dvd p 1).mp hdiv1
    rw [hperiod] at h
    have := Nat.le_of_dvd (by decide : 0 < 1) h
    omega
  · have hdiv2 : p ∣ orbit ℤ 2 := by
      rw [heq, dvd_iff_isRoot, IsRoot.def, hneg]
      norm_num [orbit, eval_pow]
    have h := (orbit_dvd_iff_period_dvd p 2).mp hdiv2
    rw [hperiod] at h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega

/-- A uniform exponential lower bound for discriminants of nontrivial number fields. -/
theorem strong_minkowski_lower (K : Type*) [Field K] [NumberField K]
    (hd : 1 < finrank ℚ K) : (3 / 2 : ℝ) ^ finrank ℚ K ≤ |(NumberField.discr K : ℝ)| := by
  let d := finrank ℚ K
  change (3 / 2 : ℝ) ^ d ≤ _
  have hp : (3 / 2 : ℝ)^2 ≤ (3 / 2 : ℝ)^d := pow_le_pow_right₀ (by norm_num) hd
  have hp' : (1 : ℝ) ≤ (4 / 9 : ℝ) * (3 / 2 : ℝ)^d := by
    norm_num at hp ⊢
    linarith
  calc
    _ = (3 / 2 : ℝ)^d * 1 := (mul_one _).symm
    _ ≤ (3 / 2 : ℝ)^d * ((4 / 9 : ℝ) * (3 / 2 : ℝ)^d) :=
      mul_le_mul_of_nonneg_left hp' (by positivity)
    _ = (4 / 9 : ℝ) * ((3 / 2 : ℝ) * (3 / 2 : ℝ))^d := by rw [mul_pow]; ring
    _ ≤ (4 / 9 : ℝ) * (3 * Real.pi / 4)^d := by
      gcongr
      linarith [Real.pi_gt_three]
    _ ≤ _ := by
      rw [← Int.cast_abs]
      exact NumberField.abs_discr_ge hd

theorem field_discr_le_integral_basis_discr (K : Type*) [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (hintegral : IsIntegral ℤ pb.gen) :
    |(NumberField.discr K : ℝ)| ≤ |(Algebra.discr ℚ pb.basis : ℝ)| := by
  classical
  let e : Fin pb.dim ≃ Free.ChooseBasisIndex ℤ (𝓞 K) := Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_basis pb.basis,
      ← Module.finrank_eq_card_basis (NumberField.integralBasis K)])
  let x (i : Fin pb.dim) : 𝓞 K := ⟨pb.gen ^ (i : ℕ), hintegral.pow _⟩
  -- It is simpler to use the index set of the integral basis for the matrix identity.
  let Q : Matrix (Free.ChooseBasisIndex ℤ (𝓞 K)) (Free.ChooseBasisIndex ℤ (𝓞 K)) ℤ :=
    fun i j => (NumberField.RingOfIntegers.basis K).repr (x (e.symm j)) i
  have hcoords (i j : Free.ChooseBasisIndex ℤ (𝓞 K)) :
      (NumberField.integralBasis K).repr (pb.basis (e.symm j)) i =
        algebraMap ℤ ℚ (Q i j) := by
    rw [pb.basis_eq_pow]
    exact NumberField.integralBasis_repr_apply K (x (e.symm j)) i
  have hfamily : pb.basis ∘ e.symm =
      (NumberField.integralBasis K) ᵥ* (Q.map (algebraMap ℤ ℚ)).map (algebraMap ℚ K) := by
    funext j
    simp only [Function.comp_apply, Matrix.vecMul, dotProduct, Matrix.map_apply]
    conv_lhs => rw [← (NumberField.integralBasis K).sum_repr (pb.basis (e.symm j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [hcoords, Algebra.smul_def, mul_comm]
  have heq := Algebra.discr_of_matrix_vecMul (A := ℚ) (NumberField.integralBasis K)
    (Q.map (algebraMap ℤ ℚ))
  have hdet : (Q.map (algebraMap ℤ ℚ)).det = algebraMap ℤ ℚ Q.det :=
    (RingHom.map_det _ Q).symm
  rw [← hfamily, Algebra.discr_reindex, hdet, ← NumberField.coe_discr] at heq
  change Algebra.discr ℚ pb.basis = (Q.det : ℚ)^2 * (NumberField.discr K : ℚ) at heq
  have hQ : Q.det ≠ 0 := by
    intro h
    exact Algebra.discr_not_zero_of_basis ℚ pb.basis (by rw [heq, h]; simp)
  have heqReal := congrArg (fun q : ℚ => (q : ℝ)) heq
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast] at heqReal
  rw [heqReal, abs_mul, abs_pow]
  apply le_mul_of_one_le_left (abs_nonneg _)
  have hd : (1 : ℝ) ≤ |(Q.det : ℝ)| := by exact_mod_cast Int.one_le_abs hQ
  exact one_le_pow₀ hd

private theorem norm_aeval_derivative (K : Type*) [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (p : ℤ[X]) (hmin : minpoly ℚ pb.gen = p.map (Int.castRingHom ℚ)) :
    algebraMap ℚ ℂ (Algebra.norm ℚ (aeval pb.gen (minpoly ℚ pb.gen).derivative)) =
      (((p.map (Int.castRingHom ℂ)).roots).map (p.map (Int.castRingHom ℂ)).derivative.eval).prod := by
  classical
  let m := minpoly ℚ pb.gen
  have hm : m.map (algebraMap ℚ ℂ) = p.map (Int.castRingHom ℂ) := by
    dsimp [m]
    rw [hmin, Polynomial.map_map]
    congr 1
  have hnodup : (m.aroots ℂ).Nodup :=
    nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable ℚ pb.gen))
  change algebraMap ℚ ℂ (Algebra.norm ℚ (aeval pb.gen m.derivative)) = _
  rw [Algebra.norm_eq_prod_embeddings ℚ ℂ]
  rw [Fintype.prod_equiv pb.liftEquiv'
    (fun (σ : K →ₐ[ℚ] ℂ) => σ (aeval pb.gen m.derivative))
    (fun x => (m.map (algebraMap ℚ ℂ)).derivative.eval x.1)]
  · rw [Finset.prod_mem_multiset (m.aroots ℂ) _ (m.map (algebraMap ℚ ℂ)).derivative.eval (fun _ => rfl),
      Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
    simp only [aroots_def, hm]
  · intro σ
    rw [PowerBasis.liftEquiv'_apply_coe, derivative_map, eval_map_algebraMap, aeval_algHom_apply]

private theorem powerBasis_discr_eq_abs_polynomial_discr (K : Type*) [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (p : ℤ[X]) (hp : p.Monic)
    (hmin : minpoly ℚ pb.gen = p.map (Int.castRingHom ℚ)) :
    |(Algebra.discr ℚ pb.basis : ℝ)| = |(p.discr : ℝ)| := by
  have h := congrArg (algebraMap ℚ ℂ) (Algebra.discr_powerBasis_eq_norm ℚ pb)
  rw [map_mul, map_pow, map_neg, map_one, norm_aeval_derivative K pb p hmin] at h
  calc
    _ = ‖algebraMap ℚ ℂ (Algebra.discr ℚ pb.basis)‖ := (Complex.norm_ratCast _).symm
    _ = ‖(((p.map (Int.castRingHom ℂ)).roots).map
        (p.map (Int.castRingHom ℂ)).derivative.eval).prod‖ := by
      rw [h, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    _ = _ := norm_derivative_root_product p hp

theorem irreducible_discr_lower (p : ℤ[X]) (hp : p.Monic) (hirr : Irreducible p)
    (hdeg : 1 < p.natDegree) :
    (3 / 2 : ℝ) ^ p.natDegree ≤ |(p.discr : ℝ)| := by
  let q := p.map (Int.castRingHom ℚ)
  have hqMonic : q.Monic := hp.map _
  have hqIrred : Irreducible q := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp.isPrimitive).mp hirr
  let : Fact (Irreducible q) := ⟨hqIrred⟩
  let K := AdjoinRoot q
  let pb : PowerBasis ℚ K := AdjoinRoot.powerBasis hqMonic.ne_zero
  let : Module.Finite ℚ K := Module.Finite.of_basis pb.basis
  let : NumberField K := NumberField.of_module_finite ℚ K
  have hdim : finrank ℚ K = p.natDegree :=
    (PowerBasis.finrank pb).trans (hp.natDegree_map _)
  have hα : IsIntegral ℤ pb.gen := by
    refine ⟨p, hp, ?_⟩
    change aeval (AdjoinRoot.root q) p = 0
    rw [← aeval_map_algebraMap (A := ℚ)]
    exact (AdjoinRoot.aeval_eq q).trans AdjoinRoot.mk_self
  have hmin : minpoly ℚ pb.gen = p.map (Int.castRingHom ℚ) :=
    AdjoinRoot.minpoly_powerBasis_gen_of_monic hqMonic
  calc
    _ = (3 / 2 : ℝ) ^ finrank ℚ K := by rw [hdim]
    _ ≤ |(NumberField.discr K : ℝ)| := strong_minkowski_lower K (hdim ▸ hdeg)
    _ ≤ |(Algebra.discr ℚ pb.basis : ℝ)| := field_discr_le_integral_basis_discr K pb hα
    _ = _ := powerBasis_discr_eq_abs_polynomial_discr K pb p hp hmin

private theorem monic_of_periodFactor {n : ℕ} (hn : 0 < n) {p : ℤ[X]}
    (hp : p ∈ periodFactors n) : p.Monic :=
  orbitFactors_monic hn.ne' (Finset.mem_filter.mp hp).1

private theorem product_periodFactors_discr_ne_zero {n : ℕ} (hn : 0 < n) {s : Finset ℤ[X]}
    (hs : s ⊆ periodFactors n) : (∏ p ∈ s, p).discr ≠ 0 := by
  classical
  apply discr_ne_zero_of_separable_mod_two _ (monic_prod_of_monic s id fun p hp =>
    monic_of_periodFactor hn (hs hp))
  have hdiv : (∏ p ∈ s, p) ∣ gleason n := by
    unfold gleason
    exact Finset.prod_dvd_prod_of_subset s (periodFactors n) id hs
  have hdiv' := hdiv.trans (gleason_dvd_orbit hn.ne')
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  apply (orbit_mod_two_separable k).of_dvd
  rw [← map_orbit (Int.castRingHom (ZMod 2))]
  exact Polynomial.map_dvd _ hdiv'

private theorem product_periodFactors_lower {n : ℕ} (hn : 3 ≤ n) {s : Finset ℤ[X]}
    (hs : s ⊆ periodFactors n) :
    (3 / 2 : ℝ) ^ (∏ p ∈ s, p).natDegree ≤ |(((∏ p ∈ s, p) : ℤ[X]).discr : ℝ)| := by
  classical
  have hn0 : 0 < n := by omega
  induction s using Finset.induction_on with
  | empty =>
      have hdisc : (1 : ℤ[X]).discr = 1 := by simpa only [C_1] using (discr_C (1 : ℤ))
      simp [hdisc]
  | @insert p s hps ih =>
      have hp := hs (Finset.mem_insert_self p s)
      have hs' := (Finset.subset_insert p s).trans hs
      have hpM := monic_of_periodFactor hn0 hp
      have hsM : (∏ q ∈ s, q).Monic :=
        monic_prod_of_monic s id fun q hq => monic_of_periodFactor hn0 (hs' hq)
      have hpI := ((mem_orbitFactors_iff hn0.ne' p).mp (Finset.mem_filter.mp hp).1).1
      have hpLower := irreducible_discr_lower p hpM hpI (periodFactor_natDegree hn hp)
      have hsLower := ih hs'
      have hdisc := product_periodFactors_discr_ne_zero hn0 hs
      rw [Finset.prod_insert hps] at hdisc ⊢
      rw [natDegree_mul hpM.ne_zero hsM.ne_zero, pow_add]
      exact (mul_le_mul hpLower hsLower (by positivity) (abs_nonneg _)).trans
        (abs_discr_mul_le _ _ hpM hsM hdisc)

theorem gleason_lower_bound {n : ℕ} (hn : 3 ≤ n) :
    (Real.log (3 / 2) / 4) * (2 : ℝ) ^ n ≤ Real.log |((gleason n).discr : ℝ)| := by
  have hp : 0 < (3 / 2 : ℝ) ^ (gleason n).natDegree := by positivity
  have hb : (3 / 2 : ℝ) ^ (gleason n).natDegree ≤ |((gleason n).discr : ℝ)| :=
    product_periodFactors_lower hn (s := periodFactors n) (fun _ hx => hx)
  have hlog := Real.log_le_log hp hb
  rw [Real.log_pow] at hlog
  have hdeg : (2 : ℝ)^(n - 2) ≤ (gleason n).natDegree := by
    exact_mod_cast gleason_degree_lower hn
  have he : (2 : ℝ)^n = (2 : ℝ)^(n - 2) * 4 := by
    conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
    norm_num
  rw [he]
  calc
    _ = (2 : ℝ)^(n - 2) * Real.log (3 / 2) := by ring
    _ ≤ (gleason n).natDegree * Real.log (3 / 2) :=
      mul_le_mul_of_nonneg_right hdeg (Real.log_nonneg (by norm_num))
    _ ≤ _ := hlog

open OMA.S_mo_362215

private theorem pow_div_square_tendsto (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => c * (2 : ℝ) ^ n / (n : ℝ) ^ 2) atTop atTop := by
  have hzero := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)
  have hfromAbove : Tendsto (fun n : ℕ => (n : ℝ)^2 / (2 : ℝ)^n) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hzero, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnReal : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le hn)
    exact div_pos (pow_pos hnReal _) (by positivity)
  have hinv := Tendsto.const_mul_atTop hc hfromAbove.inv_tendsto_nhdsGT_zero
  simpa only [Pi.inv_def, inv_div, mul_div_assoc] using hinv

theorem averaged_diverges_of_lower (c : ℝ) (hc : 0 < c)
    (lower : ∀ n : ℕ, 3 ≤ n → c * (2 : ℝ)^n ≤ logDiscriminant (Gleason.gleason n)) :
    Tendsto (fun n : ℕ => averagedLogDiscriminant Gleason.gleason n / Real.log (n : ℝ))
      atTop atTop := by
  apply tendsto_atTop_mono' atTop ?_ (pow_div_square_tendsto c hc)
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
  have hn0 : 0 < n := by omega
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hnreal : (0 : ℝ) < n := zero_lt_one.trans hn1
  have hlpos := Real.log_pos hn1
  have hlogs (d : ℕ) (hd : d ∈ n.divisors) : 0 ≤ logDiscriminant (Gleason.gleason d) := by
    apply Real.log_nonneg
    exact_mod_cast Int.one_le_abs (Gleason.gleason_discr_ne_zero (Nat.pos_of_mem_divisors hd))
  have hsum : logDiscriminant (Gleason.gleason n) ≤ ∑ d ∈ n.divisors,
      logDiscriminant (Gleason.gleason d) :=
    Finset.single_le_sum (f := fun d => logDiscriminant (Gleason.gleason d))
      hlogs (Nat.mem_divisors_self n hn0.ne')
  have hden : (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self hnreal.le) hnreal.le
  calc
    c * (2 : ℝ)^n / (n : ℝ)^2 ≤ c * (2 : ℝ)^n / ((n : ℝ) * Real.log (n : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hnreal hlpos) hden
    _ ≤ (∑ d ∈ n.divisors, logDiscriminant (Gleason.gleason d)) /
        ((n : ℝ) * Real.log (n : ℝ)) := div_le_div_of_nonneg_right ((lower n hn).trans hsum) (by positivity)
    _ = _ := by rw [averagedLogDiscriminant, div_div]

theorem orbit_eq_critical (n : ℕ) : Gleason.orbit ℤ n = criticalOrbit n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Gleason.orbit, criticalOrbit, ih]

end Gleason

theorem OMA.solution : type_of% @OMA.S_mo_362215.main := by
  open OMA.S_mo_362215 in
  refine ⟨Gleason.gleason, ⟨Gleason.gleason_zero, ?_⟩,
    fun n hn => Gleason.gleason_discr_ne_zero hn,
    ⟨Real.log (3 / 2) / 4, Real.log 4,
      div_pos (Real.log_pos (by norm_num)) (by norm_num), Real.log_pos (by norm_num),
      fun n hn => ⟨Gleason.gleason_lower_bound hn, Gleason.gleason_upper_bound (by omega)⟩⟩,
    Gleason.averaged_diverges_of_lower _ (div_pos (Real.log_pos (by norm_num)) (by norm_num))
      (fun _ hn => Gleason.gleason_lower_bound hn)⟩
  intro n hn
  exact ⟨Gleason.gleason_monic hn.ne', (Gleason.gleason_product hn.ne').trans (Gleason.orbit_eq_critical n)⟩
