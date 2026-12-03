import OMAStatements.S_mo_324627

-- Credit: @romechenko

namespace OMA.S_mo_324627

open MvPolynomial
open scoped BigOperators ComplexConjugate

/-- The columns are the coefficients of the three diagonal quadrics. -/
def realCoefficients : Matrix (Fin 3) (Fin 5) ℝ :=
  ![![-1, -1, 1, 0, 0],
    ![-1, -2, 0, 1, 0],
    ![-1, -3, 0, 0, 1]]

noncomputable def quadric (k : Fin 3) : Forms :=
  ∑ i : Fin 5, C (realCoefficients k i : ℂ) * X i ^ 2

noncomputable def quartic : Forms := ∑ k : Fin 3, quadric k ^ 2

theorem quartic_homogeneous : quartic.IsHomogeneous 4 := by
  apply IsHomogeneous.sum
  intro k _
  have hq : (quadric k).IsHomogeneous 2 := by
    apply IsHomogeneous.sum
    intro i _
    exact isHomogeneous_C_mul_X_pow _ _ _
  exact hq.pow 2

def quadricValue (x : Coordinates) (k : Fin 3) : ℂ :=
  ∑ i : Fin 5, (realCoefficients k i : ℂ) * x i ^ 2

@[simp] theorem eval_quadric (x : Coordinates) (k : Fin 3) :
    eval x (quadric k) = quadricValue x k := by
  simp [quadric, quadricValue, map_sum]

theorem pderiv_quadric (j : Fin 5) (k : Fin 3) :
    (pderiv j) (quadric k) = C (realCoefficients k j : ℂ) * (2 * X j) := by
  classical
  unfold quadric
  rw [map_sum, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [pderiv_X_of_ne hij]
  · simp

theorem pderiv_quartic (j : Fin 5) :
    (pderiv j) quartic =
      ∑ k : Fin 3, 4 * (quadric k * C (realCoefficients k j : ℂ) * X j) := by
  unfold quartic
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [pderiv_pow, Nat.reduceSub, pow_one, pderiv_quadric, Nat.cast_ofNat]
  ring

theorem eval_pderiv_quartic (x : Coordinates) (j : Fin 5) :
    eval x (pderiv j quartic) =
      4 * x j * ∑ k : Fin 3, quadricValue x k * (realCoefficients k j : ℂ) := by
  simp only [pderiv_quartic, map_sum, map_mul, map_ofNat, eval_quadric, eval_C, eval_X,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The gradient vanishes exactly on the common zero set of the quadrics.
When the gradient is zero, the squared Hermitian norm of the vector of
quadric values is zero by conjugating the real coefficient equations. -/
theorem singularCone_quartic (x : Coordinates) :
    x ∈ singularCone quartic ↔ ∀ k : Fin 3, quadricValue x k = 0 := by
  constructor
  · intro hx
    have hgrad (j : Fin 5) :
        x j = 0 ∨ ∑ k : Fin 3, quadricValue x k * (realCoefficients k j : ℂ) = 0 := by
      have hj := hx.2 j
      rw [eval_pderiv_quartic, mul_assoc, mul_eq_zero] at hj
      exact mul_eq_zero.mp (hj.resolve_left (by norm_num))
    have hnorm : (∑ k : Fin 3, (Complex.normSq (quadricValue x k) : ℂ)) = 0 := by
      calc
        _ = ∑ k : Fin 3, quadricValue x k * conj (quadricValue x k) := by
          simp only [Complex.mul_conj]
        _ = ∑ j : Fin 5, (∑ k : Fin 3, quadricValue x k * (realCoefficients k j : ℂ)) *
            conj (x j ^ 2) := by
          simp_rw [show ∀ k : Fin 3,
              conj (quadricValue x k) =
                ∑ i : Fin 5, (realCoefficients k i : ℂ) * conj (x i ^ 2) by
            intro k
            simp [quadricValue, map_sum, map_mul]]
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
        _ = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          rcases hgrad j with hj | hj
          · simp [hj]
          · simp [hj]
    have hnorm' : ∑ k : Fin 3, Complex.normSq (quadricValue x k) = 0 := by
      simpa only [map_sum, Complex.ofReal_re, Complex.zero_re, Complex.coe_reAddGroupHom]
        using congrArg Complex.reAddGroupHom hnorm
    intro k
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Complex.normSq_nonneg (quadricValue x i))).mp hnorm' k (Finset.mem_univ k))
  · intro hx
    refine ⟨?_, ?_⟩
    · simp [quartic, map_sum, hx]
    · intro j
      simp [eval_pderiv_quartic, hx]


end OMA.S_mo_324627

namespace OMA.S_mo_324627

open MvPolynomial Matrix
open scoped BigOperators

private def intCoefficients : Matrix (Fin 3) (Fin 5) ℤ :=
  ![![-1, -1, 1, 0, 0],
    ![-1, -2, 0, 1, 0],
    ![-1, -3, 0, 0, 1]]

private theorem cast_coefficients (k : Fin 3) (i : Fin 5) :
    (realCoefficients k i : ℂ) = (intCoefficients k i : ℂ) := by
  fin_cases k <;> fin_cases i <;> norm_num [realCoefficients, intCoefficients]

private def minor (f : Fin 3 → Fin 5) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun k i => (realCoefficients k (f i) : ℂ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem int_minor_det_ne :
    ∀ f : Fin 3 → Fin 5, StrictMono f →
      (intCoefficients.submatrix id f).det ≠ 0 := by
  decide

private theorem minor_det_ne (f : Fin 3 → Fin 5) (hf : StrictMono f) :
    (minor f).det ≠ 0 := by
  have he : minor f = (Int.castRingHom ℂ).mapMatrix (intCoefficients.submatrix id f) := by
    ext k i
    exact cast_coefficients k (f i)
  rw [he, ← RingHom.map_det]
  change ((intCoefficients.submatrix id f).det : ℂ) ≠ 0
  exact_mod_cast int_minor_det_ne f hf

/-- Every nonzero common zero of the quadrics has at least three nonzero
coordinates, because the matrix on any three columns is nonsingular. -/
private theorem three_le_support (x : Coordinates)
    (hx : ∀ k, quadricValue x k = 0) (hn : x ≠ 0) :
    3 ≤ (Finset.univ.filter fun i => x i ≠ 0).card := by
  classical
  let s : Finset (Fin 5) := Finset.univ.filter fun i => x i ≠ 0
  change 3 ≤ s.card
  by_contra! hs
  obtain ⟨t, hst, _, ht⟩ :=
    Finset.exists_subsuperset_card_eq (t := Finset.univ) (n := 3)
      (Finset.subset_univ s) (by omega) (by simp)
  let f := t.orderEmbOfFin ht
  have hcollect (k : Fin 3) :
      ∑ i : Fin 3, (realCoefficients k (f i) : ℂ) * x (f i) ^ 2 = quadricValue x k := by
    calc
      _ = ∑ i ∈ t, (realCoefficients k i : ℂ) * x i ^ 2 := by
        rw [← Finset.map_orderEmbOfFin_univ t ht, Finset.sum_map]
        rfl
      _ = _ := by
        unfold quadricValue
        apply Finset.sum_subset (Finset.subset_univ t)
        intro i _ hi
        have hxi : x i = 0 := by
          by_contra hz
          exact hi (hst (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hz⟩))
        simp [hxi]
  let y : Fin 3 → ℂ := fun i => x (f i) ^ 2
  have hzero : (minor f) *ᵥ y = 0 := funext fun k => (hcollect k).trans (hx k)
  have hy := Matrix.eq_zero_of_mulVec_eq_zero (minor_det_ne f f.strictMono) hzero
  apply hn
  funext i
  by_cases hi : x i = 0
  · exact hi
  · have hit : i ∈ t := hst (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    have hir : i ∈ Set.range f := by
      rwa [Finset.range_orderEmbOfFin]
    obtain ⟨j, rfl⟩ := hir
    have hsq : x (f j) ^ 2 = 0 := congrFun hy j
    exact (pow_ne_zero 2 hi hsq).elim

private def weightedColumns (x : Coordinates) : Matrix (Fin 3) (Fin 5) ℂ :=
  fun k j => (realCoefficients k j : ℂ) * x j

private theorem hessian_eq_scaled_product {x : Coordinates}
    (hx : ∀ k, quadricValue x k = 0) :
    hessianAt quartic x = (8 : ℂ) • ((weightedColumns x)ᵀ * weightedColumns x) := by
  ext i j
  have hterm (k : Fin 3) :
      eval x (pderiv i (4 * (quadric k * C (realCoefficients k j : ℂ) * X j))) =
        8 * (weightedColumns x k i * weightedColumns x k j) := by
    rw [show 4 * (quadric k * C (realCoefficients k j : ℂ) * X j) =
      C (4 * (realCoefficients k j : ℂ)) * (quadric k * X j) by
        rw [map_mul, map_ofNat]
        ring]
    simp [pderiv_quadric, hx, weightedColumns]
    ring
  simp only [hessianAt, Matrix.of_apply, pderiv_quartic, map_sum,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
    Finset.mul_sum, hterm]

/-- The transverse rank condition at every nonzero point of the
singular cone in the merged statement. -/
theorem quartic_hessian_rank {x : Coordinates}
    (hx : x ∈ singularCone quartic) (hn : x ≠ 0) :
    (hessianAt quartic x).rank = 3 := by
  classical
  have hx' := (singularCone_quartic x).mp hx
  let D := weightedColumns x
  have he : hessianAt quartic x = ((8 : ℂ) • Dᵀ) * D := by
    rw [Matrix.smul_mul]
    exact hessian_eq_scaled_product hx'
  apply le_antisymm
  · rw [he]
    exact (Matrix.rank_mul_le_right _ _).trans (by
      simpa using D.rank_le_card_height)
  · obtain ⟨t, htS, ht⟩ := Finset.exists_subset_card_eq (three_le_support x hx' hn)
    let f := t.orderEmbOfFin ht
    have hf (i : Fin 3) : x (f i) ≠ 0 :=
      (Finset.mem_filter.mp (htS (t.orderEmbOfFin_mem ht i))).2
    let B := D.submatrix id f
    have hb : B = minor f * Matrix.diagonal (x ∘ f) := by
      ext k i
      simp [B, D, minor, weightedColumns]
    have hbd : B.det ≠ 0 := by
      rw [hb, Matrix.det_mul, Matrix.det_diagonal]
      exact mul_ne_zero (minor_det_ne f f.strictMono)
        (Finset.prod_ne_zero_iff.mpr fun i _ => hf i)
    have hsub : (hessianAt quartic x).submatrix f f = ((8 : ℂ) • Bᵀ) * B := by
      rw [he]
      ext i j
      simp [B, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    have hd : ((hessianAt quartic x).submatrix f f).det ≠ 0 := by
      rw [hsub, Matrix.det_mul, Matrix.det_smul, Matrix.det_transpose]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hbd) hbd
    have hr : ((hessianAt quartic x).submatrix f f).rank = 3 := by
      simpa using Matrix.rank_of_det_ne_zero hd
    rw [← hr]
    exact Matrix.rank_submatrix_le _ _ _


end OMA.S_mo_324627

namespace OMA.S_mo_324627

open MvPolynomial

/-- Set the first k variables to zero. Taking kernels gives a chain of
prime ideals ending at the ideal that vanishes at the origin. -/
private noncomputable def dropVariables (k : ℕ) : Forms →ₐ[ℂ] Forms :=
  aeval fun i => if i.val < k then 0 else X i

private noncomputable def dropped (k : ℕ) : Ideal Forms :=
  RingHom.ker (dropVariables k).toRingHom

private instance (k : ℕ) : (dropped k).IsPrime := RingHom.ker_isPrime _

private theorem drop_apply_X (k : ℕ) (i : Fin 5) :
    dropVariables k (X i) = if i.val < k then 0 else X i := by
  simp [dropVariables]

private theorem dropped_mono {k l : ℕ} (h : k ≤ l) : dropped k ≤ dropped l := by
  have hcomp : (dropVariables l).comp (dropVariables k) = dropVariables l := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : i.val < k
    · rw [AlgHom.comp_apply, drop_apply_X, if_pos hi, map_zero,
        drop_apply_X, if_pos (hi.trans_le h)]
    · rw [AlgHom.comp_apply, drop_apply_X, if_neg hi]
  intro F hF
  change dropVariables k F = 0 at hF
  change dropVariables l F = 0
  rw [← hcomp, AlgHom.comp_apply, hF, map_zero]

private theorem dropped_lt_succ {k : ℕ} (hk : k < 5) : dropped k < dropped (k + 1) := by
  let i : Fin 5 := ⟨k, hk⟩
  refine lt_of_le_of_ne (dropped_mono (Nat.le_succ k)) ?_
  intro heq
  have hm : (X i : Forms) ∈ dropped (k + 1) := by
    change dropVariables (k + 1) (X i) = 0
    rw [drop_apply_X, if_pos (Nat.lt_succ_self k)]
  rw [← heq] at hm
  change dropVariables k (X i) = 0 at hm
  rw [drop_apply_X, if_neg (Nat.lt_irrefl k)] at hm
  exact X_ne_zero i hm

private noncomputable def originIdeal : Ideal Forms :=
  vanishingIdeal ℂ ({0} : Set Coordinates)

private instance : originIdeal.IsPrime := inferInstanceAs
  (MvPolynomial.vanishingIdeal ℂ ({0} : Set Coordinates)).IsPrime

private theorem dropped_le_origin (k : ℕ) : dropped k ≤ originIdeal := by
  let atOrigin : Forms →ₐ[ℂ] ℂ := aeval (0 : Coordinates)
  have hcomp : atOrigin.comp (dropVariables k) = atOrigin := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, drop_apply_X]
    split <;> simp [atOrigin]
  intro F hF
  change dropVariables k F = 0 at hF
  apply (mem_vanishingIdeal_singleton_iff (k := ℂ) (x := (0 : Coordinates)) (p := F)).2
  change atOrigin F = 0
  rw [← hcomp, AlgHom.comp_apply, hF, map_zero]

private theorem origin_height : 3 ≤ originIdeal.height := by
  have h1 : (1 : ℕ∞) ≤ (dropped 1).height := by
    simpa using (add_le_add_left (zero_le : (0 : ℕ∞) ≤ (dropped 0).height) 1).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime (dropped_lt_succ (k := 0) (by decide)))
  have h2 : (2 : ℕ∞) ≤ (dropped 2).height := by
    change (1 : ℕ∞) + 1 ≤ _
    exact (add_le_add_left h1 1).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime (dropped_lt_succ (k := 1) (by decide)))
  have h3 : (3 : ℕ∞) ≤ (dropped 3).height := by
    change (2 : ℕ∞) + 1 ≤ _
    exact (add_le_add_left h2 1).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime (dropped_lt_succ (k := 2) (by decide)))
  exact h3.trans (Ideal.height_mono (dropped_le_origin 3))

/-- If two polynomials vanish at the origin in five complex dimensions,
their common locus contains another point, by Krull's height theorem. -/
theorem exists_common_zero_ne_zero (P Q : Forms)
    (hP : aeval (0 : Coordinates) P = 0) (hQ : aeval (0 : Coordinates) Q = 0) :
    ∃ x : Coordinates, x ≠ 0 ∧ aeval x P = 0 ∧ aeval x Q = 0 := by
  classical
  by_contra hn
  let s : Finset Forms := {P, Q}
  let I := Ideal.span (s : Set Forms)
  have hzero : zeroLocus ℂ I = ({0} : Set Coordinates) := by
    rw [show I = Ideal.span ({P, Q} : Set Forms) by simp [I, s], zeroLocus_span]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_contra hne
      exact hn ⟨x, hne, hx P (Or.inl rfl), hx Q (Or.inr rfl)⟩
    · rintro rfl p (rfl | rfl)
      · exact hP
      · exact hQ
  have hrad : I.radical = originIdeal := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I, hzero]
    rfl
  have hminimal : originIdeal ∈ I.minimalPrimes := by
    refine ⟨⟨inferInstance, Ideal.le_radical.trans_eq hrad⟩, ?_⟩
    intro J hJ _
    rw [← hrad]
    exact hJ.1.radical_le_iff.mpr hJ.2
  have hc := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hminimal
  have hcard : s.card ≤ 2 := by
    dsimp [s]
    calc
      ({P, Q} : Finset Forms).card ≤ ({Q} : Finset Forms).card + 1 :=
        Finset.card_insert_le _ _
      _ = _ := by simp
  have ht : originIdeal.height ≤ (2 : ℕ∞) := hc.trans (by exact_mod_cast hcard)
  exact (by decide : ¬ (3 : ℕ∞) ≤ 2) (origin_height.trans ht)


end OMA.S_mo_324627

namespace OMA.S_mo_324627

open MvPolynomial
open scoped BigOperators

private noncomputable def dilation : Forms →ₐ[ℂ] Polynomial Forms :=
  aeval fun i => Polynomial.C (X i) * Polynomial.X

private theorem dilation_quadric (k : Fin 3) :
    dilation (quadric k) = Polynomial.C (quadric k) * Polynomial.X ^ 2 := by
  simp only [quadric, map_sum, map_mul, map_pow, dilation, aeval_C, aeval_X, mul_pow,
    Finset.sum_mul, mul_assoc]
  rfl

private theorem dilation_quartic :
    dilation quartic = Polynomial.C quartic * Polynomial.X ^ 4 := by
  simp only [quartic, map_sum, map_pow, dilation_quadric, mul_pow, ← pow_mul,
    Nat.reduceMul, Finset.sum_mul]

private noncomputable def dilationAt (t : Forms) : Forms →ₐ[ℂ] Forms :=
  ((Polynomial.aeval t).restrictScalars ℂ).comp dilation

private theorem dilation_eval_one (P : Forms) : (dilation P).eval 1 = P := by
  change dilationAt 1 P = P
  have h : dilationAt 1 = AlgHom.id ℂ Forms := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [dilationAt, dilation]
  exact DFunLike.congr_fun h P

private theorem dilation_eval_zero (P : Forms) :
    (dilation P).eval 0 = C (aeval (0 : Coordinates) P) := by
  change dilationAt 0 P = ((Algebra.ofId ℂ Forms).comp (aeval (0 : Coordinates))) P
  have h : dilationAt 0 = (Algebra.ofId ℂ Forms).comp (aeval (0 : Coordinates)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [dilationAt, dilation]
  exact DFunLike.congr_fun h P

private theorem quartic_ne_zero : quartic ≠ 0 := by
  intro hz
  let x : Coordinates := fun i => if i = 2 then 1 else 0
  have hv (k : Fin 3) : quadricValue x k = if k = 0 then 1 else 0 := by
    unfold quadricValue
    rw [Finset.sum_eq_single (2 : Fin 5)]
    · have hcol : realCoefficients k 2 = if k = 0 then 1 else 0 := by
        fin_cases k <;> rfl
      simp only [x, if_pos rfl, one_pow, mul_one, hcol]
      split <;> simp
    · intro i _ hi
      simp [x, hi]
    · simp
  have he : eval x quartic = 1 := by
    simp only [quartic, map_sum, map_pow, eval_quadric, hv]
    rw [Finset.sum_eq_single (0 : Fin 3)]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  simp [hz] at he

private theorem quartic_not_isUnit : ¬ IsUnit quartic := by
  intro hu
  have hh := hu.map (eval (0 : Coordinates))
  have hz : eval (0 : Coordinates) quartic = 0 := by
    simp only [quartic, map_sum, map_pow, eval_quadric, quadricValue,
      Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero]
  rw [hz] at hh
  exact not_isUnit_zero hh

private theorem eval_origin_eq_zero_of_nonunit_factor {P Q : Forms}
    (he : P * Q = quartic) (hunit : ¬ IsUnit P) : aeval (0 : Coordinates) P = 0 := by
  have hP : P ≠ 0 := by
    intro h
    exact quartic_ne_zero (by simpa [h] using he.symm)
  have hQ : Q ≠ 0 := by
    intro h
    exact quartic_ne_zero (by simpa [h] using he.symm)
  have hsP : dilation P ≠ 0 := by
    intro h
    exact hP (by simpa [h] using (dilation_eval_one P).symm)
  have hsQ : dilation Q ≠ 0 := by
    intro h
    exact hQ (by simpa [h] using (dilation_eval_one Q).symm)
  have hm : dilation P * dilation Q = Polynomial.C quartic * Polynomial.X ^ 4 := by
    rw [← map_mul, he, dilation_quartic]
  have hdeg := congrArg Polynomial.natDegree hm
  rw [Polynomial.natDegree_mul hsP hsQ, Polynomial.natDegree_C_mul_X_pow _ _ quartic_ne_zero] at hdeg
  have htrail := congrArg Polynomial.natTrailingDegree hm
  rw [Polynomial.natTrailingDegree_mul hsP hsQ,
    Polynomial.natTrailingDegree_mul_X_pow (Polynomial.C_ne_zero.mpr quartic_ne_zero),
    Polynomial.natTrailingDegree_C, zero_add] at htrail
  have hp := (dilation P).natTrailingDegree_le_natDegree
  have hq := (dilation Q).natTrailingDegree_le_natDegree
  by_contra hn
  have hcoeff : (dilation P).coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, dilation_eval_zero]
    exact MvPolynomial.C_ne_zero.mpr hn
  have htP : (dilation P).natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hcoeff)
  have hdP : (dilation P).natDegree = 0 := by omega
  have hv : (dilation P).eval 1 = (dilation P).eval 0 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdP]
    simp
  rw [dilation_eval_one, dilation_eval_zero] at hv
  exact hunit (hv ▸ (isUnit_iff_ne_zero.mpr hn).map C)

private theorem hessian_rank_le_two_of_product_zero {P Q : Forms} {x : Coordinates}
    (hP : eval x P = 0) (hQ : eval x Q = 0) :
    (hessianAt (P * Q) x).rank ≤ 2 := by
  let D (R : Forms) (i : Fin 5) := eval x (pderiv i R)
  let A : Matrix (Fin 5) (Fin 2) ℂ :=
    fun i j => if j = 0 then D P i else D Q i
  let B : Matrix (Fin 2) (Fin 5) ℂ :=
    fun i j => if i = 0 then D Q j else D P j
  have he : hessianAt (P * Q) x = A * B := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp [hessianAt, hP, hQ, A, B, D]
    ring
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using A.rank_le_card_width)

theorem quartic_irreducible : Irreducible quartic := by
  refine ⟨quartic_not_isUnit, ?_⟩
  intro P Q he
  by_contra! hn
  have hP := eval_origin_eq_zero_of_nonunit_factor he.symm hn.1
  have hQ := eval_origin_eq_zero_of_nonunit_factor (P := Q) (Q := P)
    ((mul_comm Q P).trans he.symm) hn.2
  obtain ⟨x, hx, hxP, hxQ⟩ := exists_common_zero_ne_zero P Q hP hQ
  change eval x P = 0 at hxP
  change eval x Q = 0 at hxQ
  have hs : x ∈ singularCone quartic := by
    rw [he]
    refine ⟨by simp [hxP], fun j => ?_⟩
    simp [hxP, hxQ]
  have hr := quartic_hessian_rank hs hx
  rw [he] at hr
  have hl := hessian_rank_le_two_of_product_zero hxP hxQ
  omega


end OMA.S_mo_324627

namespace OMA.S_mo_324627

/-- Finding a prime factor with multiplicity one certifies that an element
of a domain remains nonsquare in its fraction field. -/
theorem nonsquare_of_simple_prime_factor {R F : Type*} [CommRing R] [IsDomain R]
    [WfDvdMonoid R] [Field F] [Algebra R F] [IsFractionRing R F]
    {p c u : R} (hp : Prime p) (hfactor : c = p * u) (hcop : ¬ p ∣ u) :
    ¬ IsSquare (algebraMap R F c) := by
  rintro ⟨z, hz⟩
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective R z
  have hy0 : y ≠ 0 := by simpa using hy
  have hyF : algebraMap R F y ≠ 0 := fun h =>
    hy0 ((IsFractionRing.injective R F) (h.trans (map_zero _).symm))
  have hu0 : u ≠ 0 := fun h => hcop (h.symm ▸ dvd_zero p)
  have hc0 : c ≠ 0 := hfactor ▸ mul_ne_zero hp.ne_zero hu0
  have he : c * (y * y) = x * x := by
    apply IsFractionRing.injective R F
    simp only [map_mul]
    rw [div_mul_div_comm] at hz
    exact (eq_div_iff (mul_ne_zero hyF hyF)).mp hz
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_mul] at he
    exact (mul_ne_zero hc0 (mul_ne_zero hy0 hy0)) he
  have hmul {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
      multiplicity p (a * b) = multiplicity p a + multiplicity p b :=
    multiplicity_mul hp (FiniteMultiplicity.of_prime_left hp (mul_ne_zero ha hb))
  have hmc : multiplicity p c = 1 := by
    rw [hfactor, hmul hp.ne_zero hu0, multiplicity_self, multiplicity_eq_zero.mpr hcop, add_zero]
  have hparity := congrArg (multiplicity p) he
  rw [hmul hc0 (mul_ne_zero hy0 hy0), hmul hy0 hy0, hmul hx0 hx0, hmc] at hparity
  omega


end OMA.S_mo_324627

namespace OMA.S_mo_324627

open MvPolynomial
open scoped BigOperators

abbrev BasePlane := MvPolynomial (Fin 2) ℂ

noncomputable def radicand (a : ℂ) : BasePlane :=
  X 0 ^ 2 + C a * X 1 ^ 2

private noncomputable def shear (z : ℂ) : BasePlane →ₐ[ℂ] BasePlane :=
  aeval fun i => if i = 0 then X 0 - C z * X 1 else X 1

private theorem shear_comp_neg (z : ℂ) : (shear z).comp (shear (-z)) = AlgHom.id ℂ BasePlane := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [shear]

private theorem shear_factor_prime (z : ℂ) :
    Prime ((X 0 - C z * X 1) : BasePlane) := by
  let e : BasePlane ≃ₐ[ℂ] BasePlane := AlgEquiv.ofAlgHom (shear z) (shear (-z))
    (shear_comp_neg z) (by simpa using shear_comp_neg (-z))
  have hx : Prime (X (0 : Fin 2) : BasePlane) := X_prime
  have hm : Prime (e (X 0)) := (MulEquiv.prime_iff e).mpr hx
  change Prime (shear z (X 0)) at hm
  rw [shear, aeval_X, if_pos rfl] at hm
  exact hm

/-- The functions x² + a y² for distinct nonzero scalars a give independent
square classes in the field of rational functions in x and y. -/
theorem products_of_distinct_radicands_nonsquare (s : Finset ℂ)
    (hs : s.Nonempty) (hn : 0 ∉ s) :
    ¬ IsSquare (algebraMap BasePlane (FractionRing BasePlane) (∏ a ∈ s, radicand a)) := by
  classical
  obtain ⟨a, ha⟩ := hs
  have ha0 : a ≠ 0 := fun e => hn (e ▸ ha)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-a) (n := 2) (by decide)
  have hz0 : z ≠ 0 := by
    intro h
    exact ha0 (by simpa [h] using hz)
  let p : BasePlane := X 0 - C z * X 1
  let q : BasePlane := X 0 + C z * X 1
  have haFactor : radicand a = p * q := by
    have hza : C (R := ℂ) (σ := Fin 2) z ^ 2 = - C a := by rw [← map_pow, hz, map_neg]
    calc
      radicand a = X 0 ^ 2 - (C z ^ 2) * X 1 ^ 2 := by rw [radicand, hza]; ring
      _ = p * q := by dsimp [p, q]; ring
  let rem := q * ∏ b ∈ s.erase a, radicand b
  have hf : (∏ b ∈ s, radicand b) = p * rem := by
    rw [← Finset.mul_prod_erase s radicand ha, haFactor, mul_assoc]
  let x : Fin 2 → ℂ := fun i => if i = 0 then z else 1
  have hp0 : eval x p = 0 := by simp [p, x]
  have hq0 : eval x q ≠ 0 := by
    simpa [q, x, ← two_mul] using (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hz0)
  have hrem : eval x rem ≠ 0 := by
    unfold rem
    rw [map_mul, map_prod]
    apply mul_ne_zero hq0
    apply Finset.prod_ne_zero_iff.mpr
    intro b hb
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    simpa [radicand, x, hz, add_comm b (-a), sub_eq_add_neg] using sub_ne_zero.mpr hba
  refine nonsquare_of_simple_prime_factor (shear_factor_prime z) hf ?_
  rintro ⟨u, hu⟩
  apply hrem
  rw [hu, map_mul, hp0, zero_mul]


end OMA.S_mo_324627

namespace OMA.S_mo_324627

/-- In a quadratic algebra with square-root parameter a, an element of the
base field is a square exactly when its original square class is trivial
or is the class used in the adjunction. -/
theorem isSquare_quadratic_scalar {K : Type*} [Field K] [CharZero K] {a c : K}
    (ha : a ≠ 0) :
    IsSquare (algebraMap K (QuadraticAlgebra K a 0) c) ↔
      IsSquare c ∨ IsSquare (c * a) := by
  constructor
  · rintro ⟨z,hz⟩
    have hre : c = z.re * z.re + a * (z.im * z.im) := by
      simpa [mul_assoc] using congrArg QuadraticAlgebra.re hz
    have him : 2 * z.re * z.im = 0 := by
      have h : 0 = z.re * z.im + z.im * z.re := by
        simpa using congrArg QuadraticAlgebra.im hz
      linear_combination -h
    have hprod : z.re * z.im = 0 := by
      rw [mul_assoc] at him
      exact (mul_eq_zero.mp him).resolve_left (by norm_num)
    rcases mul_eq_zero.mp hprod with h | h
    · right
      refine ⟨a * z.im, ?_⟩
      rw [hre, h]
      ring
    · left
      exact ⟨z.re, by simpa [h] using hre⟩
  · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
    · refine ⟨algebraMap K (QuadraticAlgebra K a 0) t, ?_⟩
      rw [← map_mul, ← ht]
    · refine ⟨⟨0,t/a⟩, ?_⟩
      ext
      · have hh : c = t * t / a := (eq_div_iff ha).mpr ht
        simp [hh]
        field_simp
      · simp


end OMA.S_mo_324627

namespace OMA.S_mo_324627

open scoped QuadraticAlgebra

/-- Apply a ring homomorphism to both coordinates of a square-root adjunction. -/
def mapQuadraticZero {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R) :
    QuadraticAlgebra R a 0 →+* QuadraticAlgebra S (f a) 0 where
  toFun z := ⟨f z.re, f z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' z w := by ext <;> simp
  map_mul' z w := by ext <;> simp

theorem mapQuadraticZero_injective {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) (a : R) : Function.Injective (mapQuadraticZero f a) := by
  intro z w hw
  exact QuadraticAlgebra.ext (hf (congrArg QuadraticAlgebra.re hw))
    (hf (congrArg QuadraticAlgebra.im hw))

/-- Specialize an adjoined root to a specified square root in the target ring. -/
def evalQuadraticZero {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {a : R}
    (u : S) (hu : u * u = f a) : QuadraticAlgebra R a 0 →+* S where
  toFun z := f z.re + f z.im * u
  map_zero' := by simp
  map_one' := by simp
  map_add' z w := by simp; ring
  map_mul' z w := by simp [← hu]; ring

@[simp] theorem evalQuadraticZero_scalar {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {a : R} (u : S) (hu : u * u = f a) (r : R) :
    evalQuadraticZero f u hu (algebraMap R (QuadraticAlgebra R a 0) r) = f r := by
  change f r + f 0 * u = f r
  simp

@[simp] theorem evalQuadraticZero_root {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {a : R} (u : S) (hu : u * u = f a) :
    evalQuadraticZero f u hu ⟨0, 1⟩ = u := by
  change f 0 + f 1 * u = u
  simp

/-- The two evaluations at opposite nonzero roots determine both coefficients
after specialization. -/
theorem coeffs_zero_of_both_root_evals {R S : Type*} [CommRing R] [CommRing S]
    [IsDomain S] [CharZero S] {f : R →+* S} {a : R} {u : S}
    (hu : u * u = f a) (hn : u ≠ 0)
    {z : QuadraticAlgebra R a 0} (hp : evalQuadraticZero f u hu z = 0)
    (hm : evalQuadraticZero f (-u) (by rw [neg_mul_neg, hu]) z = 0) :
    f z.re = 0 ∧ f z.im = 0 := by
  change f z.re + f z.im * u = 0 at hp
  change f z.re + f z.im * (-u) = 0 at hm
  have hr : (2 : S) * f z.re = 0 := by linear_combination hp + hm
  have hc := (mul_eq_zero.mp hr).resolve_left (by norm_num)
  rw [hc, zero_add] at hp
  exact ⟨hc, (mul_eq_zero.mp hp).resolve_right hn⟩


end OMA.S_mo_324627

namespace OMA.S_mo_324627

open scoped QuadraticAlgebra

abbrev Quad1 {R : Type*} [CommRing R] (a : R) := QuadraticAlgebra R a 0

noncomputable abbrev Quad2 {R : Type*} [CommRing R] (a b : R) :=
  QuadraticAlgebra (Quad1 a) (algebraMap R (Quad1 a) b) 0

noncomputable abbrev Quad3 {R : Type*} [CommRing R] (a b c : R) :=
  QuadraticAlgebra (Quad2 a b) (algebraMap (Quad1 a) (Quad2 a b)
    (algebraMap R (Quad1 a) c)) 0

@[simp] private theorem mapQuad1_scalar {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a x : R) :
    mapQuadraticZero f a (algebraMap R (Quad1 a) x) =
      algebraMap S (Quad1 (f a)) (f x) := by
  ext <;> simp [mapQuadraticZero]

private theorem domainQuad2_map {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : Function.Injective f) (a b : R) :
    ∃ g : Quad2 a b →+* Quad2 (f a) (f b),
      Function.Injective g ∧
      ∀ x : Quad1 a, g (algebraMap (Quad1 a) (Quad2 a b) x) =
        algebraMap (Quad1 (f a)) (Quad2 (f a) (f b)) (mapQuadraticZero f a x) := by
  let g := mapQuadraticZero f a
  let B := algebraMap R (Quad1 a) b
  have hb : g B = algebraMap S (Quad1 (f a)) (f b) := mapQuad1_scalar f a b
  have extend (b' : Quad1 (f a)) (h : g B = b') :
      ∃ F : Quad1 B →+* Quad1 b',
        Function.Injective F ∧ ∀ x : Quad1 a,
          F (algebraMap (Quad1 a) (Quad1 B) x) =
            algebraMap (Quad1 (f a)) (Quad1 b') (g x) := by
    subst b'
    exact ⟨mapQuadraticZero g B,
      mapQuadraticZero_injective (mapQuadraticZero_injective hf a) B,
      mapQuad1_scalar g B⟩
  exact extend _ hb

private theorem domainQuad3_map {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : Function.Injective f) (a b c : R) :
    ∃ g : Quad3 a b c →+* Quad3 (f a) (f b) (f c), Function.Injective g := by
  obtain ⟨g,hg,hbase⟩ := domainQuad2_map hf a b
  let C := algebraMap (Quad1 a) (Quad2 a b) (algebraMap R (Quad1 a) c)
  have hc : g C = algebraMap (Quad1 (f a)) (Quad2 (f a) (f b))
      (algebraMap S (Quad1 (f a)) (f c)) := by
    rw [show C = _ from rfl, hbase, mapQuad1_scalar]
  have extend (c' : Quad2 (f a) (f b)) (h : g C = c') :
      ∃ F : Quad1 C →+* Quad1 c', Function.Injective F := by
    subst c'
    exact ⟨mapQuadraticZero g C, mapQuadraticZero_injective hg C⟩
  exact extend _ hc

private theorem quadFieldCondition {K : Type*} [Field K] {a : K}
    (ha : ¬ IsSquare a) : Fact (∀ r : K, r ^ 2 ≠ a + 0 * r) :=
  ⟨fun r h => ha ⟨r, by simpa [pow_two] using h.symm⟩⟩

private theorem not_zero_of_nonsquare {K : Type*} [Field K] {a : K}
    (ha : ¬ IsSquare a) : a ≠ 0 := fun h => ha ⟨0, by simp [h]⟩

private noncomputable abbrev tripleField {K : Type*} [Field K] [CharZero K] {a b c : K}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hc : ¬ IsSquare c)
    (hab : ¬ IsSquare (a*b)) (hac : ¬ IsSquare (a*c)) (hbc : ¬ IsSquare (b*c))
    (habc : ¬ IsSquare (a*b*c)) : Field (Quad3 a b c) := by
  letI := quadFieldCondition ha
  let b1 := algebraMap K (Quad1 a) b
  let c1 := algebraMap K (Quad1 a) c
  have hs1 {x : K} (hx : ¬ IsSquare x) (hxa : ¬ IsSquare (x*a)) :
      ¬ IsSquare (algebraMap K (Quad1 a) x) := by
    intro h
    exact ((isSquare_quadratic_scalar (not_zero_of_nonsquare ha)).mp h).elim hx hxa
  have hb1 : ¬ IsSquare b1 := hs1 hb (by simpa [mul_comm] using hab)
  letI := quadFieldCondition hb1
  have hc2 : ¬ IsSquare (algebraMap (Quad1 a) (Quad2 a b) c1) := by
    intro h
    rcases (isSquare_quadratic_scalar (not_zero_of_nonsquare hb1)).mp h with hC | hCB
    · exact hs1 hc (by simpa [mul_comm] using hac) hC
    · change IsSquare ((algebraMap K (Quad1 a) c) * (algebraMap K (Quad1 a) b)) at hCB
      rw [← map_mul] at hCB
      exact hs1 (by simpa [mul_comm] using hbc) (by simpa [mul_comm,mul_left_comm,mul_assoc] using habc) hCB
  letI := quadFieldCondition hc2
  infer_instance

noncomputable abbrev CurveModel := Quad3 (radicand 1) (radicand 2) (radicand 3)

theorem curveModel_isDomain : IsDomain CurveModel := by
  classical
  let K := FractionRing BasePlane
  let f : BasePlane →+* K := algebraMap BasePlane K
  let a := f (radicand 1)
  let b := f (radicand 2)
  let c := f (radicand 3)
  have h (s : Finset ℂ) (hs : s.Nonempty) (hn : 0 ∉ s) :
      ¬ IsSquare (f (∏ v ∈ s, radicand v)) :=
    products_of_distinct_radicands_nonsquare s hs hn
  have ha : ¬ IsSquare a := by simpa [a] using h {1} (by simp) (by norm_num)
  have hb : ¬ IsSquare b := by simpa [b] using h {2} (by simp) (by norm_num)
  have hc : ¬ IsSquare c := by simpa [c] using h {3} (by simp) (by norm_num)
  have hab : ¬ IsSquare (a*b) := by
    simpa [a,b,Finset.prod_insert,map_mul,show (1 : ℂ) ≠ 2 by norm_num] using
      h {1,2} (by simp) (by norm_num)
  have hac : ¬ IsSquare (a*c) := by
    simpa [a,c,Finset.prod_insert,map_mul,show (1 : ℂ) ≠ 3 by norm_num] using
      h {1,3} (by simp) (by norm_num)
  have hbc : ¬ IsSquare (b*c) := by
    simpa [b,c,Finset.prod_insert,map_mul,show (2 : ℂ) ≠ 3 by norm_num] using
      h {2,3} (by simp) (by norm_num)
  have habc : ¬ IsSquare (a*b*c) := by
    simpa [a,b,c,Finset.prod_insert,map_mul,mul_assoc,show (1 : ℂ) ≠ 2 by norm_num,
      show (1 : ℂ) ≠ 3 by norm_num,show (2 : ℂ) ≠ 3 by norm_num] using
      h {1,2,3} (by simp) (by norm_num)
  letI : Field (Quad3 a b c) := tripleField ha hb hc hab hac hbc habc
  obtain ⟨g,hg⟩ := domainQuad3_map (IsFractionRing.injective BasePlane K)
    (radicand 1) (radicand 2) (radicand 3)
  exact hg.isDomain g


end OMA.S_mo_324627

namespace OMA.S_mo_324627

open MvPolynomial
open scoped BigOperators

/-- First and second coordinates of a point in ambient five-space. -/
def basePoint (x : Coordinates) : Fin 2 → ℂ :=
  fun i => x (Fin.castLE (by decide : 2 ≤ 5) i)

theorem eval_radicand (x : Coordinates) (a : ℂ) :
    eval (basePoint x) (radicand a) = x 0 ^ 2 + a * x 1 ^ 2 := by
  simp [radicand, basePoint, show Fin.castLE (by decide : 2 ≤ 5) (0 : Fin 2) = 0 by decide,
    show Fin.castLE (by decide : 2 ≤ 5) (1 : Fin 2) = 1 by decide]

def rootIndex (i : Fin 3) : Fin 5 := ⟨i.val + 2, by have := i.isLt; omega⟩

private theorem realCoefficients_formula (k : Fin 3) (i : Fin 5) :
    realCoefficients k i =
      -(if i = 0 then 1 else 0) - (if i = 1 then (k.val + 1 : ℝ) else 0) +
        (if i = rootIndex k then 1 else 0) := by
  fin_cases k <;> fin_cases i <;>
    norm_num [realCoefficients, rootIndex, Fin.ext_iff, Fin.val_fin_lt]

private theorem quadricValue_explicit (x : Coordinates) (k : Fin 3) :
    quadricValue x k =
      x (rootIndex k) ^ 2 - (x 0 ^ 2 + (k.val + 1 : ℂ) * x 1 ^ 2) := by
  unfold quadricValue
  simp only [realCoefficients_formula, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg,
    sub_mul, add_mul, neg_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  simp [apply_ite (Complex.ofReal) _ _ _]
  ring

theorem quadric_explicit (k : Fin 3) :
    quadric k = X (rootIndex k) ^ 2 - (X 0 ^ 2 + C (k.val + 1 : ℂ) * X 1 ^ 2) := by
  apply MvPolynomial.funext
  intro x
  simpa only [eval_quadric, map_sub, map_add, map_mul, map_pow, eval_C, eval_X]
    using quadricValue_explicit x k

/-- The singular cone is the cover of the coordinate plane obtained by
adjoining roots of the three distinct radicands. -/
theorem singularCone_as_root_equations (x : Coordinates) :
    x ∈ singularCone quartic ↔
      x 2 ^ 2 = eval (basePoint x) (radicand 1) ∧
      x 3 ^ 2 = eval (basePoint x) (radicand 2) ∧
      x 4 ^ 2 = eval (basePoint x) (radicand 3) := by
  rw [singularCone_quartic]
  simp only [quadricValue_explicit, sub_eq_zero, eval_radicand]
  constructor
  · intro h
    have h1 := h 1
    have h2 := h 2
    norm_num [rootIndex] at h1 h2
    exact ⟨by simpa [rootIndex] using h 0, h1, h2⟩
  · rintro ⟨h0,h1,h2⟩ k
    fin_cases k
    · simpa [rootIndex] using h0
    · norm_num [rootIndex]
      exact h1
    · norm_num [rootIndex]
      exact h2


end OMA.S_mo_324627

namespace OMA.S_mo_324627

open MvPolynomial

noncomputable def curveIdeal : Ideal Forms := Ideal.span (Set.range quadric)

theorem zeroLocus_curveIdeal : zeroLocus ℂ curveIdeal = singularCone quartic := by
  rw [curveIdeal, zeroLocus_span]
  ext x
  rw [singularCone_quartic]
  simp only [Set.mem_ofPred_eq, Set.forall_mem_range, aeval_eq_eval, eval_quadric]

theorem evaluationOn_apply (S : Set Coordinates) (P : Forms) (x : S) :
    evaluationOn S P x = aeval x.val P := by
  exact comp_aeval_apply (fun i (y : S) => y.val i) (Pi.evalAlgHom ℂ (fun _ : S => ℂ) x) P

/-- It suffices to prove that the ideal generated by the quadrics is prime
to obtain precisely the primality clause of the registered theorem. -/
theorem ker_evaluationOn_quartic [curveIdeal.IsPrime] :
    RingHom.ker (evaluationOn (singularCone quartic)).toRingHom = curveIdeal := by
  calc
    _ = vanishingIdeal ℂ (singularCone quartic) := by
      ext P
      rw [RingHom.mem_ker, mem_vanishingIdeal_iff]
      constructor
      · intro h x hx
        rw [← evaluationOn_apply _ P ⟨x, hx⟩]
        exact congrFun h ⟨x, hx⟩
      · intro h
        funext x
        change evaluationOn (singularCone quartic) P x = 0
        exact (evaluationOn_apply _ P x).trans (h x.val x.prop)
    _ = curveIdeal := by
      rw [← zeroLocus_curveIdeal, IsPrime.vanishingIdeal_zeroLocus]


end OMA.S_mo_324627

namespace OMA.S_mo_324627

open MvPolynomial
open scoped QuadraticAlgebra

noncomputable abbrev FirstRoot := Quad1 (radicand 1)
noncomputable abbrev SecondRoot := Quad2 (radicand 1) (radicand 2)
noncomputable abbrev ConeQuotient := Forms ⧸ curveIdeal

noncomputable def intoFirst : BasePlane →+* FirstRoot := algebraMap _ _
noncomputable def intoSecond : FirstRoot →+* SecondRoot := algebraMap _ _
noncomputable def intoThird : SecondRoot →+* CurveModel := algebraMap _ _

noncomputable def inModel (p : BasePlane) : CurveModel :=
  intoThird (intoSecond (intoFirst p))

noncomputable def firstGenerator : FirstRoot := ⟨0, 1⟩
noncomputable def secondGenerator : SecondRoot := ⟨0, 1⟩
noncomputable def thirdGenerator : CurveModel := ⟨0, 1⟩

private theorem generator_sq {R : Type*} [CommRing R] (a : R) :
    (⟨0, 1⟩ : Quad1 a) ^ 2 = algebraMap R (Quad1 a) a := by
  rw [pow_two]
  ext <;> simp

@[simp] theorem firstGenerator_sq : firstGenerator ^ 2 = intoFirst (radicand 1) :=
  generator_sq _
@[simp] theorem secondGenerator_sq :
    secondGenerator ^ 2 = intoSecond (intoFirst (radicand 2)) := generator_sq _
@[simp] theorem thirdGenerator_sq :
    thirdGenerator ^ 2 = inModel (radicand 3) := generator_sq _

noncomputable def modelCoordinates : Fin 5 → CurveModel :=
  ![inModel (X 0), inModel (X 1), intoThird (intoSecond firstGenerator),
    intoThird secondGenerator, thirdGenerator]

noncomputable def formsInModel : Forms →+* CurveModel :=
  eval₂Hom (intoThird.comp (intoSecond.comp (intoFirst.comp C))) modelCoordinates

@[simp] theorem formsInModel_X (i : Fin 5) : formsInModel (X i) = modelCoordinates i :=
  eval₂Hom_X' _ _ _

@[simp] theorem formsInModel_C (c : ℂ) : formsInModel (C c) = inModel (C c) :=
  eval₂Hom_C _ _ _

theorem modelCoordinates_base (i : Fin 2) :
    modelCoordinates (Fin.castLE (by decide : 2 ≤ 5) i) = inModel (X i) := by
  fin_cases i <;> rfl

private theorem inModel_radicand (c : ℂ) :
    inModel (radicand c) = inModel (X 0) ^ 2 + inModel (C c) * inModel (X 1) ^ 2 := by
  simp [inModel, radicand]

set_option maxHeartbeats 1000000 in
private theorem modelCoordinates_root_sq (k : Fin 3) :
    modelCoordinates (rootIndex k) ^ 2 = inModel (radicand (k.val + 1 : ℂ)) := by
  fin_cases k
  · change (intoThird (intoSecond firstGenerator)) ^ 2 = inModel (radicand (↑(0 : ℕ) + 1))
    rw [← map_pow, ← map_pow, firstGenerator_sq]
    simp [inModel]
  · change (intoThird secondGenerator) ^ 2 = inModel (radicand (↑(1 : ℕ) + 1))
    rw [← map_pow, secondGenerator_sq]
    norm_num [inModel]
  · change thirdGenerator ^ 2 = inModel (radicand (↑(2 : ℕ) + 1))
    rw [thirdGenerator_sq]
    norm_num

theorem formsInModel_quadric (k : Fin 3) : formsInModel (quadric k) = 0 := by
  rw [quadric_explicit]
  simp only [map_sub, map_add, map_mul, map_pow, formsInModel_X, formsInModel_C,
    sub_eq_zero, modelCoordinates_root_sq, inModel_radicand,
    show modelCoordinates 0 = inModel (X 0) from rfl,
    show modelCoordinates 1 = inModel (X 1) from rfl]
  simp only [inModel, map_add]

theorem curveIdeal_le_ker : curveIdeal ≤ RingHom.ker formsInModel := by
  rw [curveIdeal, Ideal.span_le]
  rintro _ ⟨k, rfl⟩
  exact formsInModel_quadric k

noncomputable def quotientToModel : ConeQuotient →+* CurveModel :=
  Ideal.Quotient.lift curveIdeal formsInModel (fun _ h => curveIdeal_le_ker h)

noncomputable def quotientCoordinates (i : Fin 5) : ConeQuotient :=
  Ideal.Quotient.mk curveIdeal (X i)

noncomputable def baseToQuotient : BasePlane →+* ConeQuotient :=
  eval₂Hom ((Ideal.Quotient.mk curveIdeal).comp C)
    (fun i => quotientCoordinates (Fin.castLE (by decide : 2 ≤ 5) i))

private theorem quotientRoot_sq (k : Fin 3) :
    quotientCoordinates (rootIndex k) ^ 2 =
      baseToQuotient (radicand (k.val + 1 : ℂ)) := by
  have hk : Ideal.Quotient.mk curveIdeal (quadric k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self k))
  rw [quadric_explicit, map_sub, map_add, map_mul, map_pow, map_pow, map_pow, sub_eq_zero] at hk
  simpa [baseToQuotient, quotientCoordinates, radicand, eval₂Hom_X', eval₂Hom_C,
    show Fin.castLE (by decide : 2 ≤ 5) (0 : Fin 2) = 0 by decide,
    show Fin.castLE (by decide : 2 ≤ 5) (1 : Fin 2) = 1 by decide] using hk

noncomputable def firstToQuotient : FirstRoot →+* ConeQuotient :=
  evalQuadraticZero baseToQuotient (quotientCoordinates 2) (by
    simpa [pow_two, rootIndex] using quotientRoot_sq 0)

noncomputable def secondToQuotient : SecondRoot →+* ConeQuotient :=
  evalQuadraticZero firstToQuotient (quotientCoordinates 3) (by
    have h := quotientRoot_sq 1
    norm_num [rootIndex] at h
    simpa [pow_two, intoFirst, firstToQuotient] using h)

noncomputable def modelToQuotient : CurveModel →+* ConeQuotient :=
  evalQuadraticZero secondToQuotient (quotientCoordinates 4) (by
    have h := quotientRoot_sq 2
    norm_num [rootIndex] at h
    simpa [pow_two, intoSecond, intoFirst, firstToQuotient, secondToQuotient] using h)

theorem modelToQuotient_comp_forms :
    modelToQuotient.comp formsInModel = Ideal.Quotient.mk curveIdeal := by
  apply MvPolynomial.ringHom_ext
  · intro z
    simp [modelToQuotient, secondToQuotient, firstToQuotient, baseToQuotient,
      formsInModel, intoThird, intoSecond, intoFirst]
  · intro i
    simp only [RingHom.comp_apply, formsInModel, eval₂Hom_X']
    fin_cases i <;> simp [modelCoordinates, modelToQuotient, secondToQuotient,
      firstToQuotient, intoThird, intoSecond, intoFirst, inModel, firstGenerator,
      secondGenerator, thirdGenerator, baseToQuotient, quotientCoordinates, eval₂Hom_X']

theorem quotientToModel_injective : Function.Injective quotientToModel := by
  apply Function.LeftInverse.injective (g := modelToQuotient)
  intro q
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact DFunLike.congr_fun modelToQuotient_comp_forms p

theorem curveIdeal_isPrime : curveIdeal.IsPrime := by
  haveI : IsDomain CurveModel := curveModel_isDomain
  haveI : IsDomain ConeQuotient := quotientToModel_injective.isDomain quotientToModel
  exact (Ideal.Quotient.isDomain_iff_prime (I := curveIdeal)).mp inferInstance

theorem quartic_kernel_isPrime :
    (RingHom.ker (evaluationOn (singularCone quartic)).toRingHom).IsPrime := by
  haveI : curveIdeal.IsPrime := curveIdeal_isPrime
  rwa [ker_evaluationOn_quartic]


end OMA.S_mo_324627

namespace OMA.S_mo_324627

open scoped BigOperators

/-- Square-free exponents of the three roots in the proposed basis. -/
abbrev SquareFree := Fin 3 → Bool

def rootDegree (e : SquareFree) : ℕ :=
  ∑ i : Fin 3, if e i then 1 else 0

abbrev DegreeIndex (m : ℕ) := Σ e : SquareFree, Fin (m - rootDegree e + 1)

private theorem rootDegree_le (e : SquareFree) : rootDegree e ≤ 3 := by
  have h : ∑ i : Fin 3, (if e i then 1 else 0 : ℕ) ≤ ∑ _ : Fin 3, (1 : ℕ) :=
    Finset.sum_le_sum fun i _ => by split <;> omega
  simpa [rootDegree] using h

private theorem total_rootDegree : ∑ e : SquareFree, rootDegree e = 12 := by decide

/-- A basis with a binary exponent for each root has the Hilbert polynomial
of a degree-eight genus-five curve once m is at least three. -/
theorem card_degree_index (m : ℕ) (hm : 3 ≤ m) :
    Fintype.card (DegreeIndex m) + 5 = 8 * m + 1 := by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h : (∑ e : SquareFree, (m - rootDegree e + 1)) + 12 = 8 * (m + 1) := by
    rw [← total_rootDegree, ← Finset.sum_add_distrib]
    have hterm (e : SquareFree) : m - rootDegree e + 1 + rootDegree e = m + 1 := by
      have hl := rootDegree_le e
      omega
    simp only [hterm]
    simp
  omega


end OMA.S_mo_324627

namespace OMA.S_mo_324627

open MvPolynomial
open scoped BigOperators

def bitExponent (b : Bool) : ℕ := if b then 1 else 0

theorem bitExponent_le_one (b : Bool) : bitExponent b ≤ 1 := by
  cases b <;> decide

theorem rootDegree_le_three (e : SquareFree) : rootDegree e ≤ 3 := by
  have h : ∑ i : Fin 3, bitExponent (e i) ≤ ∑ _ : Fin 3, (1 : ℕ) :=
    Finset.sum_le_sum fun i _ => bitExponent_le_one (e i)
  simpa [rootDegree, bitExponent] using h

noncomputable def planePowers (j k : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 j + Finsupp.single 1 k

@[simp] theorem planePowers_zero (j k : ℕ) : planePowers j k 0 = j := by
  simp [planePowers]

@[simp] theorem planePowers_one (j k : ℕ) : planePowers j k 1 = k := by
  simp [planePowers]

@[simp] theorem planePowers_degree (j k : ℕ) : (planePowers j k).degree = j + k := by
  simp [planePowers]

theorem planePowers_eq (d : Fin 2 →₀ ℕ) : planePowers (d 0) (d 1) = d := by
  ext i
  fin_cases i
  · exact planePowers_zero _ _
  · exact planePowers_one _ _

noncomputable def degreePowers {m : ℕ} (i : DegreeIndex m) : Fin 2 →₀ ℕ :=
  planePowers i.2.val ((m - rootDegree i.1) - i.2.val)

theorem degreePowers_degree {m : ℕ} (i : DegreeIndex m) :
    (degreePowers i).degree = m - rootDegree i.1 := by
  obtain ⟨e,j⟩ := i
  simp only [degreePowers, planePowers_degree]
  have := j.isLt
  omega

theorem degreePowers_inj_with_root {m : ℕ} {i j : DegreeIndex m}
    (he : i.1 = j.1) (hp : degreePowers i = degreePowers j) : i = j := by
  obtain ⟨ei,ji⟩ := i
  obtain ⟨ej,jj⟩ := j
  dsimp at he
  subst ej
  have hj := congrArg (fun d : Fin 2 →₀ ℕ => d 0) hp
  simpa [degreePowers, Fin.ext_iff] using hj

noncomputable def planeInForms : BasePlane →ₐ[ℂ] Forms :=
  rename (Fin.castLE (by decide : 2 ≤ 5))

noncomputable def rootsForm (e : SquareFree) : Forms :=
  ∏ k : Fin 3, (X (rootIndex k)) ^ bitExponent (e k)

noncomputable def withRoots (e : SquareFree) (p : BasePlane) : Forms :=
  planeInForms p * rootsForm e

noncomputable def formBasisTerm {m : ℕ} (i : DegreeIndex m) : Forms :=
  withRoots i.1 (monomial (degreePowers i) 1)

theorem formBasisTerm_scale {m : ℕ} (i : DegreeIndex m) (c : ℂ) :
    withRoots i.1 (monomial (degreePowers i) c) = c • formBasisTerm i := by
  rw [smul_eq_C_mul]
  unfold formBasisTerm withRoots
  rw [← mul_assoc, ← show planeInForms (C c) = C c by simp [planeInForms], ← map_mul,
    C_mul_monomial, mul_one]

theorem rootsForm_homogeneous (e : SquareFree) :
    (rootsForm e).IsHomogeneous (rootDegree e) := by
  unfold rootsForm rootDegree
  exact IsHomogeneous.prod _ _ _ (fun k _ => isHomogeneous_X_pow _ _)

theorem formBasisTerm_homogeneous {m : ℕ} (hm : 3 ≤ m) (i : DegreeIndex m) :
    (formBasisTerm i).IsHomogeneous m := by
  have hp : (monomial (R := ℂ) (degreePowers i) 1).IsHomogeneous (m - rootDegree i.1) :=
    isHomogeneous_monomial 1 (degreePowers_degree i)
  have h := (hp.rename_isHomogeneous (f := Fin.castLE (by decide : 2 ≤ 5))).mul
    (rootsForm_homogeneous i.1)
  rw [Nat.sub_add_cancel ((rootDegree_le_three i.1).trans hm)] at h
  exact h

noncomputable def evalBasis {m : ℕ} (i : DegreeIndex m) : (singularCone quartic) → ℂ :=
  evaluationOn (singularCone quartic) (formBasisTerm i)


end OMA.S_mo_324627

namespace OMA.S_mo_324627

open MvPolynomial
open scoped BigOperators QuadraticAlgebra

private def writeBit {R : Type*} [CommRing R] {a : R} (b : Bool) (p : R) : Quad1 a :=
  if b then ⟨0, p⟩ else ⟨p, 0⟩

private def readBit {R : Type*} [CommRing R] {a : R} (b : Bool) : Quad1 a →+ R where
  toFun z := if b then z.im else z.re
  map_zero' := by cases b <;> simp
  map_add' z w := by cases b <;> simp

private theorem readBit_writeBit {R : Type*} [CommRing R] {a : R} (b c : Bool) (p : R) :
    readBit b (writeBit (a := a) c p) = if b = c then p else 0 := by
  cases b <;> cases c <;> rfl

private theorem writeBit_eq {R : Type*} [CommRing R] {a : R} (b : Bool) (p : R) :
    writeBit b p = algebraMap R (Quad1 a) p * (⟨0, 1⟩ : Quad1 a) ^ bitExponent b := by
  cases b <;> ext <;> simp [writeBit, bitExponent]

private noncomputable def modelTerm (e : SquareFree) (p : BasePlane) : CurveModel :=
  writeBit (e 2) ((writeBit (e 1) (writeBit (e 0) p : FirstRoot)) : SecondRoot)

private noncomputable def modelRead (e : SquareFree) : CurveModel →+ BasePlane :=
  ((readBit (e 0) : FirstRoot →+ BasePlane).comp
    (readBit (e 1) : SecondRoot →+ FirstRoot)).comp
    (readBit (e 2) : CurveModel →+ SecondRoot)

private theorem modelRead_modelTerm (e f : SquareFree) (p : BasePlane) :
    modelRead e (modelTerm f p) = if e = f then p else 0 := by
  have heq : e = f ↔ e 0 = f 0 ∧ e 1 = f 1 ∧ e 2 = f 2 := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨h0,h1,h2⟩
      funext j
      fin_cases j <;> assumption
  by_cases h2 : e 2 = f 2
  · by_cases h1 : e 1 = f 1
    · simp [modelRead, modelTerm, readBit_writeBit, heq, h1,h2]
    · simp [modelRead, modelTerm, readBit_writeBit, heq, h1,h2]
  · simp [modelRead, modelTerm, readBit_writeBit, heq, h2]

private theorem formsInModel_plane (P : BasePlane) :
    formsInModel (planeInForms P) = inModel P := by
  have hcomp : formsInModel.comp planeInForms.toRingHom =
      intoThird.comp (intoSecond.comp intoFirst) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [planeInForms, inModel]
    · intro i
      simp [planeInForms, modelCoordinates_base, inModel]
  exact DFunLike.congr_fun hcomp P

set_option maxHeartbeats 1600000 in
private theorem formsInModel_withRoots (e : SquareFree) (P : BasePlane) :
    formsInModel (withRoots e P) = modelTerm e P := by
  have hpoly : rootsForm e =
      (X 2 : Forms) ^ bitExponent (e 0) * X 3 ^ bitExponent (e 1) *
        X 4 ^ bitExponent (e 2) := by
    simp only [rootsForm, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one,
      show (0 : Fin 2).succ = (1 : Fin 3) by decide,
      show (0 : Fin 1).succ.succ = (2 : Fin 3) by decide,
      show rootIndex (0 : Fin 3) = 2 by decide,
      show rootIndex (1 : Fin 3) = 3 by decide,
      show rootIndex (2 : Fin 3) = 4 by decide, mul_assoc]
  have h2 : modelCoordinates 2 = intoThird (intoSecond firstGenerator) := rfl
  have h3 : modelCoordinates 3 = intoThird secondGenerator := rfl
  have h4 : modelCoordinates 4 = thirdGenerator := rfl
  have hw1 (b : Bool) (p : BasePlane) :
      (writeBit b p : FirstRoot) = intoFirst p * firstGenerator ^ bitExponent b :=
    writeBit_eq b p
  have hw2 (b : Bool) (p : FirstRoot) :
      (writeBit b p : SecondRoot) = intoSecond p * secondGenerator ^ bitExponent b :=
    writeBit_eq b p
  have hw3 (b : Bool) (p : SecondRoot) :
      (writeBit b p : CurveModel) = intoThird p * thirdGenerator ^ bitExponent b :=
    writeBit_eq b p
  rw [withRoots, map_mul, formsInModel_plane, hpoly, modelTerm, hw3, hw2, hw1]
  simp only [map_mul, map_pow, formsInModel_X, h2, h3, h4, inModel, mul_assoc]

theorem evalBasis_linearIndependent (m : ℕ) :
    LinearIndependent ℂ (evalBasis (m := m)) := by
  classical
  haveI : curveIdeal.IsPrime := curveIdeal_isPrime
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let polynomial (j : DegreeIndex m) := withRoots j.1 (monomial (degreePowers j) (c j))
  have hz : (∑ j, polynomial j) ∈
      RingHom.ker (evaluationOn (singularCone quartic)).toRingHom := by
    change evaluationOn (singularCone quartic) (∑ j, polynomial j) = 0
    simpa only [map_sum, polynomial, formBasisTerm_scale, map_smul, evalBasis] using hc
  rw [ker_evaluationOn_quartic] at hz
  have hzModel : formsInModel (∑ j, polynomial j) = 0 := curveIdeal_le_ker hz
  have hzRead := congrArg (modelRead i.1) hzModel
  simp only [map_sum, map_zero, polynomial, formsInModel_withRoots, modelRead_modelTerm] at hzRead
  have hzCoeff := congrArg (coeff (degreePowers i)) hzRead
  simp only [coeff_sum, coeff_zero] at hzCoeff
  rw [Finset.sum_eq_single i] at hzCoeff
  · simpa [coeff_monomial] using hzCoeff
  · intro j _ hj
    by_cases he : i.1 = j.1
    · simp [he, coeff_monomial, show degreePowers j ≠ degreePowers i from
        fun hp => hj (degreePowers_inj_with_root he.symm hp)]
    · simp [he]
  · simp


end OMA.S_mo_324627

namespace OMA.S_mo_324627

open MvPolynomial
open scoped BigOperators

private def reducedBits (d : Fin 5 →₀ ℕ) : SquareFree :=
  fun k => decide (d (rootIndex k) % 2 = 1)

private theorem reducedExponent (d : Fin 5 →₀ ℕ) (k : Fin 3) :
    bitExponent (reducedBits d k) = d (rootIndex k) % 2 := by
  by_cases h : d (rootIndex k) % 2 = 1
  · simp [reducedBits, bitExponent, h]
  · simp only [reducedBits, bitExponent, decide_eq_false h, Bool.false_eq_true, if_false]
    omega

private noncomputable def reducedPlane (d : Fin 5 →₀ ℕ) (c : ℂ) : BasePlane :=
  C c * X 0 ^ d 0 * X 1 ^ d 1 *
    ∏ k : Fin 3, radicand (k.val + 1 : ℂ) ^ (d (rootIndex k) / 2)

private theorem natAdd_eq_rootIndex (k : Fin 3) : Fin.natAdd 2 k = rootIndex k := by
  apply Fin.ext
  change 2 + k.val = k.val + 2
  omega

private theorem degree_five_split (d : Fin 5 →₀ ℕ) :
    d.degree = d 0 + d 1 + ∑ k : Fin 3, d (rootIndex k) := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_add (a := 2) (b := 3), Fin.sum_univ_two]
  simp only [natAdd_eq_rootIndex]
  rfl

private theorem radicand_homogeneous (c : ℂ) : (radicand c).IsHomogeneous 2 :=
  (isHomogeneous_X_pow _ _).add (isHomogeneous_C_mul_X_pow _ _ _)

private theorem reducedPlane_homogeneous (d : Fin 5 →₀ ℕ) (c : ℂ) :
    (reducedPlane d c).IsHomogeneous (d.degree - rootDegree (reducedBits d)) := by
  have hs :
      (∑ k : Fin 3, 2 * (d (rootIndex k) / 2)) + rootDegree (reducedBits d) =
        ∑ k : Fin 3, d (rootIndex k) := by
    change (∑ k : Fin 3, 2 * (d (rootIndex k) / 2)) +
      (∑ k : Fin 3, bitExponent (reducedBits d k)) = _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [reducedExponent]
    omega
  have hprod :
      (∏ k : Fin 3, radicand (k.val + 1 : ℂ) ^ (d (rootIndex k) / 2)).IsHomogeneous
        (∑ k : Fin 3, 2 * (d (rootIndex k) / 2)) := by
    apply IsHomogeneous.prod
    intro k _
    exact (radicand_homogeneous _).pow _
  have hp := (((isHomogeneous_C (Fin 2) c).mul (isHomogeneous_X_pow (0 : Fin 2) (d 0))).mul
    (isHomogeneous_X_pow (1 : Fin 2) (d 1))).mul hprod
  have hd := degree_five_split d
  have hdegree : 0 + d 0 + d 1 + (∑ k : Fin 3, 2 * (d (rootIndex k) / 2)) =
      d.degree - rootDegree (reducedBits d) := by omega
  rw [hdegree] at hp
  exact hp

private theorem eval_planeInForms (x : Coordinates) (p : BasePlane) :
    eval x (planeInForms p) = eval (basePoint x) p := by
  exact eval_rename _ x p

private theorem eval_rad_at_root {x : Coordinates} (hx : x ∈ singularCone quartic)
    (k : Fin 3) :
    eval (basePoint x) (radicand (k.val + 1 : ℂ)) = x (rootIndex k) ^ 2 := by
  obtain ⟨h0,h1,h2⟩ := (singularCone_as_root_equations x).mp hx
  fin_cases k
  · simpa [rootIndex] using h0.symm
  · norm_num [rootIndex]
    exact h1.symm
  · norm_num [rootIndex]
    exact h2.symm

private theorem product_five_split (f : Fin 5 → ℂ) :
    (∏ i, f i) = (f 0 * f 1) * ∏ k : Fin 3, f (rootIndex k) := by
  rw [Fin.prod_univ_add (a := 2) (b := 3), Fin.prod_univ_two]
  simp only [natAdd_eq_rootIndex]
  rfl

private theorem eval_monomial_reduced {x : Coordinates} (hx : x ∈ singularCone quartic)
    (d : Fin 5 →₀ ℕ) (c : ℂ) :
    eval x (monomial d c) = eval x (withRoots (reducedBits d) (reducedPlane d c)) := by
  have hprod : d.prod (fun i n => x i ^ n) = ∏ i : Fin 5, x i ^ d i := by
    exact Finsupp.prod_fintype d _ (fun i => pow_zero (x i))
  rw [eval_monomial, hprod, product_five_split]
  simp only [withRoots, map_mul, eval_planeInForms, reducedPlane, map_prod, map_pow,
    eval_C, eval_X, rootsForm, eval_rad_at_root hx, reducedExponent]
  have hx0 : basePoint x 0 = x 0 := rfl
  have hx1 : basePoint x 1 = x 1 := rfl
  rw [hx0, hx1]
  have hsplit :
      (∏ k : Fin 3, x (rootIndex k) ^ d (rootIndex k)) =
        (∏ k : Fin 3, (x (rootIndex k) ^ 2) ^ (d (rootIndex k) / 2)) *
          ∏ k : Fin 3, x (rootIndex k) ^ (d (rootIndex k) % 2) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hsplit]
  ring

private theorem evaluationOn_monomial_reduced (d : Fin 5 →₀ ℕ) (c : ℂ) :
    evaluationOn (singularCone quartic) (monomial d c) =
      evaluationOn (singularCone quartic) (withRoots (reducedBits d) (reducedPlane d c)) := by
  funext x
  simp only [evaluationOn_apply, aeval_eq_eval]
  exact eval_monomial_reduced x.prop d c

private theorem eval_withRoots_mem_span {m : ℕ} (e : SquareFree) (p : BasePlane)
    (hp : p.IsHomogeneous (m - rootDegree e)) :
    evaluationOn (singularCone quartic) (withRoots e p) ∈
      Submodule.span ℂ (Set.range (evalBasis (m := m))) := by
  rw [p.as_sum]
  simp only [withRoots, map_sum, Finset.sum_mul]
  apply Submodule.sum_mem
  intro d hd
  have he : d.degree = m - rootDegree e := (hp.degree_eq_sum_deg_support hd).symm
  have hdle : d 0 ≤ m - rootDegree e := (Finsupp.le_degree (0 : Fin 2) d).trans_eq he
  let j : DegreeIndex m := ⟨e, ⟨d 0, by omega⟩⟩
  have hj : degreePowers j = d := by
    change planePowers (d 0) (m - rootDegree e - d 0) = d
    have he' : d 0 + d 1 = m - rootDegree e := by
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using he
    rw [show m - rootDegree e - d 0 = d 1 by omega, planePowers_eq]
  change evaluationOn (singularCone quartic) (withRoots j.1 (monomial d (coeff d p))) ∈ _
  rw [← hj, formBasisTerm_scale, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

theorem hilbert_range_eq_span (m : ℕ) (hm : 3 ≤ m) :
    (((evaluationOn (singularCone quartic)).toLinearMap.comp
      (homogeneousSubmodule (Fin 5) ℂ m).subtype).range) =
      Submodule.span ℂ (Set.range (evalBasis (m := m))) := by
  apply le_antisymm
  · rintro _ ⟨p, rfl⟩
    change evaluationOn (singularCone quartic) p.val ∈ _
    have hp : p.val.IsHomogeneous m := p.prop
    have hsum : evaluationOn (singularCone quartic) p.val =
        ∑ d ∈ p.val.support, evaluationOn (singularCone quartic) (monomial d (coeff d p.val)) :=
      (congrArg (evaluationOn (singularCone quartic)) p.val.as_sum).trans (map_sum _ _ _)
    rw [hsum]
    apply Submodule.sum_mem
    intro d hd
    rw [evaluationOn_monomial_reduced]
    apply eval_withRoots_mem_span
    have hdg : d.degree = m := (hp.degree_eq_sum_deg_support hd).symm
    simpa [hdg] using reducedPlane_homogeneous d (coeff d p.val)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨formBasisTerm i, formBasisTerm_homogeneous hm i⟩, rfl⟩


end OMA.S_mo_324627

namespace OMA.S_mo_324627

theorem quartic_hilbert (m : ℕ) (hm : 3 ≤ m) :
    hilbertFunction (singularCone quartic) m + 5 = 8 * m + 1 := by
  unfold hilbertFunction
  rw [hilbert_range_eq_span m hm, finrank_span_eq_card (evalBasis_linearIndependent m)]
  exact card_degree_index m hm

end OMA.S_mo_324627

open OMA.S_mo_324627 in
theorem OMA.solution : type_of% @OMA.S_mo_324627.main := by
  refine ⟨4, quartic, Or.inr rfl, quartic_homogeneous, quartic_irreducible, ?_⟩
  exact ⟨quartic_kernel_isPrime, fun _ hx hn => quartic_hessian_rank hx hn,
    8, 5, 3, by decide, by decide, quartic_hilbert⟩
