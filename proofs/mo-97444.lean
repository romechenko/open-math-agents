import OMAStatements.S_mo_97444
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Data.Nat.Choose.Bounds

/-!
Simultaneous Haar invariance makes the covariance of a tensor sample commute
with every tensor power of a unitary matrix. A nonzero invariant subspace
contains a vector supported on words with distinct letters. Relabeling its
letters produces disjoint supports indexed by subsets of the alphabet.

The resulting lower bound on eigenspace dimensions yields binomial moment
bounds for the bilinear form. Markov's inequality gives both tail bounds.
-/

open Finset OMA.S_mo_97444
open scoped Matrix

namespace HaarBilinear

theorem sum_sq_norm_eq_trace {n : ℕ} (A : Square n) :
    (∑ i, ∑ j, ‖A i j‖ ^ 2) = Complex.re (Matrix.trace (Aᴴ * A)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
    Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [Complex.sq_norm]
  change Complex.normSq (A i j) = (starRingEnd ℂ (A i j) * A i j).re
  rw [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem frobenius_eq_of_trace {n : ℕ} {A B : Square n}
    (h : Matrix.trace (Aᴴ * A) = Matrix.trace (Bᴴ * B)) :
    OMA.S_mo_97444.frobenius A = OMA.S_mo_97444.frobenius B := by
  unfold OMA.S_mo_97444.frobenius
  rw [sum_sq_norm_eq_trace, sum_sq_norm_eq_trace, h]

theorem frobenius_unitary_mul {n : ℕ} {U : Square n} (hU : IsUnitary U) (A : Square n) :
    OMA.S_mo_97444.frobenius (U * A) = OMA.S_mo_97444.frobenius A := by
  apply frobenius_eq_of_trace
  unfold IsUnitary at hU
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Aᴴ, ← Matrix.mul_assoc Uᴴ, hU, one_mul]

theorem frobenius_mul_right_unitary {n : ℕ} {W : Square n}
    (hW : W * Wᴴ = 1) (A : Square n) :
    OMA.S_mo_97444.frobenius (A * W) = OMA.S_mo_97444.frobenius A := by
  apply frobenius_eq_of_trace
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Wᴴ, ← Matrix.mul_assoc Aᴴ,
    Matrix.trace_mul_comm Wᴴ, Matrix.mul_assoc (Aᴴ * A), hW, mul_one]

theorem transpose_mul_conjTranspose_transpose {n : ℕ} {V : Square n} (hV : IsUnitary V) :
    Vᵀ * Vᵀᴴ = 1 := by
  unfold IsUnitary at hV
  rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.transpose_mul,
    hV, Matrix.transpose_one]

theorem coefficient_pairing_bound {n : ℕ} (X Y : Square n) :
    ‖∑ i, ∑ j, X i j * Y i j‖ ≤ OMA.S_mo_97444.frobenius X * OMA.S_mo_97444.frobenius Y := by
  classical
  have h : ‖∑ p : Fin n × Fin n, X p.1 p.2 * Y p.1 p.2‖ ≤
      ∑ p : Fin n × Fin n, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ := by
    simpa only [norm_mul] using
      (norm_sum_le (s := (univ : Finset (Fin n × Fin n))) (f := fun p => X p.1 p.2 * Y p.1 p.2))
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Fin n × Fin n))
    (fun p => ‖X p.1 p.2‖) (fun p => ‖Y p.1 p.2‖)
  simpa only [Fintype.sum_prod_type, OMA.S_mo_97444.frobenius] using h.trans hcs

theorem bilinear_eq_pairing {n : ℕ} (X Y U V : Square n) :
    bilinear X Y U V = ∑ i, ∑ k, X i k * (U * (Y * Vᵀ)) i k := by
  classical
  unfold bilinear
  simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  ring

theorem bilinear_bound {n : ℕ} (X Y U V : Square n) (hU : IsUnitary U) (hV : IsUnitary V) :
    ‖bilinear X Y U V‖ ≤ OMA.S_mo_97444.frobenius X * OMA.S_mo_97444.frobenius Y := by
  rw [bilinear_eq_pairing]
  have h := coefficient_pairing_bound X (U * (Y * Vᵀ))
  rw [frobenius_unitary_mul hU, frobenius_mul_right_unitary
    (transpose_mul_conjTranspose_transpose hV)] at h
  exact h


open scoped Matrix.Norms.Frobenius

end HaarBilinear

open Finset MeasureTheory OMA.S_mo_97444
open scoped Matrix

namespace HaarBilinear

noncomputable local instance instMeasurableHaarPhase {n : ℕ} : MeasurableSpace (Square n) :=
  OMA.S_mo_97444.matrixMeasurable n

private theorem measurable_entry {n : ℕ} (i j : Fin n) :
    Measurable (fun U : Square n => U i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

private theorem measurable_phase {n : ℕ} (z : ℂ) :
    Measurable (fun U : Square n => z • U) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  simpa only [Matrix.smul_apply, smul_eq_mul] using (measurable_entry i j).const_mul z

theorem measurable_bilinear {n : ℕ} (X Y : Square n) :
    Measurable (fun UV : Square n × Square n => bilinear X Y UV.1 UV.2) := by
  unfold bilinear
  have h₁ (i j : Fin n) : Measurable (fun UV : Square n × Square n => UV.1 i j) :=
    (measurable_entry i j).comp measurable_fst
  have h₂ (i j : Fin n) : Measurable (fun UV : Square n × Square n => UV.2 i j) :=
    (measurable_entry i j).comp measurable_snd
  fun_prop

private theorem unitary_phase_matrix (n : ℕ) {z : ℂ} (hz : star z * z = 1) :
    IsUnitary (z • (1 : Square n)) := by
  unfold IsUnitary
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
    Matrix.mul_smul, one_mul]
  rw [smul_smul, mul_comm z, hz, one_smul]

theorem haar_map_phase {n : ℕ} {μ : Measure (Square n)} (hμ : IsHaar μ)
    {z : ℂ} (hz : star z * z = 1) :
    μ.map (fun U => z • U) = μ := by
  simpa only [Matrix.smul_mul, one_mul] using hμ.2 _ (unitary_phase_matrix n hz)

theorem bilinear_phase_left {n : ℕ} (X Y U V : Square n) (z : ℂ) :
    bilinear X Y (z • U) V = z * bilinear X Y U V := by
  simp only [bilinear, Matrix.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

theorem bilinear_phase_right {n : ℕ} (X Y U V : Square n) (z : ℂ) :
    bilinear X Y U (z • V) = z * bilinear X Y U V := by
  simp only [bilinear, Matrix.smul_apply, smul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  ring

private theorem integral_zero_of_sign_flip {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T : Ω → Ω} (hT : Measurable T) (hmap : μ.map T = μ)
    {F : Ω → ℂ} (hF : Measurable F) (hflip : ∀ ω, F (T ω) = -F ω) :
    ∫ ω, F ω ∂μ = 0 := by
  have hEq : (∫ ω, F ω ∂μ) = -(∫ ω, F ω ∂μ) := by
    calc
      _ = ∫ ω, F ω ∂μ.map T := by rw [hmap]
      _ = ∫ ω, F (T ω) ∂μ := integral_map hT.aemeasurable hF.aestronglyMeasurable
      _ = _ := by simp only [hflip, integral_neg]
  have h2 : (2 : ℂ) * (∫ ω, F ω ∂μ) = 0 := by
    rw [two_mul]
    nth_rewrite 1 [hEq]
    exact neg_add_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

theorem mean_zero_same {n : ℕ} {μ : Measure (Square n)} (hμ : IsHaar μ)
    (X Y : Square n) :
    (∫ UV, bilinear X Y UV.1 UV.2 ∂couple μ μ true) = 0 := by
  unfold couple
  simp only [if_true]
  let F := fun U : Square n => bilinear X Y U U
  have hdiag : Measurable (fun U : Square n => (U,U)) := measurable_id.prodMk measurable_id
  rw [integral_map hdiag.aemeasurable (measurable_bilinear X Y).aestronglyMeasurable]
  change (∫ U, F U ∂μ) = 0
  apply integral_zero_of_sign_flip (measurable_phase Complex.I)
    (haar_map_phase hμ (z := Complex.I) (by simp [Complex.I_mul_I]))
    ((measurable_bilinear X Y).comp hdiag)
  intro U
  change bilinear X Y (Complex.I • U) (Complex.I • U) = -bilinear X Y U U
  rw [bilinear_phase_left, bilinear_phase_right, ← mul_assoc, Complex.I_mul_I, neg_one_mul]

theorem mean_zero_independent {n : ℕ} {μ ν : Measure (Square n)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : IsHaar μ) (X Y : Square n) :
    (∫ UV, bilinear X Y UV.1 UV.2 ∂couple μ ν false) = 0 := by
  unfold couple
  simp only [Bool.false_eq_true, if_false]
  let T := Prod.map (fun U : Square n => (-1 : ℂ) • U) (id : Square n → Square n)
  have hT : Measurable T := (measurable_phase (-1 : ℂ)).prodMap measurable_id
  have hmap : (μ.prod ν).map T = μ.prod ν := by
    dsimp only [T]
    rw [← Measure.map_prod_map _ _ (measurable_phase _) measurable_id,
      Measure.map_id, haar_map_phase hμ (by simp)]
  apply integral_zero_of_sign_flip hT hmap (measurable_bilinear X Y)
  intro UV
  change bilinear X Y ((-1 : ℂ) • UV.1) UV.2 = -bilinear X Y UV.1 UV.2
  rw [bilinear_phase_left, neg_one_mul]

theorem mean_zero_couple {n : ℕ} {μ ν : Measure (Square n)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : IsHaar μ) (X Y : Square n) (same : Bool) :
    (∫ UV, bilinear X Y UV.1 UV.2 ∂couple μ ν same) = 0 := by
  cases same
  · exact mean_zero_independent hμ X Y
  · exact mean_zero_same hμ X Y

end HaarBilinear

open MeasureTheory OMA.S_mo_97444
open scoped Matrix Matrix.Norms.Frobenius

namespace HaarBilinear

noncomputable local instance instMeasurableConcentrationTransfer {n : ℕ} : MeasurableSpace (Square n) :=
  OMA.S_mo_97444.matrixMeasurable n

theorem couple_prob {n : ℕ} (μ ν : Measure (Square n)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (same : Bool) : IsProbabilityMeasure (couple μ ν same) := by
  cases same
  · change IsProbabilityMeasure (μ.prod ν)
    infer_instance
  · change IsProbabilityMeasure (μ.map (fun U => (U,U)))
    exact Measure.isProbabilityMeasure_map (measurable_id.prodMk measurable_id).aemeasurable

private theorem measurableSet_unitary (n : ℕ) :
    MeasurableSet {U : Square n | IsUnitary U} := by
  have hEntry (i j : Fin n) : Measurable (fun U : Square n => U i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hStar : Measurable (star : ℂ → ℂ) := Complex.continuous_conj.measurable
  have hMul : Measurable (fun U : Square n => Uᴴ * U) := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    fun_prop
  let : MeasurableEq (Square n) := inferInstanceAs (MeasurableEq (Fin n → Fin n → ℂ))
  exact measurableSet_eq_fun hMul measurable_const

set_option maxHeartbeats 800000 in
theorem couple_unitary {n : ℕ} {μ ν : Measure (Square n)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : IsHaar μ) (hν : IsHaar ν) (same : Bool) :
    ∀ᵐ Z ∂couple μ ν same, IsUnitary Z.1 ∧ IsUnitary Z.2 := by
  cases same
  · simp only [couple, Bool.false_eq_true, if_false]
    have hp : ∀ᵐ Z : Square n × Square n ∂μ.prod ν, IsUnitary Z.1 :=
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae hμ.1
    have hq : ∀ᵐ Z : Square n × Square n ∂μ.prod ν, IsUnitary Z.2 :=
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae hν.1
    exact hp.and hq
  · simp only [couple, if_true]
    have hdiag : Measurable (fun U : Square n => (U,U)) := measurable_id.prodMk measurable_id
    have hP : MeasurableSet {Z : Square n × Square n | IsUnitary Z.1 ∧ IsUnitary Z.2} :=
      ((measurableSet_unitary n).preimage measurable_fst).inter
        ((measurableSet_unitary n).preimage measurable_snd)
    exact (ae_map_iff hdiag.aemeasurable hP).mpr (hμ.1.and hμ.1)


end HaarBilinear

open OMA.S_mo_97444
open scoped BigOperators Matrix

namespace HaarBilinear

/-- Each coordinate projection onto an eigenspace of a diagonal operator preserves
any submodule preserved by that operator, when the eigenvalues are distinct. -/
theorem project_weight_mem {ι κ : Type*} [Fintype κ]
    (W : Submodule ℂ (ι → ℂ)) (weight : ι → κ) (eigen : κ → ℂ)
    (hinj : Function.Injective eigen)
    (hstable : ∀ v ∈ W, (fun t => eigen (weight t) * v t) ∈ W)
    (k : κ) [DecidableEq κ] {v : ι → ℂ} (hv : v ∈ W) :
    (fun t => if weight t = k then v t else 0) ∈ W := by
  have hprod (s : Finset κ) :
      (fun t => (∏ r ∈ s, (eigen (weight t) - eigen r) / (eigen k - eigen r)) * v t) ∈ W := by
    induction s using Finset.induction_on with
    | empty => simpa using hv
    | @insert r s hrs ih =>
      let u := fun t => (∏ q ∈ s, (eigen (weight t) - eigen q) / (eigen k - eigen q)) * v t
      have hDiff := W.sub_mem (hstable u ih) (W.smul_mem (eigen r) ih)
      have hStep := W.smul_mem ((eigen k - eigen r)⁻¹) hDiff
      convert hStep using 1
      ext t
      simp only [Finset.prod_insert hrs, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, u, div_eq_mul_inv]
      ring
  convert hprod (Finset.univ.erase k) using 1
  funext t
  by_cases h : weight t = k
  · simp only [h, if_true]
    rw [Finset.prod_eq_one, one_mul]
    intro r hr
    exact div_self (sub_ne_zero.mpr (fun hkr => (Finset.mem_erase.mp hr).1 (hinj hkr).symm))
  · simp only [h, if_false]
    have hmem : weight t ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩
    rw [Finset.prod_eq_zero hmem (by simp), zero_mul]

abbrev TensorWords (n m : ℕ) := Fin m → Fin n

def tensorAction {n m : ℕ} (U : Square n) (v : TensorWords n m → ℂ) :
    TensorWords n m → ℂ :=
  fun out => ∑ input, (∏ j, U (out j) (input j)) * v input

def wordWeight {n m : ℕ} (i : Fin n) (w : TensorWords n m) : Fin (m + 1) :=
  ⟨(Finset.univ.filter fun j => w j = i).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

theorem tensorAction_diagonal {n m : ℕ} (d : Fin n → ℂ)
    (v : TensorWords n m → ℂ) (out : TensorWords n m) :
    tensorAction (Matrix.diagonal d) v out = (∏ j, d (out j)) * v out := by
  classical
  unfold tensorAction
  rw [Finset.sum_eq_single out]
  · simp
  · intro input _ hne
    obtain ⟨j, hj⟩ : ∃ j, out j ≠ input j := by
      by_contra! h
      exact hne (funext h).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.diagonal_apply_ne d hj), zero_mul]
  · simp

private def phaseVector {n : ℕ} (i : Fin n) (z : ℂ) (j : Fin n) : ℂ :=
  if j = i then z else 1

private theorem phaseDiagonal_unitary {n : ℕ} (i : Fin n) {z : ℂ} (hz : ‖z‖ = 1) :
    IsUnitary (Matrix.diagonal (phaseVector i z)) := by
  unfold IsUnitary
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext j
  change star (phaseVector i z j) * phaseVector i z j = 1
  by_cases h : j = i
  · simp only [phaseVector, h, if_true]
    calc
      star z * z = ‖z‖ ^ 2 := Complex.conj_mul' z
      _ = 1 := by rw [hz]; norm_num
  · simp [phaseVector, h]

private theorem tensorAction_phase {n m : ℕ} (i : Fin n) (z : ℂ)
    (v : TensorWords n m → ℂ) (out : TensorWords n m) :
    tensorAction (Matrix.diagonal (phaseVector i z)) v out =
      z ^ (wordWeight i out : ℕ) * v out := by
  rw [tensorAction_diagonal]
  simp only [phaseVector, wordWeight, ← Finset.prod_filter, Finset.prod_const]

/-- Invariance under tensor powers of all unitaries implies closure under
projection to the words in which a given letter occurs exactly `k` times. -/
theorem tensor_word_weight_mem {n m : ℕ} (W : Submodule ℂ (TensorWords n m → ℂ))
    (hstable : ∀ U : Square n, IsUnitary U → ∀ v ∈ W, tensorAction U v ∈ W)
    (i : Fin n) (k : Fin (m + 1)) {v : TensorWords n m → ℂ} (hv : v ∈ W) :
    (fun w => if wordWeight i w = k then v w else 0) ∈ W := by
  let z := Complex.exp (2 * Real.pi * Complex.I / (m + 1))
  have hz : IsPrimitiveRoot z (m + 1) := by
    simpa only [z, Nat.cast_succ] using Complex.isPrimitiveRoot_exp (m + 1) (Nat.succ_ne_zero _)
  have hu := phaseDiagonal_unitary i (Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (Nat.succ_ne_zero _))
  apply project_weight_mem W (wordWeight i) (fun q => z ^ (q : ℕ)) _ _ k hv
  · intro a b hab
    exact Fin.ext (hz.pow_inj a.isLt b.isLt hab)
  · intro u hU
    convert hstable _ hu u hU using 1
    funext w
    exact (tensorAction_phase i z u w).symm

/-- Extract the part of a tensor with the same multiplicities as a given word. -/
theorem tensor_weight_pattern_mem {n m : ℕ} (W : Submodule ℂ (TensorWords n m → ℂ))
    (hstable : ∀ U : Square n, IsUnitary U → ∀ v ∈ W, tensorAction U v ∈ W)
    (w : TensorWords n m) {v : TensorWords n m → ℂ} (hv : v ∈ W) :
    (fun u => if ∀ i, wordWeight i u = wordWeight i w then v u else 0) ∈ W := by
  classical
  have h (s : Finset (Fin n)) :
      (fun u => if ∀ i ∈ s, wordWeight i u = wordWeight i w then v u else 0) ∈ W := by
    induction s using Finset.induction_on with
    | empty => simpa using hv
    | @insert i s hi ih =>
      have hweights := tensor_word_weight_mem W hstable i (wordWeight i w) ih
      convert hweights using 1
      funext u
      simp only [Finset.forall_mem_insert, ite_and]
  simpa using h Finset.univ

end HaarBilinear

open OMA.S_mo_97444
open scoped BigOperators Matrix

namespace HaarBilinear

private def reflectionVector {n : ℕ} (i j : Fin n) : Fin n → ℂ :=
  Pi.single i 1 + Pi.single j 2

private def reflectionRankOne {n : ℕ} (i j : Fin n) : Square n :=
  Matrix.vecMulVec (reflectionVector i j) (reflectionVector i j)

noncomputable def mixingMatrix {n : ℕ} (i j : Fin n) : Square n :=
  1 - (2 / 5 : ℂ) • reflectionRankOne i j

private theorem reflectionVector_star {n : ℕ} (i j : Fin n) :
    star (reflectionVector i j) = reflectionVector i j := by
  ext k
  change star (reflectionVector i j k) = reflectionVector i j k
  simp only [reflectionVector, Pi.add_apply, star_add, Pi.single_apply]
  split <;> split <;> simp

private theorem reflectionVector_dot {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    reflectionVector i j ⬝ᵥ reflectionVector i j = 5 := by
  norm_num [reflectionVector, add_dotProduct, single_dotProduct, Pi.single_apply, hij, Ne.symm hij]

private theorem reflectionRankOne_sq {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    reflectionRankOne i j * reflectionRankOne i j = (5 : ℂ) • reflectionRankOne i j := by
  unfold reflectionRankOne
  rw [Matrix.vecMulVec_mul_vecMulVec, reflectionVector_dot hij]
  ext a b
  simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem mixingMatrix_unitary {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    IsUnitary (mixingMatrix i j) := by
  have hstar : (reflectionRankOne i j)ᴴ = reflectionRankOne i j := by
    simp only [reflectionRankOne, Matrix.conjTranspose_vecMulVec, reflectionVector_star]
  have hc : star (2 / 5 : ℂ) = 2 / 5 := by simp
  unfold IsUnitary mixingMatrix
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hc, hstar]
  simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    reflectionRankOne_sq hij, smul_smul]
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem mixingMatrix_diag_ne_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a : Fin n) :
    mixingMatrix i j a a ≠ 0 := by
  by_cases hi : a = i
  · subst a
    norm_num [mixingMatrix, reflectionRankOne, Matrix.vecMulVec_apply, reflectionVector, Pi.single_apply, hij]
  by_cases hj : a = j
  · subst a
    norm_num [mixingMatrix, reflectionRankOne, Matrix.vecMulVec_apply, reflectionVector, Pi.single_apply, Ne.symm hij]
  norm_num [mixingMatrix, reflectionRankOne, Matrix.vecMulVec_apply, reflectionVector, Pi.single_apply, hi, hj]

theorem mixingMatrix_cross_ne_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    mixingMatrix i j j i ≠ 0 := by
  norm_num [mixingMatrix, reflectionRankOne, Matrix.vecMulVec_apply, reflectionVector, Pi.single_apply, hij, Ne.symm hij]

theorem mixingMatrix_off_block {n : ℕ} {i j a b : Fin n} (hab : a ≠ b)
    (hout : a ≠ i ∧ a ≠ j ∨ b ≠ i ∧ b ≠ j) : mixingMatrix i j a b = 0 := by
  rcases hout with ⟨hai, haj⟩ | ⟨hbi, hbj⟩
  · simp [mixingMatrix, reflectionRankOne, Matrix.vecMulVec_apply, reflectionVector, Pi.single_apply,
      hab, hai, haj]
  · simp [mixingMatrix, reflectionRankOne, Matrix.vecMulVec_apply, reflectionVector, Pi.single_apply,
      hab, hbi, hbj]

end HaarBilinear

open OMA.S_mo_97444
open scoped BigOperators Matrix

namespace HaarBilinear

theorem wordWeight_eq_zero_iff {n m : ℕ} (j : Fin n) (w : TensorWords n m) :
    wordWeight j w = 0 ↔ ∀ q, w q ≠ j := by
  constructor
  · intro h q hq
    have hcard : (Finset.univ.filter fun p => w p = j).card = 0 :=
      congrArg Fin.val h
    have hmem : q ∈ (Finset.univ.filter fun p => w p = j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
    simp only [Finset.card_eq_zero.mp hcard, Finset.notMem_empty] at hmem
  · intro h
    apply Fin.ext
    change (Finset.univ.filter fun q => w q = j).card = 0
    simp [h]

/-- Mixing an unused letter with an existing one produces a nonzero
coefficient at the word obtained by replacing one occurrence. -/
theorem split_tensor_word {n m : ℕ} (W : Submodule ℂ (TensorWords n m → ℂ))
    (hstable : ∀ U : Square n, IsUnitary U → ∀ v ∈ W, tensorAction U v ∈ W)
    {v : TensorWords n m → ℂ} (hv : v ∈ W) (w : TensorWords n m) (hw : v w ≠ 0)
    (p : Fin m) (j : Fin n) (hj : ∀ q, w q ≠ j) :
    ∃ v' ∈ W, v' (Function.update w p j) ≠ 0 := by
  classical
  let i := w p
  have hij : i ≠ j := hj p
  let U := mixingMatrix i j
  let u := fun a => if ∀ k, wordWeight k a = wordWeight k w then v a else 0
  let out := Function.update w p j
  refine ⟨tensorAction U u, hstable U (mixingMatrix_unitary hij) u
    (tensor_weight_pattern_mem W hstable w hv), ?_⟩
  change tensorAction U u out ≠ 0
  unfold tensorAction
  rw [Finset.sum_eq_single w]
  · apply mul_ne_zero _ (by simpa [u] using hw)
    apply Finset.prod_ne_zero_iff.mpr
    intro q _
    by_cases hp : q = p
    · subst q
      simpa only [out, Function.update_self] using mixingMatrix_cross_ne_zero hij
    · simp only [out, Function.update_of_ne hp, U]
      exact mixingMatrix_diag_ne_zero hij _
  · intro a _ haw
    by_cases hweights : ∀ k, wordWeight k a = wordWeight k w
    · have ha : ∀ q, a q ≠ j := (wordWeight_eq_zero_iff j a).mp
        ((hweights j).trans ((wordWeight_eq_zero_iff j w).mpr hj))
      obtain ⟨q, hq⟩ : ∃ q, w q ≠ a q := by
        by_contra! heq
        exact haw (funext heq).symm
      have hz : U (out q) (a q) = 0 := by
        by_cases hp : q = p
        · subst q
          simp only [out, Function.update_self, U]
          exact mixingMatrix_off_block (Ne.symm (ha p)) (Or.inr ⟨Ne.symm hq, ha p⟩)
        · simp only [out, Function.update_of_ne hp, U]
          apply mixingMatrix_off_block hq
          by_cases hi : w q = i
          · exact Or.inr ⟨fun h => hq (hi.trans h.symm), ha q⟩
          · exact Or.inl ⟨hi, hj q⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ q) hz, zero_mul]
    · rw [show u a = 0 by simp [u, hweights], mul_zero]
  · simp

end HaarBilinear

open OMA.S_mo_97444
open scoped BigOperators Matrix

namespace HaarBilinear

private theorem image_update_of_repeat {n m : ℕ} (w : TensorWords n m)
    {p q : Fin m} (hpq : p ≠ q) (hw : w p = w q) (j : Fin n) :
    Finset.univ.image (Function.update w p j) = insert j (Finset.univ.image w) := by
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨r, hr⟩
    by_cases h : r = p
    · subst r
      exact Or.inl (by simpa only [Function.update_self] using hr.symm)
    · exact Or.inr ⟨r, by simpa only [Function.update_of_ne h] using hr⟩
  · rintro (rfl | ⟨r, hr⟩)
    · exact ⟨p, Function.update_self ..⟩
    · by_cases h : r = p
      · subst r
        exact ⟨q, (Function.update_of_ne hpq.symm j w).trans (hw.symm.trans hr)⟩
      · exact ⟨r, (Function.update_of_ne h j w).trans hr⟩

private theorem image_card_lt_of_repeat {n m : ℕ} {w : TensorWords n m}
    (hw : ¬Function.Injective w) : (Finset.univ.image w).card < m := by
  have hcard : (Finset.univ.image w).card ≤ m :=
    Finset.card_image_le.trans (by simp)
  refine lt_of_le_of_ne hcard fun h => hw ?_
  have hinj := Finset.card_image_iff.mp (h.trans (by simp))
  exact fun _ _ h' => hinj (Finset.mem_coe.mpr (Finset.mem_univ _))
    (Finset.mem_coe.mpr (Finset.mem_univ _)) h'

/-- In tensor degree at most the alphabet size, an invariant subspace with a nonzero
coefficient also contains a vector with a nonzero coefficient at an injective word. -/
theorem exists_injective_tensor_word {n m : ℕ} (W : Submodule ℂ (TensorWords n m → ℂ))
    (hstable : ∀ U : Square n, IsUnitary U → ∀ v ∈ W, tensorAction U v ∈ W)
    (hmn : m ≤ n) (v : TensorWords n m → ℂ) (hv : v ∈ W)
    (w : TensorWords n m) (hw : v w ≠ 0) :
    ∃ v' ∈ W, ∃ w' : TensorWords n m, Function.Injective w' ∧ v' w' ≠ 0 := by
  by_cases hinj : Function.Injective w
  · exact ⟨v, hv, w, hinj, hw⟩
  have hcard := image_card_lt_of_repeat hinj
  obtain ⟨p, q, hpq, hne⟩ := Function.not_injective_iff.mp hinj
  have hlt : (Finset.univ.image w).card < (Finset.univ : Finset (Fin n)).card := by
    simpa using hcard.trans_le hmn
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hfree : ∀ r, w r ≠ j := fun r heq => hj (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, heq⟩)
  obtain ⟨u, hu, hcoeff⟩ := split_tensor_word W hstable hv w hw p j hfree
  exact exists_injective_tensor_word W hstable hmn u hu (Function.update w p j) hcoeff
termination_by m - (Finset.univ.image w).card
decreasing_by
  rw [image_update_of_repeat w hne hpq j, Finset.card_insert_of_notMem hj]
  omega

end HaarBilinear

open OMA.S_mo_97444
open scoped BigOperators Matrix

namespace HaarBilinear

private theorem permMatrix_unitary {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsUnitary (σ.permMatrix ℂ) := by
  unfold IsUnitary
  rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
    Matrix.permMatrix_one]

private theorem tensorAction_permMatrix {n m : ℕ} (σ : Equiv.Perm (Fin n))
    (v : TensorWords n m → ℂ) (w : TensorWords n m) :
    tensorAction (σ.permMatrix ℂ) v w = v (σ ∘ w) := by
  classical
  unfold tensorAction
  rw [Finset.sum_eq_single (σ ∘ w)]
  · simp [PEquiv.toMatrix_apply, Function.comp_apply]
  · intro a _ ha
    obtain ⟨q, hq⟩ : ∃ q, a q ≠ σ (w q) := by
      by_contra! h
      exact ha (funext h)
    have hz : σ.permMatrix ℂ (w q) (a q) = 0 := by
      simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_some, Ne.symm hq, if_false]
    rw [Finset.prod_eq_zero (Finset.mem_univ q) hz, zero_mul]
  · simp

private theorem image_eq_of_weights {n m : ℕ} {u w : TensorWords n m}
    (h : ∀ i, wordWeight i u = wordWeight i w) :
    Finset.univ.image u = Finset.univ.image w := by
  ext j
  have hu : (j ∉ Finset.univ.image u) ↔ wordWeight j u = 0 := by
    rw [wordWeight_eq_zero_iff]
    simp
  have hw : (j ∉ Finset.univ.image w) ↔ wordWeight j w = 0 := by
    rw [wordWeight_eq_zero_iff]
    simp
  exact not_iff_not.mp (hu.trans ((congrArg (· = 0) (h j)).to_iff.trans hw.symm))

/-- Every nonzero subspace invariant under all tensor powers of unitary matrices
has dimension at least the number of subsets of size equal to the tensor degree. -/
theorem tensor_invariant_finrank {n m : ℕ} (W : Submodule ℂ (TensorWords n m → ℂ))
    (hstable : ∀ U : Square n, IsUnitary U → ∀ v ∈ W, tensorAction U v ∈ W)
    (hmn : m ≤ n) (v : TensorWords n m → ℂ) (hv : v ∈ W) (hne : v ≠ 0) :
    n.choose m ≤ Module.finrank ℂ W := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, v w ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨u, hu, a, ha, hau⟩ := exists_injective_tensor_word W hstable hmn v hv w hw
  let S := (Finset.univ : Finset (Fin n)).powersetCard m
  have hcard : (Finset.univ.image a).card = m := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
  have hsubset (s : S) : ∃ (z : W) (word : TensorWords n m),
      Finset.univ.image word = s.val ∧ (z : TensorWords n m → ℂ) word ≠ 0 ∧
      (∀ x, s.val ≠ Finset.univ.image x → (z : TensorWords n m → ℂ) x = 0) := by
    have hs := (Finset.mem_powersetCard.mp s.property).2
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq _ _ (hcard.trans hs.symm)
    let word := σ ∘ a
    have hword : Finset.univ.image word = s.val := by
      rw [← hσ]
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, word,
        Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨j, hj⟩ => ⟨a j, ⟨j, rfl⟩, hj⟩,
        fun ⟨_, ⟨j, rfl⟩, hj⟩ => ⟨j, hj⟩⟩
    let u' := tensorAction (Equiv.Perm.permMatrix ℂ σ.symm) u
    have hu' : u' ∈ W := hstable _ (permMatrix_unitary σ.symm) u hu
    let z := fun x => if ∀ i, wordWeight i x = wordWeight i word then u' x else 0
    refine ⟨⟨z, tensor_weight_pattern_mem W hstable word hu'⟩, word, hword, ?_, ?_⟩
    · change z word ≠ 0
      have hcomp : σ.symm ∘ word = a := by
        funext j
        apply σ.symm_apply_apply
      simpa [z, u', tensorAction_permMatrix, hcomp] using hau
    · intro x hx
      change z x = 0
      have hn : ¬ ∀ i, wordWeight i x = wordWeight i word :=
        fun h => hx (hword.symm.trans (image_eq_of_weights h).symm)
      simp [z, hn]
  choose z word hword hz hzero using hsubset
  have hli : LinearIndependent ℂ z := by
    rw [linearIndependent_iff']
    intro t c hsum s hs
    have h := congrArg (fun x : W => (x : TensorWords n m → ℂ) (word s)) hsum
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at h
    rw [Finset.sum_eq_single_of_mem s hs] at h
    · exact (mul_eq_zero.mp h).resolve_right (hz s)
    · intro t' _ hts
      rw [hzero t' (word s) (by
        rw [hword s]
        exact fun heq => hts (Subtype.ext heq)), mul_zero]
  have hdimension := hli.fintype_card_le_finrank
  simpa only [S, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    using hdimension

end HaarBilinear

open OMA.S_mo_97444
open scoped BigOperators Matrix

namespace HaarBilinear

def tensorMatrix {n : ℕ} (m : ℕ) (U : Square n) :
    Matrix (TensorWords n m) (TensorWords n m) ℂ :=
  fun x y => ∏ j, U (x j) (y j)

theorem tensorMatrix_mulVec {n m : ℕ} (U : Square n) (v : TensorWords n m → ℂ) :
    (tensorMatrix m U) *ᵥ v = tensorAction U v := rfl

theorem tensorMatrix_one {n : ℕ} (m : ℕ) :
    tensorMatrix m (1 : Square n) = 1 := by
  classical
  ext x y
  change (∏ j, (1 : Square n) (x j) (y j)) = (1 : Matrix _ _ ℂ) x y
  rcases eq_or_ne x y with rfl | h
  · simp
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
    by_contra! heq
    exact h (funext heq)
  have hz : (∏ k, (1 : Square n) (x k) (y k)) = 0 :=
    Finset.prod_eq_zero (f := fun k => (1 : Square n) (x k) (y k))
      (Finset.mem_univ j) (Matrix.one_apply_ne hj)
  rw [hz, Matrix.one_apply_ne h]

theorem tensorMatrix_mul {n : ℕ} (m : ℕ) (U V : Square n) :
    tensorMatrix m (U * V) = tensorMatrix m U * tensorMatrix m V := by
  classical
  ext x y
  simp only [tensorMatrix, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem tensorMatrix_conjTranspose {n : ℕ} (m : ℕ) (U : Square n) :
    tensorMatrix m Uᴴ = (tensorMatrix m U)ᴴ := by
  ext x y
  simp only [tensorMatrix, Matrix.conjTranspose_apply, star_prod]

theorem tensorMatrix_unitary {n : ℕ} (m : ℕ) {U : Square n} (hU : IsUnitary U) :
    (tensorMatrix m U)ᴴ * tensorMatrix m U = 1 := by
  rw [← tensorMatrix_conjTranspose, ← tensorMatrix_mul, hU, tensorMatrix_one]

end HaarBilinear

open OMA.S_mo_97444 Module.End
open scoped BigOperators Matrix

namespace HaarBilinear

private theorem tensorAction_smul {n m : ℕ} (U : Square n) (c : ℂ)
    (y : TensorWords n m → ℂ) : tensorAction U (c • y) = c • tensorAction U y := by
  simp only [← tensorMatrix_mulVec, Matrix.mulVec_smul]

/-- A positive operator commuting with each tensor power of a unitary matrix has
every eigenvalue bounded by its trace divided by the tensor subspace dimension bound. -/
theorem tensor_eigenvalue_mul_choose_le_trace {n m k : ℕ} (hmn : m ≤ n)
    {T : EuclideanSpace ℂ (TensorWords n m) →ₗ[ℂ] EuclideanSpace ℂ (TensorWords n m)}
    (hT : T.IsPositive) (hk : Module.finrank ℂ (EuclideanSpace ℂ (TensorWords n m)) = k)
    (hcomm : ∀ U : Square n, IsUnitary U → ∀ y,
      T (WithLp.toLp 2 (tensorAction U (WithLp.ofLp y))) =
        WithLp.toLp 2 (tensorAction U (WithLp.ofLp (T y))))
    (i : Fin k) :
    (n.choose m : ℝ) * hT.isSymmetric.eigenvalues hk i ≤
      RCLike.re (T.trace ℂ (EuclideanSpace ℂ (TensorWords n m))) := by
  let eigen := hT.isSymmetric.eigenvalues hk i
  let V := eigenspace T (eigen : ℂ)
  let e : EuclideanSpace ℂ (TensorWords n m) ≃ₗ[ℂ] (TensorWords n m → ℂ) :=
    WithLp.linearEquiv 2 ℂ _
  let W := V.map e.toLinearMap
  have hstable (U : Square n) (hU : IsUnitary U) (v : TensorWords n m → ℂ) (hv : v ∈ W) :
      tensorAction U v ∈ W := by
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hv
    refine Submodule.mem_map.mpr ⟨WithLp.toLp 2 (tensorAction U (WithLp.ofLp y)), ?_, rfl⟩
    change _ ∈ eigenspace T (eigen : ℂ)
    have hy' : T y = (eigen : ℂ) • y := mem_eigenspace_iff.mp hy
    exact mem_eigenspace_iff.mpr (by rw [hcomm U hU, hy', WithLp.ofLp_smul, tensorAction_smul,
      WithLp.toLp_smul])
  let y := hT.isSymmetric.eigenvectorBasis hk i
  have hy := hT.isSymmetric.hasEigenvector_eigenvectorBasis hk i
  have hv : e y ∈ W := Submodule.mem_map.mpr ⟨y, hy.1, rfl⟩
  have hnz : e y ≠ 0 := fun h => hy.2 (e.injective (h.trans e.map_zero.symm))
  have hdim := tensor_invariant_finrank W hstable hmn (e y) hv hnz
  rw [e.finrank_map_eq V] at hdim
  rw [← hT.isSymmetric.card_filter_eigenvalues_eq hk (eigen : ℂ)] at hdim
  let s := Finset.univ.filter (fun j : Fin k => (hT.isSymmetric.eigenvalues hk j : ℂ) = eigen)
  have heigen : 0 ≤ eigen := hT.nonneg_eigenvalues hk i
  calc
    _ ≤ (s.card : ℝ) * eigen := mul_le_mul_of_nonneg_right (by exact_mod_cast hdim) heigen
    _ = ∑ j ∈ s, hT.isSymmetric.eigenvalues hk j := by
      rw [Finset.sum_congr rfl (g := fun _ => eigen)]
      · simp [nsmul_eq_mul]
      · intro j hj
        exact_mod_cast (Finset.mem_filter.mp hj).2
    _ ≤ ∑ j, hT.isSymmetric.eigenvalues hk j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hT.nonneg_eigenvalues hk j
    _ = _ := (hT.isSymmetric.re_trace_eq_sum_eigenvalues hk).symm

end HaarBilinear

open MeasureTheory InnerProductSpace
open scoped BigOperators ComplexConjugate

namespace HaarBilinear

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def momentOperator (μ : Measure Ω) (v : Ω → E) : E →L[ℂ] E :=
  ∫ x, rankOne ℂ (v x) (v x) ∂μ

theorem momentOperator_inner {v : Ω → E}
    (hInt : Integrable (fun x => rankOne ℂ (v x) (v x)) μ) (a b : E) :
    inner ℂ a (momentOperator μ v b) =
      ∫ x, inner ℂ a (v x) * inner ℂ (v x) b ∂μ := by
  unfold momentOperator
  have hApplied : Integrable (fun x => rankOne ℂ (v x) (v x) b) μ :=
    (ContinuousLinearMap.apply ℂ E b).integrable_comp hInt
  rw [ContinuousLinearMap.integral_apply hInt]
  change (innerSL ℂ a) (∫ x, rankOne ℂ (v x) (v x) b ∂μ) = _
  rw [← (innerSL ℂ a).integral_comp_comm hApplied]
  simp only [innerSL_apply_apply, inner_right_rankOne_apply]

theorem momentOperator_inner_self {v : Ω → E}
    (hInt : Integrable (fun x => rankOne ℂ (v x) (v x)) μ) (a : E) :
    inner ℂ a (momentOperator μ v a) = ((∫ x, ‖inner ℂ a (v x)‖ ^ 2 ∂μ) : ℝ) := by
  rw [momentOperator_inner hInt, ← integral_complex_ofReal]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change inner ℂ a (v x) * inner ℂ (v x) a = (‖inner ℂ a (v x)‖ ^ 2 : ℝ)
    rw [← inner_conj_symm (𝕜 := ℂ) (v x) a]
    simpa only [Complex.ofReal_pow] using Complex.mul_conj' (inner ℂ a (v x))

theorem momentOperator_positive {v : Ω → E}
    (hInt : Integrable (fun x => rankOne ℂ (v x) (v x)) μ) :
    (momentOperator μ v).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro a
  rw [← inner_conj_symm (𝕜 := ℂ) (momentOperator μ v a) a, momentOperator_inner_self hInt,
    Complex.conj_ofReal, RCLike.re_to_complex, Complex.ofReal_re]
  exact ⟨rfl, integral_nonneg fun _ => sq_nonneg _⟩

theorem momentOperator_trace {v : Ω → E}
    (hInt : Integrable (fun x => rankOne ℂ (v x) (v x)) μ) :
    LinearMap.trace ℂ E (momentOperator μ v).toLinearMap = ((∫ x, ‖v x‖ ^ 2 ∂μ) : ℝ) := by
  let tr : (E →L[ℂ] E) →L[ℂ] ℂ :=
    ((LinearMap.trace ℂ E).comp (ContinuousLinearMap.coeLM ℂ)).toContinuousLinearMap
  change tr (∫ x, rankOne ℂ (v x) (v x) ∂μ) = _
  rw [← tr.integral_comp_comm hInt, ← integral_complex_ofReal]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change LinearMap.trace ℂ E (rankOne ℂ (v x) (v x)).toLinearMap = _
    rw [trace_rankOne, inner_self_eq_norm_sq_to_K]
    norm_cast

theorem momentOperator_commutes {v : Ω → E}
    (hInt : Integrable (fun x => rankOne ℂ (v x) (v x)) μ) {S : Ω → Ω}
    (hS : Measurable S) (hmap : μ.map S = μ) (e : E ≃ₗᵢ[ℂ] E)
    (he : ∀ x, v (S x) = e (v x)) (b : E) :
    momentOperator μ v (e b) = e (momentOperator μ v b) := by
  apply ext_inner_left ℂ
  intro a'
  obtain ⟨a, rfl⟩ := e.surjective a'
  rw [e.inner_map_map, momentOperator_inner hInt, momentOperator_inner hInt]
  let g := fun x => inner ℂ (e a) (v x) * inner ℂ (v x) (e b)
  have hIntG : Integrable g μ := by
    have hApply : Integrable (fun x => rankOne ℂ (v x) (v x) (e b)) μ :=
      (ContinuousLinearMap.apply ℂ E (e b)).integrable_comp hInt
    simpa only [g, innerSL_apply_apply, inner_right_rankOne_apply] using
      (innerSL ℂ (e a)).integrable_comp hApply
  change (∫ x, g x ∂μ) = _
  calc
    _ = ∫ x, g x ∂μ.map S := by rw [hmap]
    _ = ∫ x, g (S x) ∂μ := integral_map hS.aemeasurable (by simpa only [hmap] using hIntG.aestronglyMeasurable)
    _ = _ := by simp only [g, he, e.inner_map_map]

end HaarBilinear

open MeasureTheory InnerProductSpace OMA.S_mo_97444
open scoped BigOperators Matrix

namespace HaarBilinear

private theorem re_inner_apply_of_eigenbasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {T : E →ₗ[ℂ] E}
    (hT : T.IsSymmetric) {k : ℕ} (hk : Module.finrank ℂ E = k) (x : E) :
    RCLike.re (inner ℂ x (T x)) =
      ∑ i, hT.eigenvalues hk i * ‖(hT.eigenvectorBasis hk).repr x i‖ ^ 2 := by
  let B := hT.eigenvectorBasis hk
  rw [← B.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change RCLike.re (B.repr (T x) i * star (B.repr x i)) = _
  have hEig : B.repr (T x) i = (hT.eigenvalues hk i : ℂ) * B.repr x i :=
    hT.eigenvectorBasis_apply_self_apply hk x i
  have hconj : B.repr x i * star (B.repr x i) = (‖B.repr x i‖ : ℂ) ^ 2 :=
    Complex.mul_conj' _
  rw [hEig, mul_assoc, hconj]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re, B]

/-- Applying the tensor eigenspace bound to a moment operator bounds the second
moment of each tested matrix coefficient. -/
theorem tensor_coefficient_moment_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n m : ℕ} (hmn : m ≤ n) {v : Ω → EuclideanSpace ℂ (TensorWords n m)}
    (hInt : Integrable (fun x => rankOne ℂ (v x) (v x)) μ)
    (hcomm : ∀ U : Square n, IsUnitary U → ∀ y,
      momentOperator μ v (WithLp.toLp 2 (tensorAction U (WithLp.ofLp y))) =
        WithLp.toLp 2 (tensorAction U (WithLp.ofLp (momentOperator μ v y))))
    (a : EuclideanSpace ℂ (TensorWords n m)) :
    (n.choose m : ℝ) * (∫ x, ‖inner ℂ a (v x)‖ ^ 2 ∂μ) ≤
      (∫ x, ‖v x‖ ^ 2 ∂μ) * ‖a‖ ^ 2 := by
  let E := EuclideanSpace ℂ (TensorWords n m)
  let T : E →ₗ[ℂ] E := (momentOperator μ v).toLinearMap
  have hT : T.IsPositive := momentOperator_positive hInt
  let B := hT.isSymmetric.eigenvectorBasis rfl
  have hInner : RCLike.re (inner ℂ a (T a)) = ∫ x, ‖inner ℂ a (v x)‖ ^ 2 ∂μ := by
    change RCLike.re (inner ℂ a (momentOperator μ v a)) = _
    rw [momentOperator_inner_self hInt, RCLike.re_to_complex, Complex.ofReal_re]
  have hTrace : RCLike.re (LinearMap.trace ℂ E T) = ∫ x, ‖v x‖ ^ 2 ∂μ := by
    change RCLike.re (LinearMap.trace ℂ E (momentOperator μ v).toLinearMap) = _
    rw [momentOperator_trace hInt, RCLike.re_to_complex, Complex.ofReal_re]
  have hNorm : ‖a‖ ^ 2 = ∑ i, ‖B.repr a i‖ ^ 2 := by
    rw [← B.repr.norm_map a, EuclideanSpace.norm_sq_eq]
  rw [← hInner, re_inner_apply_of_eigenbasis hT.isSymmetric rfl, ← hTrace, hNorm,
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (tensor_eigenvalue_mul_choose_le_trace hmn hT rfl hcomm i)
    (sq_nonneg _)

end HaarBilinear

open MeasureTheory

namespace HaarBilinear

private theorem pow_le_choose_of_le {n k : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (hbk : b * k ≤ ((n + 1 - k : ℕ) : ℝ)) :
    b ^ k ≤ (n.choose k : ℝ) := by
  have hfact : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by
    exact_mod_cast Nat.factorial_le_pow k
  have hpos : (0 : ℝ) < k.factorial := by positivity
  calc
    _ ≤ (((n + 1 - k : ℕ) : ℝ) ^ k) / k.factorial := by
      apply (le_div_iff₀ hpos).mpr
      calc
        _ ≤ b ^ k * (k : ℝ) ^ k := mul_le_mul_of_nonneg_left hfact (by positivity)
        _ = (b * k) ^ k := by rw [mul_pow]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hbk _
    _ ≤ _ := Nat.pow_le_choose k n

private theorem measureReal_zero_of_ae_notMem {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {s : Set Ω} (h : ∀ᵐ x ∂μ, x ∉ s) : μ.real s = 0 := by
  rw [ae_iff] at h
  have hz : μ s = 0 := by simpa using h
  simp [measureReal_def, hz]

private theorem integrable_pow_of_unit_interval {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hUnit : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ 1) (k : ℕ) : Integrable (fun x => f x ^ k) μ := by
  apply Integrable.of_bound (hf.pow_const k).aestronglyMeasurable 1
  filter_upwards [hUnit] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1 _)]
  exact pow_le_one₀ hx.1 hx.2

/-- The finite binomial moment bound implies an exponential upper tail for the
normalized random variable. -/
theorem tail_of_binomial_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hUnit : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ 1) (n : ℕ)
    (hMom : ∀ p : ℕ, 0 < p → 2 * p ≤ n →
      (n.choose (2 * p) : ℝ) * ∫ x, f x ^ (2 * p) ∂μ ≤ 1)
    {s : ℝ} (hs : 0 < s) :
    μ.real {x | s < f x} ≤ 2 * Real.exp (-(n : ℝ) * s / 32) := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    convert Real.add_one_le_exp (-(1 / 2 : ℝ)) using 1
    norm_num
  by_cases hs1 : s ≤ 1
  · by_cases hlarge : 16 ≤ (n : ℝ) * s
    · let p := ⌊(n : ℝ) * s / 8⌋₊
      have hpLo : (n : ℝ) * s / 16 ≤ (p : ℝ) := by
        have := Nat.lt_floor_add_one ((n : ℝ) * s / 8)
        dsimp [p]
        linarith
      have hpHi : (p : ℝ) ≤ (n : ℝ) * s / 8 := Nat.floor_le (by positivity)
      have hp : 0 < p := by
        exact_mod_cast (show (0 : ℝ) < p by linarith)
      let k := 2 * p
      have hk : (k : ℝ) ≤ (n : ℝ) * s / 4 := by
        simp only [k, Nat.cast_mul, Nat.cast_ofNat]
        linarith
      have hns : (n : ℝ) * s ≤ n := by nlinarith
      have hkN : k ≤ n := by exact_mod_cast (show (k : ℝ) ≤ n by linarith)
      have hbase : (2 / s) * (k : ℝ) ≤ ((n + 1 - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        rw [div_mul_eq_mul_div, div_le_iff₀ hs]
        nlinarith [mul_nonneg (sub_nonneg.mpr hk) hs.le]
      have hc := pow_le_choose_of_le (by positivity : 0 ≤ 2 / s) hbase
      let P := μ.real {x | s < f x}
      have hMarkov : s ^ k * P ≤ ∫ x, f x ^ k ∂μ := by
        have hpw : ∀ᵐ x ∂μ, 0 ≤ f x ^ k :=
          hUnit.mono fun _ hx => pow_nonneg hx.1 _
        apply le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity))
          (mul_meas_ge_le_integral_of_nonneg hpw (integrable_pow_of_unit_interval hf hUnit k) (s ^ k))
        intro x hx
        exact pow_le_pow_left₀ hs.le (le_of_lt hx) _
      have htwo : (2 : ℝ) ^ k * P ≤ 1 := calc
        _ = (2 / s) ^ k * (s ^ k * P) := by
          rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hs.ne']
        _ ≤ (n.choose k : ℝ) * (s ^ k * P) :=
          mul_le_mul_of_nonneg_right hc (mul_nonneg (by positivity) measureReal_nonneg)
        _ ≤ _ := (mul_le_mul_of_nonneg_left hMarkov (by positivity)).trans (hMom p hp hkN)
      calc
        _ ≤ (1 / 2 : ℝ) ^ k := by
          rw [div_pow, one_pow, le_div_iff₀ (by positivity), mul_comm P]
          exact htwo
        _ ≤ (Real.exp (-(1 / 2))) ^ k := pow_le_pow_left₀ (by norm_num) hhalf _
        _ ≤ _ := by
          rw [← Real.exp_nat_mul]
          apply le_trans (Real.exp_le_exp.mpr ?_) (le_mul_of_one_le_left (Real.exp_nonneg _) (by norm_num))
          simp only [k, Nat.cast_mul, Nat.cast_ofNat]
          linarith
    · refine measureReal_le_one.trans ?_
      calc
        (1 : ℝ) = 2 * (1 / 2) := by norm_num
        _ ≤ 2 * Real.exp (-(1 / 2 : ℝ)) := by linarith
        _ ≤ _ := by gcongr; linarith
  · have hzero : μ.real {x | s < f x} = 0 := by
      apply measureReal_zero_of_ae_notMem
      filter_upwards [hUnit] with x hx
      exact not_lt_of_ge (hx.2.trans (le_of_not_ge hs1))
    rw [hzero]
    positivity

/-- The same moment bound controls deviations of the squared normalized variable
around its mean. -/
theorem square_tail_of_binomial_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (hNonneg : ∀ x, 0 ≤ f x)
    (hUnit : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ 1) (n : ℕ)
    (hMom : ∀ p : ℕ, 0 < p → 2 * p ≤ n →
      (n.choose (2 * p) : ℝ) * ∫ x, f x ^ (2 * p) ∂μ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    μ.real {x | t < |f x ^ 2 - ∫ y, f y ^ 2 ∂μ|} ≤ 2 * Real.exp (-(n : ℝ) * t ^ 2 / 32) := by
  let M := ∫ x, f x ^ 2 ∂μ
  have hM : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  have hM1 : M ≤ 1 := by
    calc
      M ≤ ∫ _ : Ω, (1 : ℝ) ∂μ :=
        integral_mono_ae (integrable_pow_of_unit_interval hf hUnit 2) (integrable_const _)
          (hUnit.mono fun _ hx => pow_le_one₀ hx.1 hx.2)
      _ = 1 := by simp
  change μ.real {x | t < |f x ^ 2 - M|} ≤ _
  by_cases ht1 : t ≤ 1
  · by_cases hMt : M ≤ t
    · have hsub : {x | t < |f x ^ 2 - M|} ⊆ {x | Real.sqrt t < f x} := by
        intro x hx
        change t < |f x ^ 2 - M| at hx
        change Real.sqrt t < f x
        rw [Real.sqrt_lt ht.le (hNonneg x)]
        rcases lt_abs.mp hx with h | h <;> nlinarith [sq_nonneg (f x)]
      apply (measureReal_mono hsub).trans
        ((tail_of_binomial_moments hf hUnit n hMom (Real.sqrt_pos.2 ht)).trans ?_)
      have hsq : t ^ 2 ≤ t := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
      have hroot := hsq.trans (Real.le_sqrt_of_sq_le hsq)
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have h := mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      linarith
    · have hnt : (n : ℝ) * t ^ 2 ≤ 4 := by
        have hsq : t ^ 2 ≤ t := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
        by_cases hn : 4 ≤ n
        · have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
          have hbase : ((n : ℝ) / 4) * (2 : ℕ) ≤ ((n + 1 - 2 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
            push_cast
            linarith
          have hc := pow_le_choose_of_le (by positivity : 0 ≤ (n : ℝ) / 4) hbase
          have hq : (n : ℝ) / 4 ≤ ((n : ℝ) / 4) ^ 2 := by
            have hq1 : 1 ≤ (n : ℝ) / 4 := by linarith
            nlinarith [mul_le_mul_of_nonneg_right hq1 (show 0 ≤ (n : ℝ) / 4 by positivity)]
          have hmul : (n : ℝ) / 4 * M ≤ 1 := calc
            _ ≤ ((n : ℝ) / 4) ^ 2 * M := mul_le_mul_of_nonneg_right hq hM
            _ ≤ _ := (mul_le_mul_of_nonneg_right hc hM).trans (hMom 1 (by decide) (by omega))
          calc
            _ ≤ (n : ℝ) * M := mul_le_mul_of_nonneg_left (hsq.trans (le_of_not_ge hMt)) (by positivity)
            _ ≤ _ := by linarith
        · calc
            _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left (hsq.trans ht1) (by positivity)
            _ ≤ _ := by rw [mul_one]; exact_mod_cast (show n ≤ 4 by omega)
      refine measureReal_le_one.trans ?_
      have hExp := Real.add_one_le_exp (-(n : ℝ) * t ^ 2 / 32)
      linarith
  · have hzero : μ.real {x | t < |f x ^ 2 - M|} = 0 := by
      apply measureReal_zero_of_ae_notMem
      filter_upwards [hUnit] with x hx
      have hsq : f x ^ 2 ≤ 1 := pow_le_one₀ hx.1 hx.2
      have hb : |f x ^ 2 - M| ≤ 1 := abs_le.mpr ⟨by linarith [sq_nonneg (f x)], by linarith⟩
      exact not_lt_of_ge (hb.trans (le_of_not_ge ht1))
    rw [hzero]
    positivity

end HaarBilinear

open MeasureTheory OMA.S_mo_97444
open scoped Matrix

namespace HaarBilinear

noncomputable local instance instMeasurableHaarMomentTransfer {n : ℕ} : MeasurableSpace (Square n) :=
  OMA.S_mo_97444.matrixMeasurable n

/-- The binomial moment inequality for the normalized Haar bilinear form. -/
def HaarBinomialMoments : Prop :=
  ∀ (n : ℕ) (μ ν : Measure (Square n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    0 < n → IsHaar μ → IsHaar ν → ∀ (X Y : Square n) (same : Bool),
      let A := OMA.S_mo_97444.frobenius X * OMA.S_mo_97444.frobenius Y
      0 < A → ∀ p : ℕ, 0 < p → 2 * p ≤ n →
        (n.choose (2 * p) : ℝ) *
          ∫ Z, (‖bilinear X Y Z.1 Z.2‖ / A) ^ (2 * p) ∂couple μ ν same ≤ 1

/-- Binomial moment bounds suffice for both tails in the registered statement. -/
theorem full_bound_of_binomial_moments (hMom : HaarBinomialMoments) :
    type_of% @OMA.S_mo_97444.main := by
  refine ⟨1 / 32, by norm_num, ?_⟩
  intro n μ ν _ _ hn hμ hν X Y same
  let A := OMA.S_mo_97444.frobenius X * OMA.S_mo_97444.frobenius Y
  let law := couple μ ν same
  let F := fun Z : Square n × Square n => bilinear X Y Z.1 Z.2
  refine ⟨fun U V hU hV => bilinear_bound X Y U V hU hV, ?_⟩
  change 0 < A → ∀ t : ℝ, 0 < t →
    law.real {Z | t < ‖F Z - ∫ W, F W ∂law‖} ≤
      4 * Real.exp (-(1 / 32) * (n : ℝ) * t ^ 2 / A ^ 2) ∧
    law.real {Z | t < |‖F Z‖ ^ 2 - ∫ W, ‖F W‖ ^ 2 ∂law|} ≤
      2 * Real.exp (-(1 / 32) * (n : ℝ) * t ^ 2 / A ^ 4)
  intro hA t ht
  let f := fun Z => ‖F Z‖ / A
  have hF : Measurable F := measurable_bilinear X Y
  have hf : Measurable f := hF.norm.div_const A
  have hf0 (Z) : 0 ≤ f Z := div_nonneg (norm_nonneg _) hA.le
  have hNorm : ∀ᵐ Z ∂law, ‖F Z‖ ≤ A := by
    filter_upwards [couple_unitary hμ hν same] with Z hZ
    exact bilinear_bound X Y _ _ hZ.1 hZ.2
  have hUnit : ∀ᵐ Z ∂law, 0 ≤ f Z ∧ f Z ≤ 1 :=
    hNorm.mono fun Z hb => ⟨hf0 Z, (div_le_one hA).mpr hb⟩
  have : IsProbabilityMeasure law := couple_prob μ ν same
  have hM : ∀ p : ℕ, 0 < p → 2 * p ≤ n →
      (n.choose (2 * p) : ℝ) * ∫ Z, f Z ^ (2 * p) ∂law ≤ 1 :=
    hMom n μ ν hn hμ hν X Y same hA
  constructor
  · have hMean : ∫ Z, F Z ∂law = 0 := mean_zero_couple hμ X Y same
    simp only [hMean, sub_zero]
    by_cases htA : t ≤ A
    · have hSet : {Z | t < ‖F Z‖} = {Z | t / A < f Z} := by
        ext Z
        exact ((div_lt_div_iff_of_pos_right hA).symm)
      rw [hSet]
      have hscale : t / A ≤ 1 := (div_le_one hA).mpr htA
      have hsq : (t / A) ^ 2 ≤ t / A := by
        have hp := mul_nonneg (show 0 ≤ t / A by positivity) (sub_nonneg.mpr hscale)
        linarith
      have heq : -(n : ℝ) * (t / A) ^ 2 / 32 = -(1 / 32) * n * t ^ 2 / A ^ 2 := by
        ring
      calc
        _ ≤ 2 * Real.exp (-(n : ℝ) * (t / A) / 32) :=
          tail_of_binomial_moments hf hUnit n hM (div_pos ht hA)
        _ ≤ 2 * Real.exp (-(n : ℝ) * (t / A) ^ 2 / 32) := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          have := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
          linarith
        _ ≤ _ := by rw [heq]; linarith [Real.exp_nonneg (-(1 / 32) * (n : ℝ) * t ^ 2 / A ^ 2)]
    · have hsmall : ∀ᵐ Z ∂law, ¬t < ‖F Z‖ :=
        hNorm.mono fun _ hZ => not_lt_of_ge (hZ.trans (le_of_not_ge htA))
      have hz : law {Z | t < ‖F Z‖} = 0 := by
        simpa only [not_not] using ae_iff.mp hsmall
      simp only [measureReal_def, hz, ENNReal.toReal_zero]
      positivity
  · have hMean : (∫ Z, f Z ^ 2 ∂law) = (∫ Z, ‖F Z‖ ^ 2 ∂law) / A ^ 2 := by
      simp only [f, div_pow, integral_div]
    have hSet : {Z | t < |‖F Z‖ ^ 2 - ∫ W, ‖F W‖ ^ 2 ∂law|} =
        {Z | t / A ^ 2 < |f Z ^ 2 - ∫ W, f W ^ 2 ∂law|} := by
      ext Z
      change t < |‖F Z‖ ^ 2 - ∫ W, ‖F W‖ ^ 2 ∂law| ↔
        t / A ^ 2 < |f Z ^ 2 - ∫ W, f W ^ 2 ∂law|
      rw [hMean]
      simp only [f, div_pow, ← sub_div, abs_div, abs_of_pos (pow_pos hA 2)]
      exact (div_lt_div_iff_of_pos_right (pow_pos hA 2)).symm
    have heq : -(n : ℝ) * (t / A ^ 2) ^ 2 / 32 = -(1 / 32) * n * t ^ 2 / A ^ 4 := by
      ring
    rw [hSet]
    simpa only [heq] using square_tail_of_binomial_moments hf hf0 hUnit n hM
      (div_pos ht (pow_pos hA 2))

end HaarBilinear

open MeasureTheory OMA.S_mo_97444
open scoped BigOperators Matrix

namespace HaarBilinear

noncomputable local instance instMeasurableMixedTensorLaw {n : ℕ} : MeasurableSpace (Square n) :=
  OMA.S_mo_97444.matrixMeasurable n

theorem measurable_left_mul {n : ℕ} (W : Square n) :
    Measurable (fun U : Square n => W * U) := by
  have hEntry (i j : Fin n) : Measurable (fun U : Square n => U i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  simp only [Matrix.mul_apply]
  fun_prop

theorem haar_couple_map_left_mul {n : ℕ} {μ ν : Measure (Square n)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : IsHaar μ) (hν : IsHaar ν) (same : Bool)
    {W : Square n} (hW : IsUnitary W) :
    (couple μ ν same).map (Prod.map (fun U => W * U) (fun V => W * V)) =
      couple μ ν same := by
  let f := fun U : Square n => W * U
  have hf := measurable_left_mul W
  have hμ' : μ.map f = μ := hμ.2 W hW
  have hν' : ν.map f = ν := hν.2 W hW
  cases same
  · simp only [couple, Bool.false_eq_true, if_false]
    change (μ.prod ν).map (Prod.map f f) = μ.prod ν
    rw [← Measure.map_prod_map _ _ hf hf, hμ', hν']
  · simp only [couple, if_true]
    let diag := fun U : Square n => (U, U)
    have hdiag : Measurable diag := measurable_id.prodMk measurable_id
    change (μ.map diag).map (Prod.map f f) = μ.map diag
    rw [Measure.map_map (hf.prodMap hf) hdiag]
    change μ.map (diag ∘ f) = μ.map diag
    rw [← Measure.map_map hdiag hf, hμ']

def slotTensorMatrix {n m : ℕ} (A : Fin m → Square n) :
    Matrix (TensorWords n m) (TensorWords n m) ℂ :=
  fun x y => ∏ j, A j (x j) (y j)

theorem slotTensorMatrix_mul {n m : ℕ} (A B : Fin m → Square n) :
    slotTensorMatrix (fun j => A j * B j) = slotTensorMatrix A * slotTensorMatrix B := by
  classical
  ext x y
  simp only [slotTensorMatrix, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem slotTensorMatrix_conjTranspose {n m : ℕ} (A : Fin m → Square n) :
    slotTensorMatrix (fun j => (A j)ᴴ) = (slotTensorMatrix A)ᴴ := by
  ext x y
  simp only [slotTensorMatrix, Matrix.conjTranspose_apply, star_prod]

theorem slotTensorMatrix_unitary {n m : ℕ} (A : Fin m → Square n) (hA : ∀ j, IsUnitary (A j)) :
    (slotTensorMatrix A)ᴴ * slotTensorMatrix A = 1 := by
  rw [← slotTensorMatrix_conjTranspose, ← slotTensorMatrix_mul]
  have heq : (fun j => (A j)ᴴ * A j) = fun _ => (1 : Square n) := funext hA
  rw [heq]
  exact tensorMatrix_one m

private theorem unitary_matrix_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : Aᴴ * A = 1) (x : EuclideanSpace ℂ ι) :
    ‖Matrix.toLpLin 2 2 A x‖ = ‖x‖ := by
  have hi : inner ℂ (Matrix.toLpLin 2 2 A x) (Matrix.toLpLin 2 2 A x) = inner ℂ x x := by
    simp only [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct]
    rw [Matrix.star_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hA,
      Matrix.vecMul_one, dotProduct_comm]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) x, hi]

noncomputable def unitaryMatrixIsometry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : Aᴴ * A = 1) : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  let T : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
    ⟨Matrix.toLpLin 2 2 A, unitary_matrix_norm hA⟩
  LinearIsometryEquiv.ofSurjective T (LinearMap.injective_iff_surjective.mp T.injective)

theorem unitaryMatrixIsometry_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : Aᴴ * A = 1) (x : EuclideanSpace ℂ ι) :
    unitaryMatrixIsometry hA x = WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) := rfl

end HaarBilinear

open OMA.S_mo_97444
open scoped BigOperators Matrix

namespace HaarBilinear

abbrev PairWords (n p : ℕ) := Fin p → Fin n × Fin n
abbrev pairSlot {p : ℕ} (i : Fin 2) (r : Fin p) : Fin (2 * p) :=
  finProdFinEquiv (i, r)

def pairWordsEquiv (n p : ℕ) : TensorWords n (2 * p) ≃ PairWords n p where
  toFun w r := (w (pairSlot 0 r), w (pairSlot 1 r))
  invFun w i :=
    let ir := (finProdFinEquiv : Fin 2 × Fin p ≃ Fin (2 * p)).symm i
    if ir.1 = 0 then (w ir.2).1 else (w ir.2).2
  left_inv w := by
    funext i
    obtain ⟨⟨b, r⟩, rfl⟩ := (finProdFinEquiv : Fin 2 × Fin p ≃ Fin (2 * p)).surjective i
    fin_cases b <;> simp
  right_inv w := by
    funext r
    simp

def pairTensor {n p : ℕ} (X : Square n) (w : TensorWords n (2 * p)) : ℂ :=
  ∏ r, X (w (pairSlot 0 r)) (w (pairSlot 1 r))

def mixedSlots {n p : ℕ} (U V : Square n) (j : Fin (2 * p)) : Square n :=
  if ((finProdFinEquiv : Fin 2 × Fin p ≃ Fin (2 * p)).symm j).1 = 0 then U else V

private theorem prod_pairSlot {C : Type*} [CommMonoid C]
    {p : ℕ} (f : Fin (2 * p) → C) :
    (∏ j, f j) = ∏ r, f (pairSlot 0 r) * f (pairSlot 1 r) := by
  rw [← finProdFinEquiv.prod_comp f]
  simp only [Fintype.prod_prod_type_right, Fin.prod_univ_two]

theorem mixedTensorMatrix_apply {n p : ℕ} (U V : Square n) (x y : TensorWords n (2 * p)) :
    slotTensorMatrix (mixedSlots U V) x y =
      ∏ r, U (x (pairSlot 0 r)) (y (pairSlot 0 r)) * V (x (pairSlot 1 r)) (y (pairSlot 1 r)) := by
  unfold slotTensorMatrix
  rw [prod_pairSlot]
  simp [mixedSlots]

theorem mixedSlots_unitary {n p : ℕ} {U V : Square n} (hU : IsUnitary U) (hV : IsUnitary V)
    (j : Fin (2 * p)) : IsUnitary (mixedSlots U V j) := by
  unfold mixedSlots
  split
  · exact hU
  · exact hV

theorem mixedSlots_left_mul {n p : ℕ} (W U V : Square n) (j : Fin (2 * p)) :
    mixedSlots (W * U) (W * V) j = W * mixedSlots U V j := by
  unfold mixedSlots
  split <;> rfl

abbrev haarTensorSample {n p : ℕ} (Y : Square n) (U V : Square n) :
    EuclideanSpace ℂ (TensorWords n (2 * p)) :=
  WithLp.toLp 2 (slotTensorMatrix (mixedSlots U V) *ᵥ pairTensor Y)

abbrev haarTensorTest {n p : ℕ} (X : Square n) :
    EuclideanSpace ℂ (TensorWords n (2 * p)) :=
  WithLp.toLp 2 (star (pairTensor X))

private def oneCoefficient {n : ℕ} (X Y U V : Square n)
    (a b : Fin n × Fin n) : ℂ :=
  U a.1 b.1 * V a.2 b.2 * X a.1 a.2 * Y b.1 b.2

private theorem bilinear_pair_sum {n : ℕ} (X Y U V : Square n) :
    bilinear X Y U V = ∑ a, ∑ b, oneCoefficient X Y U V a b := by
  simp only [bilinear, oneCoefficient, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

private theorem coefficient_pow_pair_sum {n p : ℕ} (X Y U V : Square n) :
    (bilinear X Y U V) ^ p =
      ∑ a : PairWords n p, ∑ b : PairWords n p, ∏ r, oneCoefficient X Y U V (a r) (b r) := by
  rw [← Fin.prod_const p, bilinear_pair_sum, Fintype.prod_sum]
  simp_rw [Fintype.prod_sum]

theorem inner_haarTensorSample {n p : ℕ} (X Y U V : Square n) :
    inner ℂ (haarTensorTest (p := p) X) (haarTensorSample (p := p) Y U V) =
      (bilinear X Y U V) ^ p := by
  rw [EuclideanSpace.inner_toLp_toLp, star_star, dotProduct, coefficient_pow_pair_sum]
  rw [← (pairWordsEquiv n p).sum_comp (fun a =>
    ∑ b : PairWords n p, ∏ r, oneCoefficient X Y U V (a r) (b r))]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mulVec_apply, dotProduct, Finset.sum_mul,
    ← (pairWordsEquiv n p).sum_comp (fun b => ∏ r, oneCoefficient X Y U V (pairWordsEquiv n p a r) (b r))]
  apply Finset.sum_congr rfl
  intro b _
  rw [Matrix.row_apply, mixedTensorMatrix_apply]
  simp only [pairTensor, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro r _
  simp only [oneCoefficient, pairWordsEquiv, Equiv.coe_fn_mk]
  ring

theorem pairTensor_norm_sq {n p : ℕ} (X : Square n) :
    ‖WithLp.toLp 2 (pairTensor (p := p) X)‖ ^ 2 = (OMA.S_mo_97444.frobenius X ^ 2) ^ p := by
  have hFrob : OMA.S_mo_97444.frobenius X ^ 2 = ∑ a : Fin n × Fin n, ‖X a.1 a.2‖ ^ 2 := by
    unfold OMA.S_mo_97444.frobenius
    rw [Real.sq_sqrt (by positivity), Fintype.sum_prod_type]
  calc
    _ = ∑ w : TensorWords n (2 * p), ∏ r, ‖X (w (pairSlot 0 r)) (w (pairSlot 1 r))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      apply Finset.sum_congr rfl
      intro w _
      change ‖pairTensor X w‖ ^ 2 = _
      rw [pairTensor, Complex.norm_prod, Finset.prod_pow]
    _ = ∑ w : PairWords n p, ∏ r, ‖X (w r).1 (w r).2‖ ^ 2 :=
      Fintype.sum_equiv (pairWordsEquiv n p) _ _ fun _ => rfl
    _ = ∏ _ : Fin p, ∑ a : Fin n × Fin n, ‖X a.1 a.2‖ ^ 2 :=
      (Fintype.prod_sum (fun (_ : Fin p) (a : Fin n × Fin n) => ‖X a.1 a.2‖ ^ 2)).symm
    _ = _ := by simp only [← hFrob, Fin.prod_const]

end HaarBilinear

open OMA.S_mo_97444 MeasureTheory InnerProductSpace
open scoped BigOperators Matrix

namespace HaarBilinear

noncomputable local instance instMeasurableHaarMomentProof {n : ℕ} : MeasurableSpace (Square n) :=
  OMA.S_mo_97444.matrixMeasurable n

private theorem measurable_haarTensorSample {n p : ℕ} (Y : Square n) :
    Measurable (fun Z : Square n × Square n => haarTensorSample (p := p) Y Z.1 Z.2) := by
  have ht : Continuous (WithLp.toLp 2 : (TensorWords n (2 * p) → ℂ) →
      EuclideanSpace ℂ (TensorWords n (2 * p))) := PiLp.continuous_toLp 2 (fun _ => ℂ)
  apply ht.measurable.comp
  apply measurable_pi_iff.mpr
  intro w
  have hEntry (i j : Fin n) : Measurable (fun U : Square n => U i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hU (i j : Fin n) : Measurable (fun Z : Square n × Square n => Z.1 i j) :=
    (hEntry i j).comp measurable_fst
  have hV (i j : Fin n) : Measurable (fun Z : Square n × Square n => Z.2 i j) :=
    (hEntry i j).comp measurable_snd
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, mixedTensorMatrix_apply]
  fun_prop

private theorem continuous_rankOne_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    Continuous (fun x : E => rankOne ℂ x x) :=
  ((ContinuousLinearMap.smulRightL ℂ E E).continuous.comp (innerSL ℂ).continuous).clm_apply
    continuous_id

private theorem norm_sq_haarTensorTest {n p : ℕ} (X : Square n) :
    ‖haarTensorTest (p := p) X‖ ^ 2 = (OMA.S_mo_97444.frobenius X ^ 2) ^ p := by
  rw [← pairTensor_norm_sq (p := p) X]
  simp only [EuclideanSpace.norm_sq_eq, Pi.star_apply, norm_star]

private theorem norm_sq_haarTensorSample {n p : ℕ} (Y U V : Square n)
    (hU : IsUnitary U) (hV : IsUnitary V) :
    ‖haarTensorSample (p := p) Y U V‖ ^ 2 = (OMA.S_mo_97444.frobenius Y ^ 2) ^ p := by
  have h := slotTensorMatrix_unitary (mixedSlots U V) (mixedSlots_unitary (p := p) hU hV)
  change ‖WithLp.toLp 2 (slotTensorMatrix (mixedSlots U V) *ᵥ pairTensor Y)‖ ^ 2 = _
  rw [← unitaryMatrixIsometry_apply h, LinearIsometryEquiv.norm_map, pairTensor_norm_sq]

private theorem HaarTensorSample_left_mul {n p : ℕ} (Y W U V : Square n) :
    haarTensorSample (p := p) Y (W * U) (W * V) =
      WithLp.toLp 2 (tensorAction W (WithLp.ofLp (haarTensorSample (p := p) Y U V))) := by
  rw [← tensorMatrix_mulVec]
  have heq : mixedSlots (p := p) (W * U) (W * V) = fun j => W * mixedSlots U V j :=
    funext (mixedSlots_left_mul W U V)
  change WithLp.toLp 2 (slotTensorMatrix (mixedSlots (W * U) (W * V)) *ᵥ pairTensor Y) =
    WithLp.toLp 2 (tensorMatrix (2 * p) W *ᵥ (slotTensorMatrix (mixedSlots U V) *ᵥ pairTensor Y))
  rw [heq, slotTensorMatrix_mul, Matrix.mulVec_mulVec]
  rfl

theorem haar_binomial_moments : HaarBinomialMoments := by
  intro n μ ν _ _ _ hμ hν X Y same A hA p _ hp
  let law := couple μ ν same
  let v := fun Z : Square n × Square n => haarTensorSample (p := p) Y Z.1 Z.2
  let a := haarTensorTest (p := p) X
  let q := (OMA.S_mo_97444.frobenius Y ^ 2) ^ p
  have : IsProbabilityMeasure law := couple_prob μ ν same
  have hNorm : ∀ᵐ Z ∂law, ‖v Z‖ ^ 2 = q := by
    filter_upwards [couple_unitary hμ hν same] with Z hZ
    exact norm_sq_haarTensorSample Y _ _ hZ.1 hZ.2
  have hInt : Integrable (fun Z => rankOne ℂ (v Z) (v Z)) law := by
    apply Integrable.of_bound (continuous_rankOne_self.measurable.comp
      (measurable_haarTensorSample (p := p) Y)).aestronglyMeasurable q
    filter_upwards [hNorm] with Z hZ
    change ‖rankOne ℂ (v Z) (v Z)‖ ≤ q
    rw [norm_rankOne, ← pow_two, hZ]
  have hComm (W : Square n) (hW : IsUnitary W) (y : EuclideanSpace ℂ (TensorWords n (2 * p))) :
      momentOperator law v (WithLp.toLp 2 (tensorAction W (WithLp.ofLp y))) =
        WithLp.toLp 2 (tensorAction W (WithLp.ofLp (momentOperator law v y))) := by
    let e := unitaryMatrixIsometry (tensorMatrix_unitary (2 * p) hW)
    have he (x) : e x = WithLp.toLp 2 (tensorAction W (WithLp.ofLp x)) := by
      rw [unitaryMatrixIsometry_apply, tensorMatrix_mulVec]
    rw [← he, ← he]
    have hf := measurable_left_mul W
    apply momentOperator_commutes hInt (hf.prodMap hf) (haar_couple_map_left_mul hμ hν same hW) e
    intro Z
    rw [he]
    exact HaarTensorSample_left_mul Y W Z.1 Z.2
  have hBound := tensor_coefficient_moment_le hp hInt hComm a
  have hSample : (∫ Z, ‖v Z‖ ^ 2 ∂law) = q := by
    rw [integral_congr_ae hNorm]
    simp
  have hInner (Z : Square n × Square n) :
      ‖inner ℂ a (v Z)‖ ^ 2 = ‖bilinear X Y Z.1 Z.2‖ ^ (2 * p) := by
    change ‖inner ℂ (haarTensorTest (p := p) X) (haarTensorSample (p := p) Y Z.1 Z.2)‖ ^ 2 = _
    rw [inner_haarTensorSample, norm_pow, ← pow_mul, mul_comm p 2]
  simp only [hSample, hInner] at hBound
  have hAeq : q * ‖a‖ ^ 2 = A ^ (2 * p) := by
    change q * ‖haarTensorTest (p := p) X‖ ^ 2 = _
    rw [norm_sq_haarTensorTest, pow_mul]
    simp only [A, q, mul_pow]
    ring
  have hBound' : (n.choose (2 * p) : ℝ) *
      (∫ Z, ‖bilinear X Y Z.1 Z.2‖ ^ (2 * p) ∂law) ≤ A ^ (2 * p) := hBound.trans_eq hAeq
  calc
    _ = ((n.choose (2 * p) : ℝ) *
          (∫ Z, ‖bilinear X Y Z.1 Z.2‖ ^ (2 * p) ∂law)) / A ^ (2 * p) := by
      simp only [law, div_pow, integral_div, mul_div_assoc]
    _ ≤ A ^ (2 * p) / A ^ (2 * p) := div_le_div_of_nonneg_right hBound' (by positivity)
    _ = 1 := div_self (pow_ne_zero _ hA.ne')

end HaarBilinear

theorem OMA.solution : type_of% @OMA.S_mo_97444.main := by
  exact HaarBilinear.full_bound_of_binomial_moments HaarBilinear.haar_binomial_moments
