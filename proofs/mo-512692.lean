import OMAStatements.S_mo_512692
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Prod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Fintype.CardEmbedding

namespace OMA.S_mo_512692

open scoped BigOperators

private def modelEquiv {K : Type*} : Model K ≃ BinaryForm K 3 × BinaryForm K 6 where
  toFun M := (M.h, M.f)
  invFun p := ⟨p.1, p.2⟩
  left_inv := by intro M; cases M; rfl
  right_inv := by intro p; cases p; rfl

theorem classCount_le_models {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Fintype L]
    (ι : ZMod p →+* L) (a₁ a₂ : ℤ) :
    classCount ι a₁ a₂ ≤ p ^ 11 := by
  classical
  let : Fintype (Model (ZMod p)) := Fintype.ofEquiv _ modelEquiv.symm
  have : Finite (WeilModels ι a₁ a₂) :=
    Finite.of_injective (fun M : WeilModels ι a₁ a₂ => M.val) Subtype.val_injective
  calc
    classCount ι a₁ a₂ ≤ Nat.card (WeilModels ι a₁ a₂) := by
      unfold classCount
      exact Nat.card_le_card_of_surjective (Quot.mk _) Quot.mk_surjective
    _ ≤ Nat.card (Model (ZMod p)) := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = p ^ 11 := by
      rw [Nat.card_congr modelEquiv, Nat.card_prod]
      simp [BinaryForm, Nat.card_eq_fintype_card, ZMod.card, ← pow_add]

theorem two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  change ((2 : ℕ) : ZMod p) ≠ 0
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  intro hp
  exact ((Nat.dvd_prime Nat.prime_two).mp hp).elim
    (fun h => (Fact.out : p.Prime).ne_one h) hp₂

private abbrev SquareRoots (K : Type*) [Field K] (a : K) := {y : K // y ^ 2 = a}

theorem card_squareRoots_eq_character {K : Type*} [Field K] [Fintype K]
    (h₂ : (2 : K) ≠ 0) (a : K) :
    (Nat.card (SquareRoots K a) : ℤ) = 1 + quadraticCharacter K a := by
  classical
  by_cases ha : a = 0
  · subst a
    have hc : Nat.card (SquareRoots K 0) = 1 := by
      apply Nat.card_eq_one_iff_unique.mpr
      refine ⟨⟨fun a b => ?_⟩, ⟨⟨0, by simp⟩⟩⟩
      apply Subtype.ext
      have h (y : SquareRoots K 0) : y.val = 0 := by
        by_contra hy
        exact (pow_ne_zero _ hy) y.property
      exact (h a).trans (h b).symm
    rw [hc]
    simp [quadraticCharacter]
  · by_cases hs : ∃ y : K, y ^ 2 = a
    · obtain ⟨y, hy⟩ := hs
      have hy0 : y ≠ 0 := by
        intro h
        apply ha
        simp [h] at hy
        exact hy.symm
      have hneq : y ≠ -y := by
        intro h
        apply mul_ne_zero h₂ hy0
        rw [two_mul, ← eq_neg_iff_add_eq_zero]
        exact h
      let positive : SquareRoots K a := ⟨y, hy⟩
      let negative : SquareRoots K a := ⟨-y, by simpa using hy⟩
      let f (b : Bool) : SquareRoots K a := if b then positive else negative
      have hf : Function.Bijective f := by
        constructor
        · intro v w h
          cases v <;> cases w <;> try rfl
          · exact (hneq (congrArg Subtype.val h).symm).elim
          · exact (hneq (congrArg Subtype.val h)).elim
        · intro z
          rcases eq_or_eq_neg_of_sq_eq_sq z.val y (z.property.trans hy.symm) with hz | hz
          · exact ⟨true, Subtype.ext hz.symm⟩
          · exact ⟨false, Subtype.ext hz.symm⟩
      have hc : Nat.card (SquareRoots K a) = 2 := by
        rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card]
        rfl
      rw [hc]
      simp [quadraticCharacter, ha, show ∃ z : K, z ^ 2 = a from ⟨y, hy⟩]
    · have : IsEmpty (SquareRoots K a) := ⟨fun y => hs ⟨y.val, y.property⟩⟩
      simp [quadraticCharacter, ha, hs]

theorem evalForm_zero {K L : Type*} [Field K] [Field L] {d : ℕ}
    (ι : K →+* L) (x z : L) :
    evalForm ι (0 : BinaryForm K d) x z = 0 := by
  simp [evalForm]

theorem pointCount_pure_eq_characterSum {K L : Type*} [Field K] [Field L] [Fintype L]
    (ι : K →+* L) (h₂ : (2 : L) ≠ 0) (f : BinaryForm K 6) :
    (pointCount ι (⟨0, f⟩ : Model K) : ℤ) = (Fintype.card L : ℤ) + 1 + characterSum ι f := by
  classical
  have hcount (x z : L) :
      (Nat.card {y : L // equation ι (⟨0, f⟩ : Model K) x z y = 0} : ℤ) =
        1 + quadraticCharacter L (evalForm ι f x z) := by
    have h (y : L) :
        equation ι (⟨0, f⟩ : Model K) x z y = 0 ↔ y ^ 2 = evalForm ι f x z := by
      simp [equation, evalForm_zero, sub_eq_zero]
    have he : {y : L // equation ι (⟨0, f⟩ : Model K) x z y = 0} ≃
        SquareRoots L (evalForm ι f x z) := Equiv.subtypeEquivRight h
    rw [Nat.card_congr he]
    exact card_squareRoots_eq_character h₂ _
  unfold pointCount characterSum
  push_cast
  simp_rw [hcount]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

end OMA.S_mo_512692

namespace OMA.S_mo_512692

open scoped BigOperators

private def formEvaluation {K L : Type*} [Semiring K] [Semiring L] {d : ℕ}
    (ι : K →+* L) (w : Fin (d + 1) → L) : (Fin (d + 1) → K) →+ L where
  toFun f := ∑ i, ι (f i) * w i
  map_zero' := by simp
  map_add' f g := by simp [add_mul, Finset.sum_add_distrib]

private def squareIndex (i j : Fin 4) : Fin 7 := ⟨i.val + j.val, by omega⟩

def squareForm {K : Type*} [Field K] (h : BinaryForm K 3) : BinaryForm K 6 :=
  ∑ i : Fin 4, ∑ j : Fin 4, fun k =>
    if k = squareIndex i j then h i * h j else 0

private theorem squareForm_weighted_eval {K L : Type*} [Field K] [CommSemiring L]
    (ι : K →+* L) (w : Fin 7 → L) (h : BinaryForm K 3) :
    formEvaluation ι w (squareForm h) =
      ∑ i : Fin 4, ∑ j : Fin 4, ι (h i) * ι (h j) * w (squareIndex i j) := by
  classical
  simp only [squareForm, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [formEvaluation, apply_ite, ite_mul, Finset.sum_ite_eq']

theorem evalForm_square {K L : Type*} [Field K] [Field L] (ι : K →+* L)
    (h : BinaryForm K 3) (x z : L) :
    evalForm ι (squareForm h) x z = (evalForm ι h x z) ^ 2 := by
  have hEval : ∀ (d : ℕ) (f : BinaryForm K d),
      evalForm ι f x z = formEvaluation ι (fun i : Fin (d + 1) => x ^ i.val * z ^ (d - i.val)) f := by
    intro d f
    simp [evalForm, formEvaluation, mul_assoc]
  rw [hEval, squareForm_weighted_eval, pow_two]
  simp only [evalForm, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change ι (h i) * ι (h j) * (x ^ (i.val + j.val) * z ^ (6 - (i.val + j.val))) = _
  rw [show 6 - (i.val + j.val) = (3 - i.val) + (3 - j.val) by omega, pow_add, pow_add]
  ring

def completedForm {K : Type*} [Field K] (M : Model K) : BinaryForm K 6 :=
  (fun j => 4 * M.f j) + squareForm M.h

theorem evalForm_completed {K L : Type*} [Field K] [Field L] (ι : K →+* L)
    (M : Model K) (x z : L) :
    evalForm ι (completedForm M) x z =
      4 * evalForm ι M.f x z + (evalForm ι M.h x z) ^ 2 := by
  have hEval : ∀ f : BinaryForm K 6,
      evalForm ι f x z = formEvaluation ι (fun i : Fin 7 => x ^ i.val * z ^ (6 - i.val)) f := by
    intro f
    simp [evalForm, formEvaluation, mul_assoc]
  rw [completedForm, hEval, map_add, ← hEval (fun j => 4 * M.f j),
    ← hEval (squareForm M.h), evalForm_square]
  congr 1
  have hFour : ι (4 : K) = (4 : L) := map_ofNat ι 4
  simp [evalForm, map_mul, Finset.mul_sum, mul_assoc, hFour]

theorem isomorphic_completed {K : Type*} [Field K] (M : Model K) (h₂ : (2 : K) ≠ 0) :
    Isomorphic M (⟨0, completedForm M⟩ : Model K) := by
  refine ⟨1, 0, 0, 1, 2, by simp, h₂, M.h, ?_⟩
  intro x z
  simp only [map_one, map_zero, map_ofNat, one_mul, zero_mul, zero_add, add_zero]
  have hZero : evalForm (algebraMap K (AlgebraicClosure K)) (0 : BinaryForm K 3) x z = 0 := by
    simp [evalForm]
  rw [hZero, evalForm_completed]
  constructor <;> ring

private noncomputable def completedFiberEquiv {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (h₂ : (2 : L) ≠ 0) (M : Model K) (x z : L) :
    {y : L // equation ι M x z y = 0} ≃
      {y : L // equation ι (⟨0, completedForm M⟩ : Model K) x z y = 0} := by
  let H := evalForm ι M.h x z
  let F := evalForm ι M.f x z
  have hOld (y : L) : equation ι M x z y = y ^ 2 + H * y - F := rfl
  have hNew (y : L) : equation ι (⟨0, completedForm M⟩ : Model K) x z y =
      y ^ 2 - (4 * F + H ^ 2) := by
    have hz : evalForm ι (0 : BinaryForm K 3) x z = 0 := by simp [evalForm]
    simp [equation, hz, evalForm_completed, F, H]
  refine
    { toFun := fun y => ⟨2 * y.val + H, ?_⟩
      invFun := fun y => ⟨(y.val - H) / 2, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hy := y.property
    rw [hOld] at hy
    rw [hNew]
    linear_combination 4 * hy
  · have hy := y.property
    rw [hNew] at hy
    rw [hOld]
    field_simp
    linear_combination hy
  · intro y
    apply Subtype.ext
    change (2 * y.val + H - H) / 2 = y.val
    field_simp
    ring
  · intro y
    apply Subtype.ext
    change 2 * ((y.val - H) / 2) + H = y.val
    field_simp
    ring

theorem pointCount_eq_completed {K L : Type*} [Field K] [Field L] [Fintype L]
    (ι : K →+* L) (h₂ : (2 : L) ≠ 0) (M : Model K) :
    pointCount ι M = pointCount ι (⟨0, completedForm M⟩ : Model K) := by
  unfold pointCount
  have h (x z : L) := Nat.card_congr (completedFiberEquiv ι h₂ M x z)
  simp_rw [h]

noncomputable def affineForm {K L : Type*} [Field K] [Field L] {d : ℕ}
    (ι : K →+* L) (rev : Bool) (f : BinaryForm K d) : Polynomial L :=
  formEvaluation (Polynomial.C.comp ι)
    (fun i : Fin (d + 1) => Polynomial.X ^ (if rev then d - i.val else i.val)) f

theorem affineForm_false {K L : Type*} [Field K] [Field L] {d : ℕ}
    (ι : K →+* L) (f : BinaryForm K d) :
    affineForm ι false f = ∑ i, Polynomial.C (ι (f i)) * Polynomial.X ^ i.val := by
  simp [affineForm, formEvaluation]

private theorem affineForm_square {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (rev : Bool) (h : BinaryForm K 3) :
    affineForm ι rev (squareForm h) = (affineForm ι rev h) ^ 2 := by
  unfold affineForm
  rw [squareForm_weighted_eval, pow_two]
  simp only [formEvaluation, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_mul_sum, RingHom.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hpow : (if rev then 6 - (squareIndex i j).val else (squareIndex i j).val) =
      (if rev then 3 - i.val else i.val) + (if rev then 3 - j.val else j.val) := by
    cases rev <;> simp [squareIndex]
    omega
  rw [hpow, pow_add]
  ring

private theorem affineForm_completed {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (rev : Bool) (M : Model K) :
    affineForm ι rev (completedForm M) =
      Polynomial.C (4 : L) * affineForm ι rev M.f + (affineForm ι rev M.h) ^ 2 := by
  have h : affineForm ι rev (fun j => 4 * M.f j) = Polynomial.C (4 : L) * affineForm ι rev M.f := by
    have hFour : ι (4 : K) = (4 : L) := map_ofNat ι 4
    simp [affineForm, formEvaluation, map_mul, Finset.mul_sum, mul_assoc, hFour]
  unfold completedForm affineForm at *
  rw [map_add, h]
  exact congrArg (fun p => Polynomial.C (4 : L) *
    formEvaluation (Polynomial.C.comp ι) (fun i : Fin 7 =>
      Polynomial.X ^ (if rev then 6 - i.val else i.val)) M.f + p)
    (affineForm_square ι rev M.h)

theorem affineForm_eval {K L : Type*} [Field K] [Field L] {d : ℕ}
    (ι : K →+* L) (rev : Bool) (f : BinaryForm K d) (x : L) :
    (affineForm ι rev f).eval x = if rev then evalForm ι f 1 x else evalForm ι f x 1 := by
  cases rev <;> simp [affineForm, formEvaluation, evalForm, Polynomial.eval_finsetSum]

theorem affineForm_derivative_eval {K L : Type*} [Field K] [Field L] {d : ℕ}
    (ι : K →+* L) (rev : Bool) (f : BinaryForm K d) (x : L) :
    (affineForm ι rev f).derivative.eval x =
      if rev then derivativeZ ι f 1 x else derivativeX ι f x 1 := by
  unfold affineForm
  simp only [formEvaluation, AddMonoidHom.coe_mk, ZeroHom.coe_mk, RingHom.comp_apply,
    Polynomial.derivative_sum, Polynomial.derivative_C_mul_X_pow, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  cases rev <;>
    simp [derivativeX, derivativeZ, mul_comm, mul_left_comm]

private theorem derivative_completed {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (r : Bool) (M : Model K) (x : L) :
    (if r then derivativeZ ι (completedForm M) 1 x else derivativeX ι (completedForm M) x 1) =
      4 * (if r then derivativeZ ι M.f 1 x else derivativeX ι M.f x 1) +
        2 * (if r then evalForm ι M.h 1 x else evalForm ι M.h x 1) *
          (if r then derivativeZ ι M.h 1 x else derivativeX ι M.h x 1) := by
  rw [← affineForm_derivative_eval, ← affineForm_derivative_eval ι r M.f,
    ← affineForm_derivative_eval ι r M.h, ← affineForm_eval, affineForm_completed,
    Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_pow]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Nat.cast_two, Nat.reduceSub, pow_one]

private theorem nonsingular_after_completion {L : Type*} [Field L] (h₂ : (2 : L) ≠ 0)
    {H F Hₓ Fₓ y : L} (hnew : y ^ 2 - (4 * F + H ^ 2) = 0)
    (hprev : ∀ v : L, v ^ 2 + H * v - F = 0 →
      2 * v + H ≠ 0 ∨ Hₓ * v - Fₓ ≠ 0) :
    2 * y ≠ 0 ∨ -(4 * Fₓ + 2 * H * Hₓ) ≠ 0 := by
  by_cases hy : y = 0
  · subst y
    right
    intro hd
    have hv : (-H / 2) ^ 2 + H * (-H / 2) - F = 0 := by
      field_simp
      linear_combination hnew
    rcases hprev (-H / 2) hv with hh | hh
    · apply hh
      field_simp
      ring
    · apply hh
      field_simp
      have hFactor : (2 : L) * (-(Hₓ * H) - 2 * Fₓ) = 0 := by
        linear_combination hd
      have hZero := (mul_eq_zero.mp hFactor).resolve_left h₂
      linear_combination hZero
  · exact Or.inl (mul_ne_zero h₂ hy)

theorem isSmooth_completed {K : Type*} [Field K] (M : Model K) (h₂ : (2 : K) ≠ 0)
    (hM : IsSmooth M) : IsSmooth (⟨0, completedForm M⟩ : Model K) := by
  let ι : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  have h₂' : (2 : AlgebraicClosure K) ≠ 0 := by
    have hMap : ι (2 : K) = (2 : AlgebraicClosure K) := by norm_cast
    rw [← hMap]
    exact (map_ne_zero ι).2 h₂
  have hE (x z y : AlgebraicClosure K) :
      equation ι (⟨0, completedForm M⟩ : Model K) x z y =
        y ^ 2 - (4 * evalForm ι M.f x z + evalForm ι M.h x z ^ 2) := by
    have hz : evalForm ι (0 : BinaryForm K 3) x z = 0 := by simp [evalForm]
    simp [equation, hz, evalForm_completed]
  constructor
  · intro x y hy
    change equation ι (⟨0, completedForm M⟩ : Model K) x 1 y = 0 at hy
    rw [hE] at hy
    have h := nonsingular_after_completion h₂' hy (fun v hv => hM.1 x v hv)
    have hD := derivative_completed ι false M x
    simp at hD
    have hZ : evalForm ι (0 : BinaryForm K 3) x 1 = 0 := by simp [evalForm]
    have hDZ : derivativeX ι (0 : BinaryForm K 3) x 1 = 0 := by simp [derivativeX]
    change 2 * y + evalForm ι (0 : BinaryForm K 3) x 1 ≠ 0 ∨
      derivativeX ι (0 : BinaryForm K 3) x 1 * y - derivativeX ι (completedForm M) x 1 ≠ 0
    simpa [hZ, hDZ, hD] using h
  · intro z y hy
    change equation ι (⟨0, completedForm M⟩ : Model K) 1 z y = 0 at hy
    rw [hE] at hy
    have h := nonsingular_after_completion h₂' hy (fun v hv => hM.2 z v hv)
    have hD := derivative_completed ι true M z
    simp at hD
    have hZ : evalForm ι (0 : BinaryForm K 3) 1 z = 0 := by simp [evalForm]
    have hDZ : derivativeZ ι (0 : BinaryForm K 3) 1 z = 0 := by simp [derivativeZ]
    change 2 * y + evalForm ι (0 : BinaryForm K 3) 1 z ≠ 0 ∨
      derivativeZ ι (0 : BinaryForm K 3) 1 z * y - derivativeZ ι (completedForm M) 1 z ≠ 0
    simpa [hZ, hDZ, hD] using h

end OMA.S_mo_512692

namespace OMA.S_mo_512692

theorem completed_witness_of_weil {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Fintype L]
    (ι : ZMod p →+* L) (hcard : Fintype.card L = p ^ 2) (hp₂ : p ≠ 2) (t : ℤ)
    (M : Model (ZMod p)) (hM : IsSmooth M)
    (hWeil : HasWeilCoefficients ι 0 (2 * (p : ℤ) - t ^ 2) M) :
    ∃ f : BinaryForm (ZMod p) 6, IsSmooth (⟨0, f⟩ : Model (ZMod p)) ∧
      Isomorphic M ⟨0, f⟩ ∧ characterSum (RingHom.id (ZMod p)) f = 0 ∧
      characterSum ι f = 4 * (p : ℤ) - 2 * t ^ 2 := by
  have h₂ := two_ne_zero_zmod hp₂
  have h₂L : (2 : L) ≠ 0 := by
    have hMap : ι (2 : ZMod p) = (2 : L) := map_ofNat ι 2
    rw [← hMap]
    exact (map_ne_zero ι).2 h₂
  obtain ⟨hbase, hquad⟩ := hWeil
  refine ⟨completedForm M, isSmooth_completed M h₂ hM, isomorphic_completed M h₂, ?_, ?_⟩
  · have hpoint := pointCount_pure_eq_characterSum (RingHom.id (ZMod p)) h₂ (completedForm M)
    rw [pointCount_eq_completed (RingHom.id (ZMod p)) h₂ M] at hbase
    linarith
  · have hpoint := pointCount_pure_eq_characterSum ι h₂L (completedForm M)
    rw [pointCount_eq_completed ι h₂L M, ZMod.card] at hquad
    rw [hcard] at hpoint
    push_cast at hpoint
    linarith

end OMA.S_mo_512692

namespace OMA.S_mo_512692

namespace ProjectiveCharts

variable {L : Type*} [Field L]

def representative : Option L → L × L
  | some x => (x, 1)
  | none => (1, 0)

theorem representative_ne_zero (q : Option L) : representative q ≠ 0 := by
  cases q <;> simp [representative, Prod.ext_iff]

noncomputable def normalize (v : L × L) : Option L := by
  classical
  exact if v.2 = 0 then none else some (v.1 / v.2)

noncomputable def scale (v : L × L) : L := by
  classical
  exact if v.2 = 0 then v.1 else v.2

theorem normalize_representative (q : Option L) : normalize (representative q) = q := by
  cases q <;> simp [normalize, representative]

theorem scale_ne_zero {v : L × L} (h : v ≠ 0) : scale v ≠ 0 := by
  rcases v with ⟨x, z⟩
  by_cases hz : z = 0
  · simp [scale, hz, Prod.ext_iff] at h ⊢
    exact h
  · simp [scale, hz]

theorem scale_representative_normalize {v : L × L} (h : v ≠ 0) :
    scale v • representative (normalize v) = v := by
  rcases v with ⟨x, z⟩
  by_cases hz : z = 0
  · simp [scale, normalize, hz, representative]
  · simp [scale, normalize, hz, representative, Prod.ext_iff]
    field_simp

theorem normalize_smul {u : L} (hu : u ≠ 0) (v : L × L) :
    normalize (u • v) = normalize v := by
  rcases v with ⟨x, z⟩
  by_cases hz : z = 0
  · simp [normalize, hz]
  · simp [normalize, hz, mul_ne_zero hu hz]
    field_simp

theorem map_representative_ne_zero (e : (L × L) ≃ₗ[L] (L × L)) (q : Option L) :
    e (representative q) ≠ 0 := by
  rw [← e.map_zero, ne_eq, e.injective.eq_iff]
  exact representative_ne_zero q

noncomputable def permute (e : (L × L) ≃ₗ[L] (L × L)) : Option L ≃ Option L where
  toFun q := normalize (e (representative q))
  invFun q := normalize (e.symm (representative q))
  left_inv q := by
    have he := map_representative_ne_zero e q
    have hs := scale_representative_normalize he
    have h := congrArg e.symm hs
    rw [e.symm.map_smul, e.symm_apply_apply] at h
    change normalize (e.symm (representative (normalize (e (representative q))))) = q
    rw [← normalize_smul (scale_ne_zero he), h, normalize_representative]
  right_inv q := by
    have he := map_representative_ne_zero e.symm q
    have hs := scale_representative_normalize he
    have h := congrArg e hs
    rw [e.map_smul, e.apply_symm_apply] at h
    change normalize (e (representative (normalize (e.symm (representative q))))) = q
    rw [← normalize_smul (scale_ne_zero he), h, normalize_representative]

def linearChange (a b c d : L) (h : a * d - b * c ≠ 0) : (L × L) ≃ₗ[L] (L × L) where
  toFun v := (a * v.1 + b * v.2, c * v.1 + d * v.2)
  invFun v := ((d * v.1 - b * v.2) / (a * d - b * c), (a * v.2 - c * v.1) / (a * d - b * c))
  left_inv v := by
    simp only [Prod.ext_iff]
    generalize hΔ : a * d - b * c = Δ at h ⊢
    constructor <;> (field_simp [h]; rw [← hΔ]; ring)
  right_inv v := by
    simp only [Prod.ext_iff]
    generalize hΔ : a * d - b * c = Δ at h ⊢
    constructor <;> (field_simp [h]; rw [← hΔ]; ring)
  map_add' v w := by
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add]
    constructor <;> ring
  map_smul' r v := by
    apply Prod.ext
    · change a * (r * v.1) + b * (r * v.2) = r * (a * v.1 + b * v.2)
      ring
    · change c * (r * v.1) + d * (r * v.2) = r * (c * v.1 + d * v.2)
      ring

end ProjectiveCharts

end OMA.S_mo_512692

namespace OMA.S_mo_512692

open scoped BigOperators
open ProjectiveCharts

private theorem evalForm_map {K L A : Type*} [Field K] [Field L] [Field A]
    (ι : K →+* L) (j : L →+* A) {d : ℕ} (f : BinaryForm K d) (x z : L) :
    j (evalForm ι f x z) = evalForm (j.comp ι) f (j x) (j z) := by
  simp [evalForm, map_sum]

theorem evalForm_smul {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) {d : ℕ} (f : BinaryForm K d) (u x z : L) :
    evalForm ι f (u * x) (u * z) = u ^ d * evalForm ι f x z := by
  simp only [evalForm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hExponent : i.val + (d - i.val) = d := by omega
  have hPower := congrArg (fun n : ℕ => u ^ n) hExponent
  rw [pow_add] at hPower
  rw [mul_pow, mul_pow, ← hPower]
  ring

private theorem equation_smul {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (M : Model K) (u x z y : L) :
    equation ι M (u * x) (u * z) (u ^ 3 * y) = u ^ 6 * equation ι M x z y := by
  simp only [equation, evalForm_smul]
  ring

private theorem isomorphism_specialize {K L : Type*} [Field K] [Field L] [Finite L]
    (ι : K →+* L) {M N : Model K} {a b c d u : K} {r : BinaryForm K 3}
    (h : ∀ x z : AlgebraicClosure K,
      let j := algebraMap K (AlgebraicClosure K)
      let x' := j a * x + j b * z
      let z' := j c * x + j d * z
      let shift := evalForm j r x z
      evalForm j N.h x' z' = j u * evalForm j M.h x z - 2 * shift ∧
      evalForm j N.f x' z' = (j u) ^ 2 * evalForm j M.f x z + shift ^ 2 +
        evalForm j N.h x' z' * shift)
    (x z : L) :
    let x' := ι a * x + ι b * z
    let z' := ι c * x + ι d * z
    let shift := evalForm ι r x z
    evalForm ι N.h x' z' = ι u * evalForm ι M.h x z - 2 * shift ∧
    evalForm ι N.f x' z' = (ι u) ^ 2 * evalForm ι M.f x z + shift ^ 2 +
      evalForm ι N.h x' z' * shift := by
  let : Algebra K L := ι.toAlgebra
  let : FiniteDimensional K L := Module.Finite.of_finite
  let : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let e : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let j : L →+* AlgebraicClosure K := e.toRingHom
  have hcomp : j.comp ι = algebraMap K (AlgebraicClosure K) := by
    ext k
    exact e.commutes k
  have hmap (k : K) : j (ι k) = algebraMap K (AlgebraicClosure K) k :=
    RingHom.congr_fun hcomp k
  have htwo : j (2 : L) = 2 := map_ofNat j 2
  rcases h (j x) (j z) with ⟨hh, hf⟩
  constructor
  · apply j.injective
    simpa only [map_add, map_sub, map_mul, htwo, evalForm_map, hmap, hcomp] using hh
  · apply j.injective
    simpa only [map_add, map_mul, map_pow, evalForm_map, hmap, hcomp] using hf

private theorem equation_change {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (M N : Model K) (x z x' z' u s y : L)
    (hh : evalForm ι N.h x' z' = u * evalForm ι M.h x z - 2 * s)
    (hf : evalForm ι N.f x' z' = u ^ 2 * evalForm ι M.f x z + s ^ 2 +
      evalForm ι N.h x' z' * s) :
    equation ι N x' z' (u * y + s) = u ^ 2 * equation ι M x z y := by
  rw [equation, hf, hh]
  unfold equation
  ring

private abbrev Fiber {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (M : Model K) (v : L × L) := {y : L // equation ι M v.1 v.2 y = 0}

private noncomputable def fiber_equiv_of_affine {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (M N : Model K) (v w : L × L) (u s : L) (hu : u ≠ 0)
    (h : ∀ y, equation ι N w.1 w.2 (u * y + s) = 0 ↔ equation ι M v.1 v.2 y = 0) :
    Fiber ι M v ≃ Fiber ι N w := by
  have hInv (y : L) : u * ((y - s) / u) + s = y := by field_simp; ring
  have hInverseValid (y : Fiber ι N w) : equation ι M v.1 v.2 ((y.val - s) / u) = 0 := by
    apply (h _).1
    rw [hInv]
    exact y.property
  refine
    { toFun := fun y => ⟨u * y.val + s, (h y.val).2 y.property⟩
      invFun := fun y => ⟨(y.val - s) / u, hInverseValid y⟩
      left_inv := ?_
      right_inv := fun y => Subtype.ext (hInv y.val) }
  intro y
  apply Subtype.ext
  change (u * y.val + s - s) / u = y.val
  field_simp
  ring

private theorem pointCount_as_option {K L : Type*} [Field K] [Field L] [Fintype L]
    (ι : K →+* L) (M : Model K) :
    pointCount ι M = ∑ q : Option L, Nat.card (Fiber ι M (representative q)) := by
  rw [Fintype.sum_option]
  exact Nat.add_comm _ _

theorem pointCount_eq_of_isomorphic {K L : Type*} [Field K] [Field L] [Fintype L]
    (ι : K →+* L) {M N : Model K} (h : Isomorphic M N) : pointCount ι M = pointCount ι N := by
  classical
  obtain ⟨a, b, c, d, u, hadbc, hu, r, hchange⟩ := h
  have hdet : ι a * ι d - ι b * ι c ≠ 0 := by
    simpa only [map_sub, map_mul] using (map_ne_zero ι).2 hadbc
  let e := linearChange (ι a) (ι b) (ι c) (ι d) hdet
  let p := permute e
  rw [pointCount_as_option, pointCount_as_option]
  conv_rhs => rw [← Equiv.sum_comp p]
  apply Finset.sum_congr rfl
  intro q _
  let v := representative q
  let w := representative (p q)
  let k := scale (e v)
  have hs : k • w = e v :=
    scale_representative_normalize (map_representative_ne_zero e q)
  have hk : k ≠ 0 := scale_ne_zero (map_representative_ne_zero e q)
  let shift := evalForm ι r v.1 v.2
  obtain ⟨hh, hf⟩ := isomorphism_specialize ι hchange v.1 v.2
  have hE (y : L) : equation ι N (e v).1 (e v).2 (ι u * y + shift) =
      (ι u) ^ 2 * equation ι M v.1 v.2 y :=
    equation_change ι M N v.1 v.2 _ _ (ι u) shift y hh hf
  have hscaled (y : L) :
      equation ι N (e v).1 (e v).2 (k ^ 3 * y) = k ^ 6 * equation ι N w.1 w.2 y := by
    rw [← hs]
    exact equation_smul ι N k w.1 w.2 y
  change Nat.card (Fiber ι M v) = Nat.card (Fiber ι N w)
  have hEquiv₁ := fiber_equiv_of_affine ι M N v (e v) (ι u) shift ((map_ne_zero ι).2 hu)
    (fun y => by rw [hE, mul_eq_zero, or_iff_right (pow_ne_zero _ ((map_ne_zero ι).2 hu))])
  have hEquiv₂ := fiber_equiv_of_affine ι N N w (e v) (k ^ 3) 0 (pow_ne_zero _ hk)
    (fun y => by rw [add_zero, hscaled, mul_eq_zero, or_iff_right (pow_ne_zero _ hk)])
  exact Nat.card_congr (hEquiv₁.trans hEquiv₂.symm)

end OMA.S_mo_512692

namespace OMA.S_mo_512692

theorem weil_iff_character_sums {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Fintype L]
    (ι : ZMod p →+* L) (hcard : Fintype.card L = p ^ 2) (hp₂ : p ≠ 2) (t : ℤ)
    (M : Model (ZMod p)) (hM : IsSmooth M) :
    HasWeilCoefficients ι 0 (2 * (p : ℤ) - t ^ 2) M ↔
      ∃ f : BinaryForm (ZMod p) 6, IsSmooth (⟨0, f⟩ : Model (ZMod p)) ∧
        Isomorphic M ⟨0, f⟩ ∧ characterSum (RingHom.id (ZMod p)) f = 0 ∧
        characterSum ι f = 4 * (p : ℤ) - 2 * t ^ 2 := by
  constructor
  · exact completed_witness_of_weil ι hcard hp₂ t M hM
  · rintro ⟨f, _, hIso, hbase, hquad⟩
    have h₂ := two_ne_zero_zmod hp₂
    have h₂L : (2 : L) ≠ 0 := by
      rw [← map_ofNat ι 2]
      exact (map_ne_zero ι).2 h₂
    unfold HasWeilCoefficients
    constructor
    · rw [pointCount_eq_of_isomorphic (RingHom.id (ZMod p)) hIso,
        pointCount_pure_eq_characterSum _ h₂, hbase]
    · rw [pointCount_eq_of_isomorphic ι hIso, pointCount_pure_eq_characterSum _ h₂L,
        hquad, hcard, ZMod.card]
      push_cast
      ring

end OMA.S_mo_512692

namespace OMA.S_mo_512692

abbrev WeilClass {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    (ι : K →+* L) (a₁ a₂ : ℤ) :=
  Quot fun (M N : WeilModels ι a₁ a₂) => Isomorphic M.val N.val

theorem class_has_pure_model {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    (ι : K →+* L) (a₁ a₂ : ℤ) (h₂ : (2 : K) ≠ 0) (C : WeilClass ι a₁ a₂) :
    ∃ (f : BinaryForm K 6) (h : IsSmooth (⟨0, f⟩ : Model K) ∧
      HasWeilCoefficients ι a₁ a₂ (⟨0, f⟩ : Model K)),
      Quot.mk _ (⟨⟨0, f⟩, h⟩ : WeilModels ι a₁ a₂) = C := by
  obtain ⟨M, rfl⟩ := Quot.mk_surjective C
  have h₂L : (2 : L) ≠ 0 := by
    rw [← map_ofNat ι 2]
    exact (map_ne_zero ι).2 h₂
  have hCoefficients : HasWeilCoefficients ι a₁ a₂ (⟨0, completedForm M.val⟩ : Model K) := by
    unfold HasWeilCoefficients
    rw [← pointCount_eq_completed (RingHom.id K) h₂ M.val,
      ← pointCount_eq_completed ι h₂L M.val]
    exact M.property.2
  refine ⟨completedForm M.val, ⟨isSmooth_completed M.val h₂ M.property.1, hCoefficients⟩, ?_⟩
  symm
  apply Quot.sound
  exact isomorphic_completed M.val h₂

theorem classCount_le_pure_forms {p : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2)
    {L : Type*} [Field L] [Fintype L] (ι : ZMod p →+* L) (a₁ a₂ : ℤ) :
    classCount ι a₁ a₂ ≤ p ^ 7 := by
  classical
  have h (C : WeilClass ι a₁ a₂) := class_has_pure_model ι a₁ a₂ (two_ne_zero_zmod hp₂) C
  choose f hf he using h
  have hi : Function.Injective f := by
    intro C D hCD
    have hmodel :
        (⟨⟨0, f C⟩, hf C⟩ : WeilModels ι a₁ a₂) = ⟨⟨0, f D⟩, hf D⟩ :=
      Subtype.ext (congrArg (fun s => (⟨0, s⟩ : Model (ZMod p))) hCD)
    exact (he C).symm.trans ((congrArg (Quot.mk _) hmodel).trans (he D))
  have hcard : Nat.card (BinaryForm (ZMod p) 6) = p ^ 7 := by
    simp [BinaryForm, Nat.card_eq_fintype_card, ZMod.card]
  rw [← hcard]
  exact Nat.card_le_card_of_injective f hi

end OMA.S_mo_512692

namespace OMA.S_mo_512692

open scoped BigOperators
open ProjectiveCharts

private theorem infinity_eval {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (f : BinaryForm K 6) : evalForm ι f 1 0 = ι (f 6) := by
  norm_num [evalForm, Fin.sum_univ_succ]
  exact congrArg (fun i : Fin 7 => ι (f i)) (by decide)

private theorem infinity_derivative {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (f : BinaryForm K 6) : derivativeZ ι f 1 0 = ι (f 5) := by
  norm_num [derivativeZ, Fin.sum_univ_succ]
  exact congrArg (fun i : Fin 7 => ι (f i)) (by decide)

private theorem affineForm_coeff {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (f : BinaryForm K 6) (n : ℕ) :
    (affineForm ι false f).coeff n =
      if hn : n < 7 then ι (f ⟨n, hn⟩) else 0 := by
  classical
  rw [affineForm_false, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hn
  · rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin 7)]
    · simp
    · intro j _ hj
      have : j.val ≠ n := fun e => hj (Fin.ext e)
      simp [Ne.symm this]
    · simp
  · apply Finset.sum_eq_zero
    intro j _
    have hj : j.val ≠ n := fun e => hn (e ▸ j.isLt)
    simp [Ne.symm hj]

private theorem affineForm_natDegree {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (f : BinaryForm K 6) (h : f 6 ≠ 0 ∨ f 5 ≠ 0) :
    (f 6 = 0 → (affineForm ι false f).natDegree = 5) ∧
      (f 6 ≠ 0 → (affineForm ι false f).natDegree = 6) := by
  classical
  constructor <;> intro h6
  · have h5 := h.resolve_left (not_not_intro h6)
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      by_cases hlt : n < 7
      · have : n = 6 := by omega
        subst n
        simp [affineForm_coeff, show (⟨6, by decide⟩ : Fin 7) = 6 by decide, h6]
      · simp [affineForm_coeff, hlt]
    · simpa [affineForm_coeff, show (⟨5, by decide⟩ : Fin 7) = 5 by decide] using
        (map_ne_zero ι).2 h5
  · apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      simp [affineForm_coeff, show ¬ n < 7 by omega]
    · simpa [affineForm_coeff, show (⟨6, by decide⟩ : Fin 7) = 6 by decide] using
        (map_ne_zero ι).2 h6

private theorem top_coefficients_ne_zero {K : Type*} [Field K] (f : BinaryForm K 6)
    (hSmooth : IsSmooth (⟨0, f⟩ : Model K)) : f 6 ≠ 0 ∨ f 5 ≠ 0 := by
  let ι := algebraMap K (AlgebraicClosure K)
  by_cases h6 : f 6 = 0
  · right
    intro h5
    have h := hSmooth.2 0 0
    simp [equation, evalForm_zero, infinity_eval, infinity_derivative, h6, h5] at h
  · exact Or.inl h6

private theorem affineForm_ne_zero {K L : Type*} [Field K] [Field L] (ι : K →+* L)
    (f : BinaryForm K 6) (hSmooth : IsSmooth (⟨0, f⟩ : Model K)) : affineForm ι false f ≠ 0 := by
  intro h
  have hd := affineForm_natDegree ι f (top_coefficients_ne_zero f hSmooth)
  rw [h, Polynomial.natDegree_zero] at hd
  by_cases h6 : f 6 = 0
  · exact (by decide : (0 : ℕ) ≠ 5) (hd.1 h6)
  · exact (by decide : (0 : ℕ) ≠ 6) (hd.2 h6)

theorem affineForm_roots_nodup {K : Type*} [Field K] (f : BinaryForm K 6)
    (hSmooth : IsSmooth (⟨0, f⟩ : Model K)) :
    (affineForm (algebraMap K (AlgebraicClosure K)) false f).roots.Nodup := by
  classical
  let ι := algebraMap K (AlgebraicClosure K)
  let P := affineForm ι false f
  change P.roots.Nodup
  have hP := affineForm_ne_zero ι f hSmooth
  apply Multiset.nodup_iff_count_le_one.mpr
  intro x
  rw [Polynomial.count_roots]
  by_contra! hx
  obtain ⟨hroot, hdroot⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hP).mp hx
  change P.eval x = 0 at hroot
  change P.derivative.eval x = 0 at hdroot
  simp [P, affineForm_eval] at hroot
  simp [P, affineForm_derivative_eval] at hdroot
  have h := hSmooth.1 x 0
  simp [equation, evalForm_zero] at h
  exact h hroot hdroot

theorem exists_six_branch_roots {K : Type*} [Field K] (f : BinaryForm K 6)
    (hSmooth : IsSmooth (⟨0, f⟩ : Model K)) :
    ∃ S : Finset (Option (AlgebraicClosure K)), S.card = 6 ∧
      ∀ q, q ∈ S ↔ evalForm (algebraMap K (AlgebraicClosure K)) f
        (representative q).1 (representative q).2 = 0 := by
  classical
  let ι := algebraMap K (AlgebraicClosure K)
  let P := affineForm ι false f
  let T := P.roots.toFinset.image some
  have hT_none : (none : Option (AlgebraicClosure K)) ∉ T := by simp [T]
  have hT_some (x : AlgebraicClosure K) :
      some x ∈ T ↔ evalForm ι f x 1 = 0 := by
    have hP : P ≠ 0 := affineForm_ne_zero ι f hSmooth
    simp [T, Polynomial.mem_roots hP, Polynomial.IsRoot, P, affineForm_eval]
  have hT_card : T.card = P.natDegree := by
    have hNodup : P.roots.Nodup := affineForm_roots_nodup f hSmooth
    unfold T
    rw [Finset.card_image_of_injective _ (Option.some_injective _), Multiset.toFinset_card_of_nodup hNodup,
      IsAlgClosed.card_roots_eq_natDegree]
  have hPdegree := affineForm_natDegree ι f (top_coefficients_ne_zero f hSmooth)
  by_cases h6 : f 6 = 0
  · refine ⟨insert none T, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hT_none, hT_card, hPdegree.1 h6]
    · intro q
      cases q with
      | none => simp [representative, infinity_eval, h6]
      | some x => simpa only [Finset.mem_insert, Option.some_ne_none, false_or, representative] using hT_some x
  · refine ⟨T, hT_card.trans (hPdegree.2 h6), ?_⟩
    intro q
    cases q with
    | none => simp [hT_none, representative, infinity_eval, h6]
    | some x => exact hT_some x

theorem exists_three_affine_branch_roots {K : Type*} [Field K] (f : BinaryForm K 6)
    (hSmooth : IsSmooth (⟨0, f⟩ : Model K)) :
    ∃ r : Fin 3 ↪ AlgebraicClosure K,
      ∀ i, evalForm (algebraMap K (AlgebraicClosure K)) f (r i) 1 = 0 := by
  classical
  let ι := algebraMap K (AlgebraicClosure K)
  let P := affineForm ι false f
  let T := P.roots.toFinset
  have hTcard : T.card = P.natDegree := by
    unfold T
    rw [Multiset.toFinset_card_of_nodup (affineForm_roots_nodup f hSmooth),
      IsAlgClosed.card_roots_eq_natDegree]
  have hcard : Fintype.card (Fin 3) ≤ Fintype.card T := by
    rw [Fintype.card_fin, Fintype.card_coe T, hTcard]
    have hd := affineForm_natDegree ι f (top_coefficients_ne_zero f hSmooth)
    by_cases h6 : f 6 = 0
    · rw [hd.1 h6]
      decide
    · rw [hd.2 h6]
      decide
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨r.trans ⟨Subtype.val, Subtype.val_injective⟩, fun i => ?_⟩
  have hP : P ≠ 0 := affineForm_ne_zero ι f hSmooth
  have hr := (Polynomial.mem_roots hP).mp (Multiset.mem_toFinset.mp (r i).property)
  simpa [Polynomial.IsRoot, P, affineForm_eval] using hr

theorem exists_nonzero_affine_eval {K : Type*} [Field K] (f : BinaryForm K 6)
    (hSmooth : IsSmooth (⟨0, f⟩ : Model K)) :
    ∃ x : AlgebraicClosure K, evalForm (algebraMap K (AlgebraicClosure K)) f x 1 ≠ 0 := by
  let ι := algebraMap K (AlgebraicClosure K)
  by_contra! h
  apply affineForm_ne_zero ι f hSmooth
  apply Polynomial.funext
  intro x
  simpa [affineForm_eval] using h x

end OMA.S_mo_512692

namespace OMA.S_mo_512692.ProjectiveCharts

open Polynomial

variable {L : Type*} [Field L]

private theorem proportional_of_normalize {v w : L × L} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : normalize v = normalize w) : ∃ u : L, u ≠ 0 ∧ v = u • w := by
  refine ⟨scale v / scale w, div_ne_zero (scale_ne_zero hv) (scale_ne_zero hw), ?_⟩
  calc
    v = scale v • representative (normalize w) := by
      rw [← h, scale_representative_normalize hv]
    _ = (scale v / scale w) • (scale w • representative (normalize w)) := by
      rw [smul_smul, div_mul_cancel₀ _ (scale_ne_zero hw)]
    _ = (scale v / scale w) • w := by
      rw [scale_representative_normalize hw]

private theorem pairLinear_coordinates (g : (L × L) ≃ₗ[L] (L × L)) (x z : L) :
    g (x, z) = (x • g (1, 0) + z • g (0, 1)) := by
  have h : (x, z) = x • ((1, 0) : L × L) + z • ((0, 1) : L × L) := by
    simp
  conv_lhs => rw [h]
  rw [g.map_add, g.map_smul, g.map_smul]

theorem proportional_of_agree_three (e f : (L × L) ≃ₗ[L] (L × L))
    (r : Fin 3 → L) (hr : Function.Injective r)
    (h : ∀ i, permute e (some (r i)) = permute f (some (r i))) :
    ∃ u : L, u ≠ 0 ∧ ∀ v : L × L, e v = u • f v := by
  let g := e.trans f.symm
  let a := (g (1, 0)).1
  let b := (g (0, 1)).1
  let c := (g (1, 0)).2
  let d := (g (0, 1)).2
  have coords (x z : L) : g (x, z) = (x * a + z * b, x * c + z * d) :=
    pairLinear_coordinates g x z
  let P : Polynomial L := C c * X ^ 2 + C (d - a) * X + C (-b)
  have hP : P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hr
    · intro i
      obtain ⟨u, _, hu⟩ := proportional_of_normalize
        (map_representative_ne_zero e (some (r i)))
        (map_representative_ne_zero f (some (r i))) (h i)
      change e (r i, 1) = u • f (r i, 1) at hu
      have hg := congrArg f.symm hu
      rw [f.symm.map_smul, f.symm_apply_apply] at hg
      change g (r i, 1) = u • ((r i, 1) : L × L) at hg
      rw [coords] at hg
      have h₁ := congrArg Prod.fst hg
      have h₂ := congrArg Prod.snd hg
      change r i * a + 1 * b = u * r i at h₁
      change r i * c + 1 * d = u * 1 at h₂
      simp only [P, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      linear_combination (r i) * h₂ - h₁
    · have hd : P.natDegree ≤ 2 := natDegree_quadratic_le
      simpa using (show P.natDegree < 3 by omega)
  have hc : c = 0 := by
    have hh := congrArg (fun Q : Polynomial L => Q.coeff 2) hP
    simpa [P, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] using hh
  have hb : b = 0 := by
    have hh := congrArg (fun Q : Polynomial L => Q.coeff 0) hP
    simpa [P, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] using hh
  have hd : d = a := by
    have hh := congrArg (fun Q : Polynomial L => Q.coeff 1) hP
    simpa [P, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, sub_eq_zero] using hh
  have hg (v : L × L) : g v = a • v := by
    rcases v with ⟨x, z⟩
    rw [coords, hc, hb, hd]
    simp [mul_comm]
  refine ⟨a, ?_, fun v => ?_⟩
  · intro ha
    have hh := hg ((1, 0) : L × L)
    rw [ha, zero_smul, ← g.map_zero, g.injective.eq_iff] at hh
    exact representative_ne_zero none hh
  · have hh := congrArg f (hg v)
    change f (f.symm (e v)) = f (a • v) at hh
    rwa [f.apply_symm_apply, f.map_smul] at hh

end OMA.S_mo_512692.ProjectiveCharts

namespace OMA.S_mo_512692

open scoped MatrixGroups
open ProjectiveCharts

abbrev ChangeMatrix (K : Type*) [Field K] := GL (Fin 2) K

namespace ChangeMatrix

variable {K L : Type*} [Field K] [Field L]

abbrev a (A : ChangeMatrix K) := A.val 0 0
abbrev b (A : ChangeMatrix K) := A.val 0 1
abbrev c (A : ChangeMatrix K) := A.val 1 0
abbrev d (A : ChangeMatrix K) := A.val 1 1

theorem determinant_ne_zero (A : ChangeMatrix K) : A.a * A.d - A.b * A.c ≠ 0 := by
  simpa [Matrix.det_fin_two, a, b, c, d] using Matrix.GeneralLinearGroup.det_ne_zero A

def linear (ι : K →+* L) (A : ChangeMatrix K) : (L × L) ≃ₗ[L] (L × L) :=
  linearChange (ι A.a) (ι A.b) (ι A.c) (ι A.d)
    (by simpa only [map_sub, map_mul] using (map_ne_zero ι).2 A.determinant_ne_zero)

theorem linear_apply (ι : K →+* L) (A : ChangeMatrix K) (v : L × L) :
    A.linear ι v = (ι A.a * v.1 + ι A.b * v.2, ι A.c * v.1 + ι A.d * v.2) := rfl

theorem linear_mul (ι : K →+* L) (A B : ChangeMatrix K) (v : L × L) :
    (A * B).linear ι v = A.linear ι (B.linear ι v) := by
  simp only [linear_apply, a, b, c, d, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
    map_add, map_mul, Prod.ext_iff]
  constructor <;> ring

theorem linear_one (ι : K →+* L) (v : L × L) :
    (1 : ChangeMatrix K).linear ι v = v := by
  simp [linear_apply, a, b, c, d]

theorem linear_inv_cancel (ι : K →+* L) (A : ChangeMatrix K) (v : L × L) :
    A.linear ι (A⁻¹.linear ι v) = v := by
  rw [← linear_mul, mul_inv_cancel, linear_one]

theorem scalar_entry (ι : K →+* L) {A B : ChangeMatrix K} {u : L}
    (h : ∀ v, A.linear ι v = u • B.linear ι v) (i j : Fin 2) :
    ι (A.val i j) = u * ι (B.val i j) := by
  have h₀ := h (1, 0)
  have h₁ := h (0, 1)
  simp only [linear_apply, Prod.ext_iff] at h₀ h₁
  fin_cases i <;> fin_cases j
  · simpa [a] using h₀.1
  · simpa [b] using h₁.1
  · simpa [c] using h₀.2
  · simpa [d] using h₁.2

theorem scalar_entries_descend (ι : K →+* L) {A B : ChangeMatrix K} {u : L}
    (hu : u ≠ 0) (h : ∀ v, A.linear ι v = u • B.linear ι v) :
    ∃ s : Kˣ, ι (s : K) = u ∧ A.val = (s : K) • B.val := by
  have hB : ∃ i j, B.val i j ≠ 0 := by
    by_contra! hz
    exact B.determinant_ne_zero (by simp [a, b, c, d, hz])
  obtain ⟨i, j, hBij⟩ := hB
  let s := A.val i j / B.val i j
  have hs : ι s = u := by
    rw [show s = A.val i j / B.val i j from rfl, map_div₀, scalar_entry ι h,
      mul_div_cancel_right₀ _ ((map_ne_zero ι).2 hBij)]
  have hs₀ : s ≠ 0 := by
    intro hzero
    apply hu
    rw [← hs, hzero, map_zero]
  refine ⟨Units.mk0 s hs₀, hs, ?_⟩
  ext k l
  change A.val k l = s * B.val k l
  apply ι.injective
  rw [map_mul, hs, scalar_entry ι h]

theorem linear_of_scalar_entries (ι : K →+* L) {A B : ChangeMatrix K} {s : K}
    (h : A.val = s • B.val) (v : L × L) :
    A.linear ι v = ι s • B.linear ι v := by
  have he (i j : Fin 2) : A.val i j = s * B.val i j :=
    congrArg (fun D : Matrix (Fin 2) (Fin 2) K => D i j) h
  simp only [linear_apply, a, b, c, d, he, map_mul, Prod.smul_def, smul_eq_mul, Prod.ext_iff]
  constructor <;> ring

theorem card_zmod {p : ℕ} [Fact p.Prime] :
    Nat.card (ChangeMatrix (ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p) := by
  rw [Matrix.card_GL_field]
  simp [Fin.prod_univ_two, ZMod.card]

end ChangeMatrix

end OMA.S_mo_512692

namespace OMA.S_mo_512692

open MvPolynomial
open scoped BigOperators

private noncomputable def exponent (i : Fin 7) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i.val + Finsupp.single 1 (6 - i.val)

private theorem exponent_zero (i : Fin 7) : exponent i 0 = i.val := by
  simp [exponent]

private theorem exponent_one (i : Fin 7) : exponent i 1 = 6 - i.val := by
  simp [exponent]

private theorem exponent_injective : Function.Injective exponent := by
  intro i j h
  exact Fin.ext (by simpa only [exponent_zero] using congrFun (congrArg DFunLike.coe h) (0 : Fin 2))

private theorem exponent_degree (i : Fin 7) : (exponent i).degree = 6 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, exponent_zero, exponent_one]
  omega

private theorem exponent_exists (s : Fin 2 →₀ ℕ) (hs : s.degree = 6) :
    ∃ i, exponent i = s := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hs
  refine ⟨⟨s 0, by omega⟩, ?_⟩
  apply Finsupp.ext
  intro j
  fin_cases j
  · exact exponent_zero _
  · change exponent ⟨s 0, _⟩ 1 = s 1
    rw [exponent_one]
    change 6 - s 0 = s 1
    omega

private theorem homogeneous_expand {K : Type*} [Field K] (P : MvPolynomial (Fin 2) K)
    (hP : IsHomogeneous P 6) :
    P = ∑ i : Fin 7, monomial (exponent i) (coeff (exponent i) P) := by
  classical
  ext s
  rw [coeff_sum]
  by_cases hs : s.degree = 6
  · obtain ⟨i, rfl⟩ := exponent_exists s hs
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [coeff_monomial, if_neg (fun h => hj (exponent_injective h))]
    · simp
  · rw [hP.coeff_eq_zero hs]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_monomial, if_neg (show exponent i ≠ s from fun h => hs (h ▸ exponent_degree i))]

private theorem eval_monomial_exponent {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (x z : L) (i : Fin 7) (k : K) :
    eval₂ ι ![x, z] (monomial (exponent i) k) = ι k * x ^ i.val * z ^ (6 - i.val) := by
  rw [exponent, monomial_add_single, ← C_mul_X_pow_eq_monomial]
  simp [mul_assoc]

private theorem eval_homogeneous {K L : Type*} [Field K] [Field L]
    (ι : K →+* L) (P : MvPolynomial (Fin 2) K) (hP : IsHomogeneous P 6) (x z : L) :
    evalForm ι (fun i => coeff (exponent i) P) x z = eval₂ ι ![x, z] P := by
  conv_rhs => rw [homogeneous_expand P hP]
  simp only [evalForm, eval₂_sum, eval_monomial_exponent]

private noncomputable def substitutedPolynomial {K : Type*} [Field K]
    (f : BinaryForm K 6) (a b c d u : K) : MvPolynomial (Fin 2) K :=
  C (u ^ 2) * (∑ i : Fin 7, C (f i) *
    ((C a * X 0 + C b * X 1) ^ i.val * (C c * X 0 + C d * X 1) ^ (6 - i.val)))

private theorem substitutedPolynomial_homogeneous {K : Type*} [Field K]
    (f : BinaryForm K 6) (a b c d u : K) :
    IsHomogeneous (substitutedPolynomial f a b c d u) 6 := by
  apply IsHomogeneous.C_mul
  refine IsHomogeneous.sum Finset.univ _ 6 (fun i _ => ?_)
  have h₁ : (C a * X (0 : Fin 2) + C b * X 1).IsHomogeneous 1 :=
    (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)
  have h₂ : (C c * X (0 : Fin 2) + C d * X 1).IsHomogeneous 1 :=
    (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)
  have hh := (((h₁.pow i.val).mul (h₂.pow (6 - i.val))).C_mul (f i))
  simpa only [one_mul, show i.val + (6 - i.val) = 6 by omega] using hh

noncomputable def substituteForm {K : Type*} [Field K] (f : BinaryForm K 6) (a b c d u : K) : BinaryForm K 6 :=
  fun i => coeff (exponent i) (substitutedPolynomial f a b c d u)

theorem eval_substituteForm {K L : Type*} [Field K] [Field L] (ι : K →+* L)
    (f : BinaryForm K 6) (a b c d u : K) (x z : L) :
    evalForm ι (substituteForm f a b c d u) x z =
      (ι u) ^ 2 * evalForm ι f (ι a * x + ι b * z) (ι c * x + ι d * z) := by
  unfold substituteForm
  rw [eval_homogeneous ι _ (substitutedPolynomial_homogeneous f a b c d u)]
  simp [substitutedPolynomial, evalForm, mul_assoc]

end OMA.S_mo_512692

namespace OMA.S_mo_512692

open ProjectiveCharts

abbrev ChangeParameter (K : Type*) [Field K] := ChangeMatrix K × Kˣ

abbrev evalAt {K L : Type*} [Field K] [Field L] (ι : K →+* L)
    (f : BinaryForm K 6) (v : L × L) : L :=
  evalForm ι f v.1 v.2

noncomputable abbrev fieldClosureMap (K : Type*) [Field K] := algebraMap K (AlgebraicClosure K)

def PreservesForm {K : Type*} [Field K] (f : BinaryForm K 6) (e : ChangeParameter K) : Prop :=
  ∀ v : AlgebraicClosure K × AlgebraicClosure K,
    evalAt (fieldClosureMap K) f v = (fieldClosureMap K (e.2 : K)) ^ 2 *
      evalAt (fieldClosureMap K) f (e.1.linear (fieldClosureMap K) v)

abbrev FormStabilizer {K : Type*} [Field K] (f : BinaryForm K 6) :=
  {e : ChangeParameter K // PreservesForm f e}

private theorem change_sends_root {K : Type*} [Field K] {f : BinaryForm K 6}
    (e : FormStabilizer f) (q : Option (AlgebraicClosure K))
    (hq : evalAt (fieldClosureMap K) f (representative q) = 0) :
    evalAt (fieldClosureMap K) f (representative (permute (e.val.1.linear (fieldClosureMap K)) q)) =
      0 := by
  let ι := fieldClosureMap K
  let A := e.val.1.linear ι
  have he := e.property (representative q)
  change evalAt ι f (representative q) = (ι (e.val.2 : K)) ^ 2 * _ at he
  rw [hq, eq_comm, mul_eq_zero] at he
  have hzero := he.resolve_left (pow_ne_zero _ ((map_ne_zero ι).2 e.val.2.ne_zero))
  have hn := map_representative_ne_zero A q
  have hs := scale_representative_normalize hn
  have hScale := evalForm_smul ι f (scale (A (representative q)))
    (representative (permute A q)).1 (representative (permute A q)).2
  change evalAt ι f (scale (A (representative q)) • representative (permute A q)) = _ at hScale
  change scale (A (representative q)) • representative (permute A q) = A (representative q) at hs
  change evalAt ι f (A (representative q)) = 0 at hzero
  rw [hs, hzero, eq_comm, mul_eq_zero] at hScale
  exact hScale.resolve_left (pow_ne_zero _ (scale_ne_zero hn))

private theorem same_direction_scaling {K : Type*} [Field K] {f : BinaryForm K 6}
    (hSmooth : IsSmooth (⟨0, f⟩ : Model K)) (e e₀ : FormStabilizer f)
    (r : Fin 3 ↪ AlgebraicClosure K)
    (hr : ∀ i, permute (e.val.1.linear (fieldClosureMap K)) (some (r i)) =
      permute (e₀.val.1.linear (fieldClosureMap K)) (some (r i))) :
    ∃ s : Kˣ, e.val.1.val = (s : K) • e₀.val.1.val ∧
      ((s : K) ^ 3 * (e.val.2 : K)) ^ 2 = (e₀.val.2 : K) ^ 2 := by
  let ι := fieldClosureMap K
  obtain ⟨u, hu, hlinear⟩ := proportional_of_agree_three
    (e.val.1.linear ι) (e₀.val.1.linear ι) r r.injective hr
  obtain ⟨s, hs, hmat⟩ := ChangeMatrix.scalar_entries_descend ι hu hlinear
  refine ⟨s, hmat, ?_⟩
  obtain ⟨x, hx⟩ := exists_nonzero_affine_eval f hSmooth
  let v := (e₀.val.1⁻¹).linear ι (x, 1)
  have h₀ : e₀.val.1.linear ι v = (x, 1) := ChangeMatrix.linear_inv_cancel ι e₀.val.1 (x, 1)
  have h₁ : e.val.1.linear ι v = (ι (s : K) * x, ι (s : K) * 1) := by
    rw [hlinear, h₀, ← hs]
    rfl
  have he := (e.property v).symm.trans (e₀.property v)
  change (ι (e.val.2 : K)) ^ 2 * evalAt ι f (e.val.1.linear ι v) =
    (ι (e₀.val.2 : K)) ^ 2 * evalAt ι f (e₀.val.1.linear ι v) at he
  rw [h₁, h₀] at he
  change (ι (e.val.2 : K)) ^ 2 * evalForm ι f (ι (s : K) * x) (ι (s : K) * 1) =
    (ι (e₀.val.2 : K)) ^ 2 * evalForm ι f x 1 at he
  rw [evalForm_smul, ← mul_assoc] at he
  have hCoeff := mul_right_cancel₀ hx he
  apply ι.injective
  simp only [map_mul, map_pow]
  calc
    (ι (s : K) ^ 3 * ι (e.val.2 : K)) ^ 2 =
        (ι (e.val.2 : K)) ^ 2 * ι (s : K) ^ 6 := by ring
    _ = (ι (e₀.val.2 : K)) ^ 2 := hCoeff

theorem card_le_mul_of_fiber_embeddings {α β γ : Type*} [Finite β] [Finite γ]
    (F : α → β) (h : ∀ y, Nonempty ({a // F a = y} ↪ γ)) :
    Nat.card α ≤ Nat.card β * Nat.card γ := by
  classical
  let e (y : β) : {a // F a = y} ↪ γ := Classical.choice (h y)
  rw [← Nat.card_prod, ← Nat.card_congr (Equiv.sigmaFiberEquiv F)]
  apply Nat.card_le_card_of_injective
    (fun a : Σ y : β, {x // F x = y} => (a.1, e a.1 a.2))
  rintro ⟨y, a⟩ ⟨z, b⟩ heq
  have hyz : y = z := congrArg Prod.fst heq
  subst z
  exact congrArg (Sigma.mk y) ((e y).injective (congrArg Prod.snd heq))

theorem stabilizer_card_le {p : ℕ} [Fact p.Prime] (f : BinaryForm (ZMod p) 6)
    (hSmooth : IsSmooth (⟨0, f⟩ : Model (ZMod p))) :
    Nat.card (FormStabilizer f) ≤ 240 * (p - 1) := by
  classical
  let K := ZMod p
  let ι := fieldClosureMap K
  obtain ⟨S, hCardS, hS⟩ := exists_six_branch_roots f hSmooth
  obtain ⟨r, hr⟩ := exists_three_affine_branch_roots f hSmooth
  let F (e : FormStabilizer f) : Fin 3 ↪ S :=
    { toFun := fun i => ⟨permute (e.val.1.linear ι) (some (r i)),
        (hS _).2 (change_sends_root e (some (r i)) (hr i))⟩
      inj' := fun i j h => r.injective ((Option.some_injective _)
        ((permute (e.val.1.linear ι)).injective (congrArg Subtype.val h))) }
  have hFiber (y : Fin 3 ↪ S) : Nonempty ({e // F e = y} ↪ Kˣ × Bool) := by
    by_cases hempty : Nonempty {e // F e = y}
    · obtain ⟨e₀⟩ := hempty
      have hScale (e : {e // F e = y}) : ∃ s : Kˣ,
          e.val.val.1.val = (s : K) • e₀.val.val.1.val ∧
            ((s : K) ^ 3 * (e.val.val.2 : K)) ^ 2 = (e₀.val.val.2 : K) ^ 2 := by
        apply same_direction_scaling hSmooth e.val e₀.val r
        intro i
        have h := e.property.trans e₀.property.symm
        exact congrArg (fun m : Fin 3 ↪ S => (m i).val) h
      choose s hsMat hsSq using hScale
      let code (e : {e // F e = y}) :=
        decide ((s e : K) ^ 3 * (e.val.val.2 : K) = (e₀.val.val.2 : K))
      refine ⟨⟨fun e => (s e, code e), fun e e' h => ?_⟩⟩
      have hs : s e = s e' := congrArg Prod.fst h
      have hc : code e = code e' := congrArg Prod.snd h
      have hUProd :
          (s e : K) ^ 3 * (e.val.val.2 : K) = (s e' : K) ^ 3 * (e'.val.val.2 : K) := by
        rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hsSq e) with hpos | hneg
        · have hh : (s e' : K) ^ 3 * (e'.val.val.2 : K) = (e₀.val.val.2 : K) := by
            apply of_decide_eq_true
            change code e' = true
            rw [← hc]
            exact decide_eq_true hpos
          exact hpos.trans hh.symm
        · rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hsSq e') with hpos' | hneg'
          · have hh : (s e : K) ^ 3 * (e.val.val.2 : K) = (e₀.val.val.2 : K) := by
              apply of_decide_eq_true
              change code e = true
              rw [hc]
              exact decide_eq_true hpos'
            exact hh.trans hpos'.symm
          · exact hneg.trans hneg'.symm
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · apply Units.ext
        rw [hsMat e, hsMat e', hs]
      · apply Units.ext
        rw [← hs] at hUProd
        exact mul_left_cancel₀ (pow_ne_zero _ (s e).ne_zero) hUProd
    · let : IsEmpty {e // F e = y} := ⟨fun e => hempty ⟨e⟩⟩
      exact ⟨Function.Embedding.ofIsEmpty⟩
  have hle := card_le_mul_of_fiber_embeddings F hFiber
  have hEmb : Nat.card (Fin 3 ↪ S) = 120 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin,
      Fintype.card_coe S, hCardS]
    decide
  have hUnits : Nat.card (Kˣ × Bool) = (p - 1) * 2 := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Kˣ), ZMod.card_units]
    simp [Nat.card_eq_fintype_card]
  rw [hEmb, hUnits] at hle
  simpa only [mul_left_comm 120 (p - 1) 2, show (120 : ℕ) * 2 = 240 by decide, mul_comm (p - 1) 240]
    using hle

end OMA.S_mo_512692

namespace OMA.S_mo_512692

noncomputable def transformForm {K : Type*} [Field K] (f : BinaryForm K 6) (e : ChangeParameter K) :
    BinaryForm K 6 :=
  substituteForm f e.1.a e.1.b e.1.c e.1.d e.2

private theorem evalAt_transformForm {K L : Type*} [Field K] [Field L] (ι : K →+* L)
    (f : BinaryForm K 6) (e : ChangeParameter K) (v : L × L) :
    evalAt ι (transformForm f e) v = (ι (e.2 : K)) ^ 2 * evalAt ι f (e.1.linear ι v) :=
  eval_substituteForm ι f e.1.a e.1.b e.1.c e.1.d e.2 v.1 v.2

private theorem scale_ratio {L : Type*} [Field L] {u s a b : L} (hs : s ≠ 0)
    (h : u ^ 2 * a = s ^ 2 * b) : b = (u / s) ^ 2 * a := by
  rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hs)]
  exact (mul_comm b _).trans h.symm

private theorem eval_transport {K : Type*} [Field K] {f g : BinaryForm K 6}
    {e₁ e₂ : ChangeParameter K} (h : transformForm f e₁ = transformForm g e₂)
    (v : AlgebraicClosure K × AlgebraicClosure K) :
    evalAt (fieldClosureMap K) g ((e₂.1 * e₁.1⁻¹).linear (fieldClosureMap K) v) =
      (fieldClosureMap K ((e₁.2 : K) / (e₂.2 : K))) ^ 2 * evalAt (fieldClosureMap K) f v := by
  let ι := fieldClosureMap K
  have he := congrArg (fun form => evalAt ι form (e₁.1⁻¹.linear ι v)) h
  simp only [evalAt_transformForm, ChangeMatrix.linear_inv_cancel] at he
  rw [ChangeMatrix.linear_mul, map_div₀]
  exact scale_ratio ((map_ne_zero ι).2 e₂.2.ne_zero) he

private theorem isomorphic_of_transform_eq {K : Type*} [Field K] {f g : BinaryForm K 6}
    {e₁ e₂ : ChangeParameter K} (h : transformForm f e₁ = transformForm g e₂) :
    Isomorphic (⟨0, f⟩ : Model K) (⟨0, g⟩ : Model K) := by
  let A := e₂.1 * e₁.1⁻¹
  let u : K := (e₁.2 : K) / (e₂.2 : K)
  refine ⟨A.a, A.b, A.c, A.d, u, A.determinant_ne_zero,
    div_ne_zero e₁.2.ne_zero e₂.2.ne_zero, 0, fun x z => ?_⟩
  have he := eval_transport h (x, z)
  simp only [ChangeMatrix.linear_apply] at he
  simp only [evalForm_zero, mul_zero, sub_zero, zero_pow (show (2 : ℕ) ≠ 0 by decide), add_zero]
  exact ⟨trivial, he⟩

private theorem transformation_difference_preserves {K : Type*} [Field K] {f : BinaryForm K 6}
    {e₁ e₂ : ChangeParameter K} (h : transformForm f e₁ = transformForm f e₂) :
    PreservesForm f (e₁ * e₂⁻¹) := by
  intro v
  have he := eval_transport h.symm v
  let ι := fieldClosureMap K
  have hu : ι (↑(e₁ * e₂⁻¹).2 : K) = ι ((e₁.2 : K) / (e₂.2 : K)) := by
    simp [div_eq_mul_inv]
  have hv : ι (↑(e₁ * e₂⁻¹).2 : K) * ι ((e₂.2 : K) / (e₁.2 : K)) = 1 := by
    rw [hu, ← map_mul]
    have h₁ : (e₁.2 : K) ≠ 0 := e₁.2.ne_zero
    have h₂ : (e₂.2 : K) ≠ 0 := e₂.2.ne_zero
    have hprod : ((e₁.2 : K) / (e₂.2 : K)) * ((e₂.2 : K) / (e₁.2 : K)) = 1 := by field_simp
    rw [hprod, map_one]
  change evalAt ι f v = (ι (↑(e₁ * e₂⁻¹).2 : K)) ^ 2 *
    evalAt ι f ((e₁.1 * e₂.1⁻¹).linear ι v)
  rw [he, ← mul_assoc, ← mul_pow, hv, one_pow, one_mul]

theorem classCount_odd_sharp {p : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2)
    {L : Type*} [Field L] [Fintype L] (ι : ZMod p →+* L) (a₁ a₂ : ℤ) :
    classCount ι a₁ a₂ * ((p ^ 2 - 1) * (p ^ 2 - p)) ≤ 240 * p ^ 7 := by
  classical
  let K := ZMod p
  let C := WeilClass ι a₁ a₂
  have hModel (c : C) := class_has_pure_model ι a₁ a₂ (two_ne_zero_zmod hp₂) c
  choose f hf hClass using hModel
  let F (c : C × ChangeParameter K) := transformForm (f c.1) c.2
  have hFibers (g : BinaryForm K 6) : Nonempty ({c // F c = g} ↪ Fin (240 * (p - 1))) := by
    by_cases hEmpty : Nonempty {c // F c = g}
    · obtain ⟨c₀⟩ := hEmpty
      have hSame (c : {c // F c = g}) : c.val.1 = c₀.val.1 := by
        have hIso := isomorphic_of_transform_eq (c.property.trans c₀.property.symm)
        rw [← hClass c.val.1, ← hClass c₀.val.1]
        apply Quot.sound
        exact hIso
      let D (c : {c // F c = g}) : FormStabilizer (f c₀.val.1) := by
        refine ⟨c.val.2 * c₀.val.2⁻¹, transformation_difference_preserves ?_⟩
        have h := c.property.trans c₀.property.symm
        change transformForm (f c.val.1) c.val.2 = transformForm (f c₀.val.1) c₀.val.2 at h
        rw [hSame c] at h
        exact h
      have hD : Function.Injective D := by
        intro c d h
        have hRight : c.val.2 = d.val.2 :=
          mul_right_cancel (congrArg Subtype.val h)
        exact Subtype.ext (Prod.ext ((hSame c).trans (hSame d).symm) hRight)
      let : Fintype (FormStabilizer (f c₀.val.1)) := Fintype.ofFinite _
      have hle := stabilizer_card_le (f c₀.val.1) (hf c₀.val.1).1
      rw [Nat.card_eq_fintype_card, ← Fintype.card_fin (240 * (p - 1))] at hle
      obtain ⟨E⟩ := Function.Embedding.nonempty_of_card_le hle
      exact ⟨(⟨D, hD⟩ : {c // F c = g} ↪ FormStabilizer (f c₀.val.1)).trans E⟩
    · let : IsEmpty {c // F c = g} := ⟨fun c => hEmpty ⟨c⟩⟩
      exact ⟨Function.Embedding.ofIsEmpty⟩
  have hCount := card_le_mul_of_fiber_embeddings F hFibers
  have hUnit : Nat.card Kˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have hForms : Nat.card (BinaryForm K 6) = p ^ 7 := by
    simp [K, BinaryForm, Nat.card_eq_fintype_card, ZMod.card]
  rw [Nat.card_prod, Nat.card_prod, ChangeMatrix.card_zmod, hUnit, hForms, Nat.card_fin] at hCount
  change classCount ι a₁ a₂ * (((p ^ 2 - 1) * (p ^ 2 - p)) * (p - 1))
    ≤ p ^ 7 * (240 * (p - 1)) at hCount
  have hPos : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  apply Nat.le_of_mul_le_mul_right _ hPos
  simpa only [← mul_assoc, mul_comm (p ^ 7) 240] using hCount

end OMA.S_mo_512692

open OMA.S_mo_512692

theorem OMA.solution : type_of% @OMA.S_mo_512692.main := by
  intro p hp L hfield hfintype ι hcard
  exact ⟨fun hp₂ t M hM => weil_iff_character_sums ι hcard hp₂ t M hM,
    fun a₁ a₂ _ => ⟨classCount_le_models ι a₁ a₂, fun hp₂ => classCount_odd_sharp hp₂ ι a₁ a₂⟩⟩
