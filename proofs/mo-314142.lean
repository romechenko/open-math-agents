import OMAStatements.S_mo_314142

open scoped TensorProduct
open MulOpposite
open private dualAction from OMAStatements.S_mo_314142

namespace QuantumExterior

/-- The coefficients of `1`, `x`, `y` and `yx`, in order. -/
def A : Type := ℚ × ℚ × ℚ × ℚ

private def coeff (a : A) : ℚ × ℚ × ℚ × ℚ := a
private def mk (a b c d : ℚ) : A := (a, b, c, d)

@[simp] private def c0 (x : A) : ℚ := (coeff x).1
@[simp] private def c1 (x : A) : ℚ := (coeff x).2.1
@[simp] private def c2 (x : A) : ℚ := (coeff x).2.2.1
@[simp] private def c3 (x : A) : ℚ := (coeff x).2.2.2

private theorem ext {x y : A} (h₀ : (c0 x) = (c0 y)) (h₁ : (c1 x) = (c1 y)) (h₂ : (c2 x) = (c2 y))
    (h₃ : (c3 x) = (c3 y)) : x = y :=
  Prod.ext h₀ (Prod.ext h₁ (Prod.ext h₂ h₃))

instance : Add A := inferInstanceAs (Add (ℚ × ℚ × ℚ × ℚ))
instance : Neg A := inferInstanceAs (Neg (ℚ × ℚ × ℚ × ℚ))
instance : Zero A := ⟨mk 0 0 0 0⟩
instance : One A := ⟨mk 1 0 0 0⟩
instance : Mul A := ⟨fun a b => mk ((c0 a) * (c0 b)) ((c0 a) * (c1 b) + (c1 a) * (c0 b))
  ((c0 a) * (c2 b) + (c2 a) * (c0 b)) ((c0 a) * (c3 b) + (c3 a) * (c0 b) + (c2 a) * (c1 b) - 2 * (c1 a) * (c2 b))⟩

@[simp] private theorem coeff_mk (a b c d : ℚ) : coeff (mk a b c d) = (a, b, c, d) := rfl
@[simp] private theorem coeff_add (a b : A) : coeff (a + b) =
    ((c0 a) + (c0 b), (c1 a) + (c1 b), (c2 a) + (c2 b), (c3 a) + (c3 b)) := rfl
@[simp] private theorem coeff_neg (a : A) : coeff (-a) = (-(c0 a), -(c1 a), -(c2 a), -(c3 a)) := rfl
@[simp] private theorem coeff_zero : coeff (0 : A) = (0, 0, 0, 0) := rfl
@[simp] private theorem coeff_one : coeff (1 : A) = (1, 0, 0, 0) := rfl
@[simp] private theorem coeff_mul (a b : A) : coeff (a * b) =
    ((c0 a) * (c0 b), (c0 a) * (c1 b) + (c1 a) * (c0 b), (c0 a) * (c2 b) + (c2 a) * (c0 b),
      (c0 a) * (c3 b) + (c3 a) * (c0 b) + (c2 a) * (c1 b) - 2 * (c1 a) * (c2 b)) := rfl

instance : Ring A := Ring.ofMinimalAxioms
  (fun a b c => by apply ext <;> simp [add_assoc])
  (fun a => by apply ext <;> simp)
  (fun a => by apply ext <;> simp)
  (fun a b c => by apply ext <;> simp <;> ring)
  (fun a => by apply ext <;> simp)
  (fun a => by apply ext <;> simp)
  (fun a b c => by apply ext <;> simp <;> ring)
  (fun a b c => by apply ext <;> simp <;> ring)

private def includeScalars : ℚ →+* A where
  toFun r := mk r 0 0 0
  map_one' := rfl
  map_zero' := rfl
  map_mul' a b := by apply ext <;> simp
  map_add' a b := by apply ext <;> simp

instance : Algebra ℚ A where
  algebraMap := includeScalars
  smul r a := mk (r * (c0 a)) (r * (c1 a)) (r * (c2 a)) (r * (c3 a))
  commutes' r a := by apply ext <;> simp [includeScalars, mul_comm]
  smul_def' r a := by apply ext <;> simp [includeScalars] <;> rfl

private def coordinates : A ≃ₗ[ℚ] ℚ × ℚ × ℚ × ℚ where
  toFun := coeff
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional ℚ A := coordinates.symm.finiteDimensional

private def socle : A := mk 0 0 0 1

/-- The nonzero element `yx` lies in the Jacobson radical. -/
theorem not_semisimple : ¬ IsSemisimpleRing A := by
  intro h
  let := h
  have hs : socle ∈ Ideal.jacobson (⊥ : Ideal A) := by
    apply Ideal.mem_jacobson_iff.mpr
    intro y
    refine ⟨1 - y * socle, Ideal.mem_bot.mpr ?_⟩
    rw [sub_mul, one_mul, sub_mul, mul_assoc (y * socle) y socle]
    have hz : y * socle * (y * socle) = 0 := by apply ext <;> simp [socle]
    rw [hz, sub_zero]
    abel
  rw [Ideal.jacobson_bot, IsSemisimpleRing.jacobson_eq_bot, Submodule.mem_bot] at hs
  have h₃ := congrArg (fun a => (c3 a)) hs
  norm_num [socle] at h₃

private def twistHom : A →ₐ[ℚ] A where
  toFun a := mk (c0 a) (-2 * (c1 a)) (-(1 / 2) * (c2 a)) (c3 a)
  map_one' := by apply ext <;> norm_num
  map_zero' := by apply ext <;> norm_num
  map_add' a b := by apply ext <;> simp <;> ring
  map_mul' a b := by apply ext <;> simp <;> ring
  commutes' r := by
    change mk (c0 (includeScalars r)) (-2 * (c1 (includeScalars r)))
      (-(1 / 2) * (c2 (includeScalars r))) (c3 (includeScalars r)) = includeScalars r
    apply ext <;> simp [includeScalars]

/-- The inverse Nakayama twist, in the convention `τ(ab) = τ(b σ(a))`. -/
noncomputable def sigma : A ≃ₐ[ℚ] A :=
  AlgEquiv.ofBijective twistHom (by
    refine ⟨?_, ?_⟩
    · intro a b h
      apply ext
      · simpa [twistHom] using congrArg (fun c : A => (c0 c)) h
      · have h₁ : -2 * (c1 a) = -2 * (c1 b) := congrArg (fun c => (c1 c)) h
        linarith
      · have h₂ : -(1 / 2) * (c2 a) = -(1 / 2) * (c2 b) := congrArg (fun c => (c2 c)) h
        linarith
      · simpa [twistHom] using congrArg (fun c : A => (c3 c)) h
    · intro a
      refine ⟨mk (c0 a) (-(1 / 2) * (c1 a)) (-2 * (c2 a)) (c3 a), ?_⟩
      apply ext <;> simp [twistHom])

/-- The Frobenius functional picking out the coefficient of `yx`. -/
def trace : Module.Dual ℚ A where
  toFun a := (c3 a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem twisted_trace (a b : A) : trace (a * b) = trace (b * sigma a) := by
  change (c3 (a * b)) = (c3 (b * twistHom a))
  simp [twistHom]
  ring

/-- The regular pairing induced by the top coefficient. -/
def tracePairing : A →ₗ[ℚ] Module.Dual ℚ A where
  toFun a := trace.comp (LinearMap.mulRight ℚ a)
  map_add' a b := by ext x; simp [mul_add]
  map_smul' r a := by ext x; simp

theorem tracePairing_bijective : Function.Bijective tracePairing := by
  have h : Function.Injective tracePairing := by
    intro a b he
    have ha (x : A) : (c3 (x * a)) = (c3 (x * b)) := LinearMap.congr_fun he x
    apply ext
    · simpa using ha (mk 0 0 0 1)
    · simpa using ha (mk 0 0 1 0)
    · simpa using ha (mk 0 1 0 0)
    · simpa using ha (mk 1 0 0 0)
  exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℚ) (V := A)).symm).mp h⟩

end QuantumExterior

namespace QuantumExterior

open scoped TensorProduct
open MulOpposite

abbrev B := A ⊗[ℚ] Aᵐᵒᵖ

def x : A := mk 0 1 0 0
def y : A := mk 0 0 1 0

private theorem xx : x * x = 0 := by apply ext <;> norm_num [x]
private theorem yy : y * y = 0 := by apply ext <;> norm_num [y]
private theorem xy : x * y = (-2 : ℚ) • (y * x) := by
  change x * y = mk (-2 * c0 (y * x)) (-2 * c1 (y * x))
    (-2 * c2 (y * x)) (-2 * c3 (y * x))
  apply ext <;> norm_num [x, y]

def xL : B := x ⊗ₜ[ℚ] (1 : Aᵐᵒᵖ)
def yL : B := y ⊗ₜ[ℚ] (1 : Aᵐᵒᵖ)
def xR : B := (1 : A) ⊗ₜ[ℚ] op x
def yR : B := (1 : A) ⊗ₜ[ℚ] op y

private theorem xL_sq : xL * xL = 0 := by
  simp [xL, Algebra.TensorProduct.tmul_mul_tmul, xx]

private theorem yL_sq : yL * yL = 0 := by
  simp [yL, Algebra.TensorProduct.tmul_mul_tmul, yy]

private theorem xR_sq : xR * xR = 0 := by
  simp [xR, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul, xx]

private theorem yR_sq : yR * yR = 0 := by
  simp [yR, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul, yy]

private theorem xLyL : xL * yL = (-2 : ℚ) • (yL * xL) := by
  simp only [xL, yL, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  rw [xy, TensorProduct.smul_tmul']

private theorem yRxR : yR * xR = (-2 : ℚ) • (xR * yR) := by
  simp only [xR, yR, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← op_mul]
  rw [xy, op_smul, TensorProduct.tmul_smul]

private theorem xRxL : xR * xL = xL * xR := by
  simp [xR, xL, Algebra.TensorProduct.tmul_mul_tmul]

private theorem yRyL : yR * yL = yL * yR := by
  simp [yR, yL, Algebra.TensorProduct.tmul_mul_tmul]

private theorem yRxL : yR * xL = xL * yR := by
  simp [yR, xL, Algebra.TensorProduct.tmul_mul_tmul]

private theorem yLxR : yL * xR = xR * yL := by
  simp [yL, xR, Algebra.TensorProduct.tmul_mul_tmul]

def xBoundary (n i : ℕ) : B := xL + ((-1 : ℚ) ^ n * 2 ^ i) • xR
def yBoundary (n i : ℕ) : B := ((2 : ℚ) ^ (n - i - 1)) • yL + ((-1 : ℚ) ^ n) • yR

private theorem xBoundary_sq (n i : ℕ) : xBoundary (n + 1) i * xBoundary n i = 0 := by
  simp only [xBoundary, pow_succ (-1 : ℚ), add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    xL_sq, xR_sq, xRxL, smul_zero, zero_add, add_zero]
  module

private theorem yBoundary_sq (n i : ℕ) :
    yBoundary (n + 1) (i + 1) * yBoundary n i = 0 := by
  have h : n + 1 - (i + 1) - 1 = n - i - 1 := by omega
  simp only [yBoundary, h, pow_succ (-1 : ℚ), add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    smul_smul, yL_sq, yR_sq, yRyL, smul_zero, zero_add, add_zero]
  module

private theorem boundary_mixed (n i : ℕ) (hi : i < n) :
    yBoundary (n + 1) i * xBoundary n i + xBoundary (n + 1) (i + 1) * yBoundary n i = 0 := by
  have h : (2 : ℚ) ^ (n + 1 - i - 1) = 2 ^ (n - i - 1) * 2 := by
    rw [← pow_succ]
    congr 1
    omega
  simp only [xBoundary, yBoundary, h, pow_succ (-1 : ℚ), pow_succ (2 : ℚ) i,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, yRxL, yLxR, xLyL, yRxR]
  module

/-- The degree-`n` differential between the finite free enveloping-algebra modules. -/
def boundary (n : ℕ) :
    (Fin (n + 1) → B) →ₗ[B] (Fin n → B) where
  toFun v i := v i.castSucc * xBoundary n i + v i.succ * yBoundary n i
  map_add' v w := by
    funext i
    simp [add_mul]
    abel
  map_smul' r v := by
    funext i
    change (r * v i.castSucc) * xBoundary n i + (r * v i.succ) * yBoundary n i =
      r * (v i.castSucc * xBoundary n i + v i.succ * yBoundary n i)
    rw [mul_add, mul_assoc, mul_assoc]

theorem boundary_comp_zero (n : ℕ) : (boundary n).comp (boundary (n + 1)) = 0 := by
  apply LinearMap.ext
  intro v
  funext i
  change (v i.castSucc.castSucc * xBoundary (n + 1) i +
      v i.castSucc.succ * yBoundary (n + 1) i) * xBoundary n i +
    (v i.succ.castSucc * xBoundary (n + 1) (i.val + 1) +
      v i.succ.succ * yBoundary (n + 1) (i.val + 1)) * yBoundary n i = 0
  rw [Fin.castSucc_succ]
  simp only [add_mul, mul_assoc, xBoundary_sq, yBoundary_sq, mul_zero, zero_add, add_zero,
    ← mul_add, boundary_mixed n i i.isLt]

section Augmentation

open CategoryTheory

local instance : Module B A := instModuleTensorProductMop ℚ A

def augmentation : (Fin 1 → B) →ₗ[B] A where
  toFun v := v 0 • (1 : A)
  map_add' v w := add_smul (v 0) (w 0) _
  map_smul' r v := mul_smul r (v 0) _

theorem augmentation_surjective : Function.Surjective augmentation := by
  intro a
  refine ⟨fun _ => a ⊗ₜ[ℚ] (1 : Aᵐᵒᵖ), ?_⟩
  change TensorProduct.Algebra.moduleAux (a ⊗ₜ[ℚ] (1 : Aᵐᵒᵖ)) (1 : A) = a
  simp [TensorProduct.Algebra.moduleAux_apply]

private theorem xBoundary_smul_one : xBoundary 1 0 • (1 : A) = 0 := by
  have hl : xL • (1 : A) = x := by
    change TensorProduct.Algebra.moduleAux (x ⊗ₜ[ℚ] (1 : Aᵐᵒᵖ)) (1 : A) = x
    simp [TensorProduct.Algebra.moduleAux_apply]
  have hr : xR • (1 : A) = x := by
    change TensorProduct.Algebra.moduleAux ((1 : A) ⊗ₜ[ℚ] op x) (1 : A) = x
    simp [TensorProduct.Algebra.moduleAux_apply]
  have hx : xBoundary 1 0 = xL - xR := by
    unfold xBoundary
    rw [pow_one, pow_zero, mul_one, sub_eq_add_neg]
    exact congrArg (fun t : B => xL + t) (neg_one_smul ℚ xR)
  rw [hx, sub_smul, hl, hr, sub_self]

private theorem yBoundary_smul_one : yBoundary 1 0 • (1 : A) = 0 := by
  have hl : yL • (1 : A) = y := by
    change TensorProduct.Algebra.moduleAux (y ⊗ₜ[ℚ] (1 : Aᵐᵒᵖ)) (1 : A) = y
    simp [TensorProduct.Algebra.moduleAux_apply]
  have hr : yR • (1 : A) = y := by
    change TensorProduct.Algebra.moduleAux ((1 : A) ⊗ₜ[ℚ] op y) (1 : A) = y
    simp [TensorProduct.Algebra.moduleAux_apply]
  have hy : yBoundary 1 0 = yL - yR := by
    unfold yBoundary
    rw [Nat.sub_zero, Nat.sub_self, pow_zero, one_smul, pow_one, sub_eq_add_neg]
    exact congrArg (fun t : B => yL + t) (neg_one_smul ℚ yR)
  rw [hy, sub_smul, hl, hr, sub_self]

theorem augmentation_comp_boundary : augmentation.comp (boundary 1) = 0 := by
  apply LinearMap.ext
  intro v
  change (v (0 : Fin 1).castSucc * xBoundary 1 0 +
    v (0 : Fin 1).succ * yBoundary 1 0) • (1 : A) = 0
  rw [add_smul, mul_smul, mul_smul, xBoundary_smul_one, yBoundary_smul_one]
  simp

noncomputable def resolutionComplex : ChainComplex (ModuleCat B) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of B (Fin (n + 1) → B))
    (fun n => ModuleCat.ofHom (boundary (n + 1))) (fun n => by
      have h := congrArg ModuleCat.ofHom (boundary_comp_zero (n + 1))
      simpa using h)

theorem resolutionComplex_projective (n : ℕ) :
    Projective (resolutionComplex.X n) := by
  change Projective (ModuleCat.of B (Fin (n + 1) → B))
  exact ModuleCat.projective_of_free (Pi.basisFun B (Fin (n + 1)))

noncomputable def resolutionAugmentation :
    resolutionComplex ⟶ (ChainComplex.single₀ (ModuleCat B)).obj (ModuleCat.of B A) :=
  HomologicalComplex.mkHomToSingle (ModuleCat.ofHom augmentation) (fun i hi => by
    have hi' : i = 1 := by simpa using hi.symm
    subst i
    ext v
    simp only [resolutionComplex, ChainComplex.of.d, Nat.zero_add, dite_true, eqToHom_refl,
      Category.id_comp]
    change augmentation (boundary 1 v) = (0 : A)
    exact DFunLike.congr_fun augmentation_comp_boundary v)

end Augmentation

end QuantumExterior

namespace QuantumExteriorResolution

abbrev Coordinates (n : ℕ) :=
  (Fin n → ℚ) × (Fin n → ℚ) × (Fin n → ℚ) × (Fin n → ℚ)

def sign (n : ℕ) : ℚ := (-1 : ℚ) ^ n

theorem sign_ne_zero (n : ℕ) : sign n ≠ 0 := by
  unfold sign
  exact pow_ne_zero _ (by decide)

/-- The part of the bimodule boundary acting on the right tensor factor. -/
def rightBoundary (n : ℕ) (v : Coordinates (n + 1)) : Coordinates n :=
  (0, fun i => sign n * 2 ^ (i : ℕ) * v.1 i.castSucc,
    fun i => sign n * v.1 i.succ,
    fun i => sign n * (v.2.1 i.succ - 2 ^ ((i : ℕ) + 1) * v.2.2.1 i.castSucc))

theorem rightBoundary_sq (n : ℕ) (v : Coordinates (n + 2)) :
    rightBoundary n (rightBoundary (n + 1) v) = 0 := by
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext j
    change sign n * 2 ^ (j : ℕ) * 0 = 0
    simp
  · funext j
    change sign n * 0 = 0
    simp
  · funext j
    change sign n * (sign (n + 1) * 2 ^ ((j : ℕ) + 1) * v.1 j.succ.castSucc -
      2 ^ ((j : ℕ) + 1) * (sign (n + 1) * v.1 j.castSucc.succ)) = 0
    rw [Fin.castSucc_succ]
    ring

theorem unit_eq_zero_of_rightBoundary_eq_zero (n : ℕ) (hn : 0 < n)
    (v : Coordinates (n + 1)) (h : rightBoundary n v = 0) (j : Fin (n + 1)) :
    v.1 j = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  refine Fin.lastCases ?_ (fun i => ?_) j
  · have hy := congrArg (fun v : Coordinates (n + 1) => v.2.2.1 (Fin.last n)) h
    change sign (n + 1) * v.1 (Fin.last n).succ = 0 at hy
    exact (mul_eq_zero.mp hy).resolve_left (sign_ne_zero _)
  · have hx := congrArg (fun v : Coordinates (n + 1) => v.2.1 i) h
    change sign (n + 1) * 2 ^ (i : ℕ) * v.1 i.castSucc = 0 at hx
    exact (mul_eq_zero.mp hx).resolve_left
      (mul_ne_zero (sign_ne_zero _) (pow_ne_zero _ (by decide)))

theorem boundary_relation (n : ℕ) (v : Coordinates (n + 1))
    (h : rightBoundary n v = 0) (i : Fin n) :
    v.2.1 i.succ = 2 ^ ((i : ℕ) + 1) * v.2.2.1 i.castSucc := by
  have hz := congrArg (fun v : Coordinates n => v.2.2.2 i) h
  change sign n * (v.2.1 i.succ - 2 ^ ((i : ℕ) + 1) * v.2.2.1 i.castSucc) = 0 at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sign_ne_zero _))

/-- Every positive cycle for the right-only differential has a preimage
given by the displayed coordinate choices. -/
theorem rightBoundary_exact (n : ℕ) (hn : 0 < n)
    (v : Coordinates (n + 1)) (hv : rightBoundary n v = 0) :
    ∃ w : Coordinates (n + 2), rightBoundary (n + 1) w = v := by
  let s := sign (n + 1)
  have hs : s ≠ 0 := sign_ne_zero _
  let u : Fin (n + 2) → ℚ := Fin.snoc
    (fun i : Fin (n + 1) => v.2.1 i / (s * 2 ^ (i : ℕ))) (v.2.2.1 (Fin.last n) / s)
  let x : Fin (n + 2) → ℚ := Fin.cons (α := fun _ => ℚ) 0 (fun i => v.2.2.2 i / s)
  refine ⟨(u, x, 0, 0), Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
  · funext j
    exact (unit_eq_zero_of_rightBoundary_eq_zero n hn v hv j).symm
  · funext j
    change s * 2 ^ (j : ℕ) * u j.castSucc = v.2.1 j
    have hp : (2 : ℚ) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
    simp [u, hs, hp, mul_div_cancel₀]
  · funext j
    change s * u j.succ = v.2.2.1 j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [u, Fin.succ_last] using mul_div_cancel₀ (v.2.2.1 (Fin.last n)) hs
    · rw [Fin.succ_castSucc]
      simp only [u, Fin.snoc_castSucc, Fin.val_succ]
      rw [boundary_relation n v hv i]
      have hp : (2 : ℚ) ^ ((i : ℕ) + 1) ≠ 0 := pow_ne_zero _ (by decide)
      field_simp
  · funext j
    change s * (x j.succ - 2 ^ ((j : ℕ) + 1) * 0) = v.2.2.2 j
    simp [x, hs, mul_div_cancel₀]

/-- In degree zero the right augmentation picks out the unit coefficient. -/
theorem rightBoundary_one_hit (v : Coordinates 1) (hv : v.1 0 = 0) :
    ∃ w : Coordinates 2, rightBoundary 1 w = v := by
  let u : Fin 2 → ℚ := Fin.cons (α := fun _ => ℚ) (-v.2.1 0) (fun _ => -v.2.2.1 0)
  let x : Fin 2 → ℚ := Fin.cons (α := fun _ => ℚ) 0 (fun _ => -v.2.2.2 0)
  refine ⟨(u, x, 0, 0), Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
  · funext j
    rw [Fin.eq_zero j]
    exact hv.symm
  · funext j
    rw [Fin.eq_zero j]
    change sign 1 * 2 ^ ((0 : Fin 1) : ℕ) * u (0 : Fin 1).castSucc = v.2.1 0
    norm_num [sign, u]
  · funext j
    rw [Fin.eq_zero j]
    change sign 1 * u (0 : Fin 1).succ = v.2.2.1 0
    norm_num [sign, u]
  · funext j
    rw [Fin.eq_zero j]
    change sign 1 * (x (0 : Fin 1).succ - 2 ^ (((0 : Fin 1) : ℕ) + 1) * 0) = v.2.2.2 0
    norm_num [sign, x]

/-- Lift a boundary one filtration level at a time. -/
theorem exact_of_filtered_lifts {U V W : Type*} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] (d : U →+ V) (e : V →+ W) (hcomp : e.comp d = 0)
    (N : ℕ) (F : ℕ → AddSubgroup V) (hstart : F 0 = ⊤) (hend : F N = ⊥)
    (hlift : ∀ j < N, ∀ v ∈ F j, e v = 0 → ∃ u, v - d u ∈ F (j + 1))
    (v : V) (hv : e v = 0) : ∃ u, d u = v := by
  have he (u : U) : e (v - d u) = 0 := by
    have h := DFunLike.congr_fun hcomp u
    change e (d u) = 0 at h
    rw [map_sub, hv, h, sub_zero]
  have hlevel (j : ℕ) (hj : j ≤ N) : ∃ u, v - d u ∈ F j := by
    induction j with
    | zero => exact ⟨0, by simp [hstart]⟩
    | succ j ih =>
      obtain ⟨u, hu⟩ := ih (by omega)
      obtain ⟨w, hw⟩ := hlift j (by omega) (v - d u) hu (he u)
      exact ⟨u + w, by simpa [map_add, sub_sub] using hw⟩
  obtain ⟨u, hu⟩ := hlevel N le_rfl
  rw [hend, AddSubgroup.mem_bot] at hu
  exact ⟨u, (sub_eq_zero.mp hu).symm⟩

end QuantumExteriorResolution

open scoped TensorProduct
open MulOpposite

namespace QuantumExterior

open QuantumExteriorResolution

def fourCoordinates : A ≃ₗ[ℚ] (Fin 4 → ℚ) where
  toFun a := ![c0 a, c1 a, c2 a, c3 a]
  invFun v := mk (v 0) (v 1) (v 2) (v 3)
  left_inv a := rfl
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' a b := by funext i; fin_cases i <;> rfl
  map_smul' r a := by funext i; fin_cases i <;> rfl

noncomputable def leftBasis : Module.Basis (Fin 4) ℚ A :=
  (Pi.basisFun ℚ (Fin 4)).map fourCoordinates.symm

private theorem leftBasis_repr (a : A) (i : Fin 4) :
    leftBasis.repr a i = fourCoordinates a i := by
  simp [leftBasis, Pi.basisFun_repr]

noncomputable def leftCoeff (i : Fin 4) : B →ₗ[ℚ] A :=
  (opLinearEquiv ℚ).symm.toLinearMap.comp
    ((Finsupp.lapply i).comp (TensorProduct.equivFinsuppOfBasisLeft leftBasis).toLinearMap)

theorem leftCoeff_tmul (i : Fin 4) (a : A) (b : Aᵐᵒᵖ) :
    leftCoeff i (a ⊗ₜ[ℚ] b) = fourCoordinates a i • b.unop := by
  change ((TensorProduct.equivFinsuppOfBasisLeft leftBasis) (a ⊗ₜ[ℚ] b) i).unop = _
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, leftBasis_repr, unop_smul]

theorem leftCoeff_ext {a b : B} (h : ∀ i, leftCoeff i a = leftCoeff i b) : a = b := by
  apply (TensorProduct.equivFinsuppOfBasisLeft (N := Aᵐᵒᵖ) leftBasis).injective
  ext i
  exact MulOpposite.unop_injective (h i)

theorem leftCoeff_slice (i k : Fin 4) (a : A) :
    leftCoeff i (leftBasis k ⊗ₜ[ℚ] op a) = if i = k then a else 0 := by
  rw [leftCoeff_tmul, ← leftBasis_repr, Module.Basis.repr_self, Finsupp.single_apply, unop_op]
  by_cases h : i = k
  · subst k; simp
  · simp [h, Ne.symm h]

private theorem fourCoordinates_mul_x (a : A) (i : Fin 4) :
    fourCoordinates (a * x) i = ![0, c0 a, 0, c2 a] i := by
  change ![c0 (a * x), c1 (a * x), c2 (a * x), c3 (a * x)] i = _
  fin_cases i <;> norm_num [x]

private theorem fourCoordinates_mul_y (a : A) (i : Fin 4) :
    fourCoordinates (a * y) i = ![0, 0, c0 a, -2 * c1 a] i := by
  change ![c0 (a * y), c1 (a * y), c2 (a * y), c3 (a * y)] i = _
  fin_cases i <;> norm_num [y]

theorem leftCoeff_mul_xL (i : Fin 4) (t : B) :
    leftCoeff i (t * xL) = ![0, leftCoeff 0 t, 0, leftCoeff 2 t] i := by
  induction t using TensorProduct.induction_on with
  | zero => fin_cases i <;> simp
  | tmul a b =>
      rw [xL, Algebra.TensorProduct.tmul_mul_tmul, mul_one, leftCoeff_tmul, fourCoordinates_mul_x]
      fin_cases i <;> simp [leftCoeff_tmul, fourCoordinates]
  | add a b ha hb => fin_cases i <;> simp_all [add_mul, map_add]

theorem leftCoeff_mul_yL (i : Fin 4) (t : B) :
    leftCoeff i (t * yL) = ![0, 0, leftCoeff 0 t, (-2 : ℚ) • leftCoeff 1 t] i := by
  induction t using TensorProduct.induction_on with
  | zero => fin_cases i <;> simp
  | tmul a b =>
      rw [yL, Algebra.TensorProduct.tmul_mul_tmul, mul_one, leftCoeff_tmul, fourCoordinates_mul_y]
      fin_cases i <;> simp [leftCoeff_tmul, fourCoordinates, mul_smul]
  | add a b ha hb => fin_cases i <;> simp_all [add_mul, map_add, smul_add]

theorem leftCoeff_mul_xR (i : Fin 4) (t : B) :
    leftCoeff i (t * xR) = x * leftCoeff i t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [xR, Algebra.TensorProduct.tmul_mul_tmul, leftCoeff_tmul]
  | add a b ha hb => simp [add_mul, mul_add, ha, hb]

theorem leftCoeff_mul_yR (i : Fin 4) (t : B) :
    leftCoeff i (t * yR) = y * leftCoeff i t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [yR, Algebra.TensorProduct.tmul_mul_tmul, leftCoeff_tmul]
  | add a b ha hb => simp [add_mul, mul_add, ha, hb]

def filtration (m k : ℕ) : AddSubgroup (Fin m → B) where
  carrier := {v | ∀ i : Fin 4, i.val < k → ∀ j, leftCoeff i (v j) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw i hi j
    change leftCoeff i (v j + w j) = 0
    rw [map_add, hv i hi j, hw i hi j, add_zero]
  neg_mem' := by
    intro v hv i hi j
    change leftCoeff i (-v j) = 0
    rw [map_neg, hv i hi j, neg_zero]

theorem filtration_zero (m : ℕ) : filtration m 0 = ⊤ := by
  ext v
  simp [filtration]

theorem filtration_four (m : ℕ) : filtration m 4 = ⊥ := by
  ext v
  rw [AddSubgroup.mem_bot]
  refine ⟨fun hv => ?_, fun hv => by simp [hv, zero_mem]⟩
  funext j
  apply leftCoeff_ext
  intro i
  simpa using hv i i.isLt j

private theorem leftTerms_zero {m : ℕ} (k : Fin 4) (v : Fin m → B)
    (hv : v ∈ filtration m k.val) (j : Fin m) :
    leftCoeff k (v j * xL) = 0 ∧ leftCoeff k (v j * yL) = 0 := by
  rw [leftCoeff_mul_xL, leftCoeff_mul_yL]
  constructor
  · fin_cases k
    · rfl
    · exact hv 0 (by decide) j
    · rfl
    · exact hv 2 (by decide) j
  · fin_cases k
    · rfl
    · rfl
    · exact hv 0 (by decide) j
    · change (-2 : ℚ) • leftCoeff 1 (v j) = 0
      rw [hv 1 (by decide) j, smul_zero]

private theorem boundary_leftCoeff {n : ℕ} (k : Fin 4) (v : Fin (n + 1) → B)
    (hv : v ∈ filtration (n + 1) k.val) (j : Fin n) :
    leftCoeff k (boundary n v j) =
      (sign n * 2 ^ (j : ℕ)) • (x * leftCoeff k (v j.castSucc)) +
      sign n • (y * leftCoeff k (v j.succ)) := by
  change leftCoeff k (v j.castSucc * xBoundary n j + v j.succ * yBoundary n j) = _
  simp only [xBoundary, yBoundary, mul_add, mul_smul_comm, map_add, map_smul,
    (leftTerms_zero k v hv j.castSucc).1, (leftTerms_zero k v hv j.succ).2,
    leftCoeff_mul_xR, leftCoeff_mul_yR, smul_zero, zero_add, sign]

def extractCoordinates {m : ℕ} (v : Fin m → A) : Coordinates m :=
  (fun i => c0 (v i), fun i => c1 (v i), fun i => c2 (v i), fun i => c3 (v i))

def assembleCoordinates {m : ℕ} (v : Coordinates m) (i : Fin m) : A :=
  mk (v.1 i) (v.2.1 i) (v.2.2.1 i) (v.2.2.2 i)

theorem extract_assemble {m : ℕ} (v : Coordinates m) :
    extractCoordinates (assembleCoordinates v) = v := rfl

theorem extract_injective (m : ℕ) : Function.Injective (@extractCoordinates m) := by
  intro v w h
  funext i
  exact congrArg (fun z => assembleCoordinates z i) h

private theorem extract_zero (m : ℕ) : @extractCoordinates m 0 = 0 := rfl

noncomputable def level {m : ℕ} (k : Fin 4) (v : Fin m → B) : Coordinates m :=
  extractCoordinates fun i => leftCoeff k (v i)

noncomputable def slice {m : ℕ} (k : Fin 4) (u : Coordinates m) : Fin m → B :=
  fun j => leftBasis k ⊗ₜ[ℚ] op (assembleCoordinates u j)

theorem slice_mem {m : ℕ} (k : Fin 4) (u : Coordinates m) :
    slice k u ∈ filtration m k.val := by
  intro i hi j
  have hn : i ≠ k := fun h => (Nat.ne_of_lt hi) (congrArg Fin.val h)
  simp [slice, leftCoeff_slice, hn]

theorem level_slice {m : ℕ} (k : Fin 4) (u : Coordinates m) :
    level k (slice k u) = u := by
  simp only [level, slice, leftCoeff_slice, if_true, extract_assemble]

@[simp] private theorem c0_add_rat (a b : A) : c0 (a + b) = c0 a + c0 b := rfl
@[simp] private theorem c1_add_rat (a b : A) : c1 (a + b) = c1 a + c1 b := rfl
@[simp] private theorem c2_add_rat (a b : A) : c2 (a + b) = c2 a + c2 b := rfl
@[simp] private theorem c3_add_rat (a b : A) : c3 (a + b) = c3 a + c3 b := rfl
@[simp] private theorem c0_smul_rat (r : ℚ) (a : A) : c0 (r • a) = r * c0 a := rfl
@[simp] private theorem c1_smul_rat (r : ℚ) (a : A) : c1 (r • a) = r * c1 a := rfl
@[simp] private theorem c2_smul_rat (r : ℚ) (a : A) : c2 (r • a) = r * c2 a := rfl
@[simp] private theorem c3_smul_rat (r : ℚ) (a : A) : c3 (r • a) = r * c3 a := rfl

theorem level_boundary {n : ℕ} (k : Fin 4) (v : Fin (n + 1) → B)
    (hv : v ∈ filtration (n + 1) k.val) :
    level k (boundary n v) = rightBoundary n (level k v) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext j
    change c0 (leftCoeff k (boundary n v j)) = 0
    rw [boundary_leftCoeff k v hv]
    simp only [c0_add_rat, c0_smul_rat]
    norm_num [x, y]
  · funext j
    change c1 (leftCoeff k (boundary n v j)) = _
    rw [boundary_leftCoeff k v hv]
    simp only [c1_add_rat, c1_smul_rat]
    norm_num [x, y, level, extractCoordinates, rightBoundary]
  · funext j
    change c2 (leftCoeff k (boundary n v j)) = _
    rw [boundary_leftCoeff k v hv]
    simp only [c2_add_rat, c2_smul_rat]
    norm_num [x, y, level, extractCoordinates, rightBoundary]
  · funext j
    change c3 (leftCoeff k (boundary n v j)) = _
    rw [boundary_leftCoeff k v hv]
    simp only [c3_add_rat, c3_smul_rat]
    norm_num [x, y, level, extractCoordinates, rightBoundary, pow_succ]
    ring

theorem boundary_preserves_filtration {n k : ℕ} (v : Fin (n + 1) → B)
    (hv : v ∈ filtration (n + 1) k) : boundary n v ∈ filtration n k := by
  intro i hi j
  have hv' : v ∈ filtration (n + 1) i.val :=
    fun a ha t => hv a (lt_trans ha hi) t
  rw [boundary_leftCoeff i v hv', hv i hi j.castSucc, hv i hi j.succ]
  simp

private theorem lift_of_right_preimage {n : ℕ} (k : Fin 4) (v : Fin (n + 1) → B)
    (hv : v ∈ filtration (n + 1) k.val)
    (u : Coordinates (n + 2)) (hu : rightBoundary (n + 1) u = level k v) :
    ∃ w, v - boundary (n + 1) w ∈ filtration (n + 1) (k.val + 1) := by
  let w := slice k u
  have hw := slice_mem k u
  have h₁ : level k (boundary (n + 1) w) = level k v := by
    rw [level_boundary k w hw, level_slice, hu]
  have h₂ := extract_injective (n + 1) h₁
  refine ⟨w, fun i hi j => ?_⟩
  change leftCoeff i (v j - boundary (n + 1) w j) = 0
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
  · rw [map_sub, hv i hlt j, boundary_preserves_filtration w hw i hlt j, sub_zero]
  · have h : i = k := Fin.ext heq
    subst i
    exact (map_sub (leftCoeff k) _ _).trans
      (sub_eq_zero.mpr (congrFun h₂ j).symm)

theorem boundary_exact (n : ℕ) (hn : 0 < n) (v : Fin (n + 1) → B)
    (hv : boundary n v = 0) : ∃ u, boundary (n + 1) u = v := by
  have hcomp : (boundary n).toAddMonoidHom.comp (boundary (n + 1)).toAddMonoidHom = 0 :=
    congrArg LinearMap.toAddMonoidHom (boundary_comp_zero n)
  refine exact_of_filtered_lifts _ _ hcomp 4 (filtration (n + 1))
    (filtration_zero _) (filtration_four _) ?_ v hv
  intro k hk z hz hcycle
  let i : Fin 4 := ⟨k, hk⟩
  have hc : rightBoundary n (level i z) = 0 := by
    change boundary n z = 0 at hcycle
    rw [← level_boundary i z hz, hcycle]
    simp only [level, Pi.zero_apply, map_zero]
    rfl
  obtain ⟨u, hu⟩ := rightBoundary_exact n hn _ hc
  exact lift_of_right_preimage i z hz u hu

section Augmentation

local instance : Module B A := instModuleTensorProductMop ℚ A

private def augmented (t : B) : A := augmentation (fun _ => t)

private lemma augmented_tmul (a : A) (b : Aᵐᵒᵖ) :
    augmented (a ⊗ₜ[ℚ] b) = a * b.unop := by
  change TensorProduct.Algebra.moduleAux (a ⊗ₜ[ℚ] b) (1 : A) = _
  simp [TensorProduct.Algebra.moduleAux_apply]

private lemma augmented_add (a b : B) : augmented (a + b) = augmented a + augmented b :=
  map_add augmentation (fun _ => a) (fun _ => b)

private lemma coeff_smul_rat (r : ℚ) (a : A) :
    coeff (r • a) = (r * c0 a, r * c1 a, r * c2 a, r * c3 a) := rfl

private theorem augmented_eq (t : B) :
    augmented t = mk (c0 (leftCoeff 0 t))
      (c0 (leftCoeff 1 t) + c1 (leftCoeff 0 t))
      (c0 (leftCoeff 2 t) + c2 (leftCoeff 0 t))
      (c0 (leftCoeff 3 t) + c3 (leftCoeff 0 t) + c1 (leftCoeff 2 t) - 2 * c2 (leftCoeff 1 t)) := by
  induction t using TensorProduct.induction_on with
  | zero =>
      have h : augmented 0 = 0 := map_zero augmentation
      rw [h]
      apply ext <;> simp
  | tmul a b =>
      have h₀ := leftCoeff_tmul (0 : Fin 4) a b
      have h₁ := leftCoeff_tmul (1 : Fin 4) a b
      have h₂ := leftCoeff_tmul (2 : Fin 4) a b
      have h₃ := leftCoeff_tmul (3 : Fin 4) a b
      rw [augmented_tmul, h₀, h₁, h₂, h₃]
      apply ext <;> simp [fourCoordinates, coeff_smul_rat] <;> ring
  | add a b ha hb =>
      rw [augmented_add, ha, hb]
      apply ext <;> simp <;> ring

private theorem augmentation_diagonal (k : Fin 4) (v : Fin 1 → B)
    (hv : v ∈ filtration 1 k.val) :
    fourCoordinates (augmentation v) k = c0 (leftCoeff k (v 0)) := by
  change fourCoordinates (augmented (v 0)) k = _
  rw [augmented_eq]
  change ![_, _, _, _] k = _
  fin_cases k
  · rfl
  · change c0 (leftCoeff 1 (v 0)) + c1 (leftCoeff 0 (v 0)) = _
    rw [hv 0 (by decide) 0]
    simp
  · change c0 (leftCoeff 2 (v 0)) + c2 (leftCoeff 0 (v 0)) = _
    rw [hv 0 (by decide) 0]
    simp
  · change c0 (leftCoeff 3 (v 0)) + c3 (leftCoeff 0 (v 0)) +
      c1 (leftCoeff 2 (v 0)) - 2 * c2 (leftCoeff 1 (v 0)) = _
    rw [hv 0 (by decide) 0, hv 1 (by decide) 0, hv 2 (by decide) 0]
    simp

theorem augmentation_exact (v : Fin 1 → B) (hv : augmentation v = 0) :
    ∃ u, boundary 1 u = v := by
  have hcomp : augmentation.toAddMonoidHom.comp (boundary 1).toAddMonoidHom = 0 :=
    congrArg LinearMap.toAddMonoidHom augmentation_comp_boundary
  refine exact_of_filtered_lifts _ _ hcomp 4 (filtration 1)
    (filtration_zero _) (filtration_four _) ?_ v hv
  intro k hk z hz hcycle
  let i : Fin 4 := ⟨k, hk⟩
  have hc : (level i z).1 0 = 0 := by
    change c0 (leftCoeff i (z 0)) = 0
    change augmentation z = 0 at hcycle
    rw [← augmentation_diagonal i z hz, hcycle, map_zero]
    rfl
  obtain ⟨u, hu⟩ := rightBoundary_one_hit _ hc
  exact lift_of_right_preimage i z hz u hu

open CategoryTheory CategoryTheory.Limits HomologicalComplex

theorem resolutionComplex_d (n : ℕ) :
    resolutionComplex.d (n + 1) n = ModuleCat.ofHom (boundary (n + 1)) := by
  unfold resolutionComplex
  exact ChainComplex.of_d (fun i => ModuleCat.of B (Fin (i + 1) → B))
    (fun i => ModuleCat.ofHom (boundary (i + 1))) n

private theorem resolution_exactAt_succ (n : ℕ) : resolutionComplex.ExactAt (n + 1) := by
  apply (resolutionComplex.exactAt_iff' (i := n + 2) (j := n + 1) (k := n)
    (by exact (ComplexShape.down ℕ).prev_eq' rfl) (by simp)).mpr
  rw [ShortComplex.moduleCat_exact_iff]
  intro v hv
  have h₁ : boundary (n + 1) v = 0 := by
    change (resolutionComplex.d (n + 1) n) v = 0 at hv
    rw [resolutionComplex_d n] at hv
    exact hv
  obtain ⟨u, hu⟩ := boundary_exact (n + 1) (Nat.succ_pos n) v h₁
  exact ⟨u, by
    change (resolutionComplex.d (n + 2) (n + 1)) u = v
    rw [resolutionComplex_d (n + 1)]
    exact hu⟩

private theorem augmentation_function_exact :
    Function.Exact (boundary 1) augmentation := by
  intro v
  constructor
  · exact augmentation_exact v
  · rintro ⟨u, rfl⟩
    exact DFunLike.congr_fun augmentation_comp_boundary u

private theorem augmentation_categorical_comp :
    resolutionComplex.d 1 0 ≫ ModuleCat.ofHom augmentation = 0 := by
  rw [resolutionComplex_d 0]
  ext v
  exact DFunLike.congr_fun augmentation_comp_boundary v

private noncomputable def augmentationCokernel :
    IsColimit (CokernelCofork.ofπ (ModuleCat.ofHom augmentation) augmentation_categorical_comp) := by
  let S := ShortComplex.mk _ _ augmentation_categorical_comp
  have h : S.Exact := by
    apply (ShortComplex.moduleCat_exact_iff S).mpr
    intro v hv
    obtain ⟨w, hw⟩ := augmentation_exact v hv
    refine ⟨w, ?_⟩
    change (resolutionComplex.d 1 0) w = v
    rw [resolutionComplex_d 0]
    exact hw
  haveI : Epi S.g := (ModuleCat.epi_iff_surjective _).mpr augmentation_surjective
  exact h.gIsCokernel

private theorem resolutionAugmentation_exactAt_zero : QuasiIsoAt resolutionAugmentation 0 := by
  let K := resolutionComplex
  let L := (ChainComplex.single₀ (ModuleCat B)).obj (ModuleCat.of B A)
  let π : K ⟶ L := resolutionAugmentation
  let C₁ := K.opcyclesIsCokernel 1 0 (by simp)
  let e : K.opcycles 0 ≅ ModuleCat.of B A :=
    IsColimit.coconePointUniqueUpToIso C₁ augmentationCokernel
  let e' : ModuleCat.of B A ≅ L.opcycles 0 :=
    singleObjOpcyclesSelfIso (ComplexShape.down ℕ) 0 (ModuleCat.of B A)
  have he : K.pOpcycles 0 ≫ e.hom = ModuleCat.ofHom augmentation :=
    IsColimit.comp_coconePointUniqueUpToIso_hom C₁ augmentationCokernel WalkingParallelPair.one
  have hπ : π.f 0 = ModuleCat.ofHom augmentation ≫
      (singleObjXSelf (ComplexShape.down ℕ) 0 (ModuleCat.of B A)).inv := by
    exact HomologicalComplex.mkHomToSingle_f _ _
  have hop : opcyclesMap π 0 = e.hom ≫ e'.hom := by
    rw [← cancel_epi (K.pOpcycles 0), p_opcyclesMap, ← Category.assoc, he, hπ]
    exact Category.assoc _ _ _
  have hh : homologyMap π 0 =
      K.isoHomologyι₀.hom ≫ e.hom ≫ e'.hom ≫ L.isoHomologyι₀.inv := by
    rw [← cancel_epi K.isoHomologyι₀.inv, ChainComplex.isoHomologyι₀_inv_naturality, hop]
    simp
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso (homologyMap π 0)
  rw [hh]
  infer_instance

noncomputable def quantumProjectiveResolution :
    ProjectiveResolution (ModuleCat.of B A) where
  complex := resolutionComplex
  projective := resolutionComplex_projective
  π := resolutionAugmentation
  quasiIso := ⟨fun n => by
    cases n with
    | zero => exact resolutionAugmentation_exactAt_zero
    | succ n =>
        rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _)]
        exact resolution_exactAt_succ n⟩

end Augmentation

end QuantumExterior

namespace QuantumExteriorRank

private theorem twoPow_injective : Function.Injective (fun n : ℕ => (2 : ℚ) ^ n) :=
  pow_right_injective₀ (by norm_num) (by norm_num)

/-- The two coefficients of the image of `1` in the cochain differential
cannot both vanish for the Nakayama twist at `q = 2`. -/
theorem unit_image_ne_zero (n i : ℕ) (hi : i < n) :
    1 + (-1 : ℚ) ^ n * 2 ^ i * (-1 / 2) ≠ 0 ∨
      (2 : ℚ) ^ (n - i - 1) + (-1 : ℚ) ^ n * (-2) ≠ 0 := by
  by_contra! h
  rcases Nat.even_or_odd n with he | ho
  · have hsign : (-1 : ℚ) ^ n = 1 := he.neg_one_pow
    rw [hsign] at h
    have h₁ : (2 : ℚ) ^ i = (2 : ℚ) ^ 1 := by norm_num; linarith [h.1]
    have h₂ : (2 : ℚ) ^ (n - i - 1) = (2 : ℚ) ^ 1 := by norm_num; linarith [h.2]
    have h₃ := twoPow_injective h₁
    have h₄ := twoPow_injective h₂
    rcases he with ⟨j, hj⟩
    omega
  · have hsign : (-1 : ℚ) ^ n = -1 := ho.neg_one_pow
    rw [hsign] at h
    have hpos : (0 : ℚ) < 2 ^ i := by positivity
    nlinarith [h.1]

/-- Every interior `yx` coordinate is reached from at least one degree-one
basis vector for the same twist. -/
theorem socle_coordinate_reached (n i : ℕ) (hin : i < n) :
    -2 + (-1 : ℚ) ^ n * 2 ^ i * (-1 / 2) ≠ 0 ∨
      (2 : ℚ) ^ (n - i) + (-1 : ℚ) ^ (n + 1) * 2 * (-2) ≠ 0 := by
  by_contra! h
  rcases Nat.even_or_odd n with he | ho
  · have hsign : (-1 : ℚ) ^ n = 1 := he.neg_one_pow
    rw [hsign] at h
    have hp : (0 : ℚ) < 2 ^ i := by positivity
    nlinarith [h.1]
  · have hsign : (-1 : ℚ) ^ n = -1 := ho.neg_one_pow
    have hnext : (-1 : ℚ) ^ (n + 1) = 1 := by rw [pow_succ, hsign]; norm_num
    rw [hnext, hsign] at h
    have h₁ : (2 : ℚ) ^ i = (2 : ℚ) ^ 2 := by norm_num; linarith [h.1]
    have h₂ : (2 : ℚ) ^ (n - i) = (2 : ℚ) ^ 2 := by norm_num; linarith [h.2]
    have h₃ := twoPow_injective h₁
    have h₄ := twoPow_injective h₂
    rcases ho with ⟨j, hj⟩
    omega

/-- The first and last `yx` coordinates also have nonzero coefficients. -/
theorem boundary_socle_coordinates_reached (n : ℕ) :
    (-2 : ℚ) + (-1 : ℚ) ^ n * (-1 / 2) ≠ 0 ∧
      (1 : ℚ) + (-1 : ℚ) ^ (n + 1) * 2 * (-2) ≠ 0 := by
  rcases Nat.even_or_odd n with he | ho
  · have h : (-1 : ℚ) ^ n = 1 := he.neg_one_pow
    norm_num [h, pow_succ]
  · have h : (-1 : ℚ) ^ n = -1 := ho.neg_one_pow
    norm_num [h, pow_succ]

/-- In consecutive differentials, the two contributions to the only
possible degree-two output cancel. -/
theorem consecutive_coefficients_cancel (n i : ℕ) (hi : i < n) :
    (1 + (-1 : ℚ) ^ n * 2 ^ i * (-1 / 2)) *
        (2 ^ (n - i) + (-1 : ℚ) ^ (n + 2) * 2 * (-2)) +
      ((2 : ℚ) ^ (n - i - 1) + (-1 : ℚ) ^ n * (-2)) *
        (-2 + (-1 : ℚ) ^ (n + 1) * 2 ^ (i + 1) * (-1 / 2)) = 0 := by
  have hp : (2 : ℚ) ^ (n - i) = (2 : ℚ) ^ (n - i - 1) * 2 := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hp]
  simp only [pow_succ]
  ring

/-- The ranks from the quantum exterior calculation imply exactness in positive degree. -/
theorem exact_of_differential_ranks {U V W : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] [AddCommGroup W] [Module ℚ W]
    (d : U →ₗ[ℚ] V) (e : V →ₗ[ℚ] W) (hzero : e.comp d = 0) (n : ℕ)
    (hd : Module.finrank ℚ d.range = 2 * n + 1)
    (he : Module.finrank ℚ e.range = 2 * (n + 1) + 1)
    (hv : Module.finrank ℚ V = 4 * (n + 1)) : d.range = e.ker := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (by simpa using LinearMap.congr_fun hzero x)
  · have h := e.finrank_range_add_finrank_ker
    rw [hd, he, hv] at *
    omega

abbrev Coordinates (n : ℕ) :=
  (Fin n → ℚ) × (Fin n → ℚ) × (Fin n → ℚ) × (Fin n → ℚ)

abbrev RankCoordinates (n : ℕ) := (Fin n → ℚ) × (Fin (n + 1) → ℚ)

def gather {n : ℕ} (c e : Fin n → ℚ) : Coordinates n →ₗ[ℚ] RankCoordinates n where
  toFun v :=
    (v.1, Fin.snoc (α := fun _ => ℚ) (fun i => c i * v.2.2.1 i) 0 + Fin.cons (α := fun _ => ℚ) 0 (fun i => e i * v.2.1 i))
  map_add' v w := by
    apply Prod.ext
    · rfl
    · funext j
      change Fin.snoc (α := fun _ => ℚ) (fun i => c i * (v.2.2.1 i + w.2.2.1 i)) 0 j +
          Fin.cons (α := fun _ => ℚ) 0 (fun i => e i * (v.2.1 i + w.2.1 i)) j = _
      have hc : Fin.snoc (α := fun _ => ℚ) (fun i => c i * (v.2.2.1 i + w.2.2.1 i)) 0 j =
          Fin.snoc (α := fun _ => ℚ) (fun i => c i * v.2.2.1 i) 0 j +
          Fin.snoc (α := fun _ => ℚ) (fun i => c i * w.2.2.1 i) 0 j :=
        Fin.lastCases (by simp) (fun i => by simp [mul_add]) j
      have he : Fin.cons (α := fun _ => ℚ) 0 (fun i => e i * (v.2.1 i + w.2.1 i)) j =
          Fin.cons (α := fun _ => ℚ) 0 (fun i => e i * v.2.1 i) j +
          Fin.cons (α := fun _ => ℚ) 0 (fun i => e i * w.2.1 i) j :=
        Fin.cases (by simp) (fun i => by simp [mul_add]) j
      rw [hc, he]
      simp only [Prod.snd_add, Pi.add_apply]
      abel
  map_smul' r v := by
    apply Prod.ext
    · rfl
    · funext j
      change Fin.snoc (α := fun _ => ℚ) (fun i => c i * (r * v.2.2.1 i)) 0 j +
          Fin.cons (α := fun _ => ℚ) 0 (fun i => e i * (r * v.2.1 i)) j = _
      have hc : Fin.snoc (α := fun _ => ℚ) (fun i => c i * (r * v.2.2.1 i)) 0 j =
          r * Fin.snoc (α := fun _ => ℚ) (fun i => c i * v.2.2.1 i) 0 j :=
        Fin.lastCases (by simp) (fun i => by simp; ring) j
      have he : Fin.cons (α := fun _ => ℚ) 0 (fun i => e i * (r * v.2.1 i)) j =
          r * Fin.cons (α := fun _ => ℚ) 0 (fun i => e i * v.2.1 i) j :=
        Fin.cases (by simp) (fun i => by simp; ring) j
      rw [hc, he]
      change _ = r * (_ + _)
      ring

def spread {n : ℕ} (a b : Fin n → ℚ) : RankCoordinates n →ₗ[ℚ] Coordinates (n + 1) where
  toFun v :=
    (0, Fin.snoc (α := fun _ => ℚ) (fun i => a i * v.1 i) 0, Fin.cons (α := fun _ => ℚ) 0 (fun i => b i * v.1 i), v.2)
  map_add' v w := by
    refine Prod.ext (by simp) (Prod.ext ?_ (Prod.ext ?_ rfl))
    · funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp
      · simp [mul_add]
    · funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp
      · simp [mul_add]
  map_smul' r v := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
    · simp
    · funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp
      · simp
        ring
    · funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp
      · simp
        ring

theorem spread_injective {n : ℕ} (a b : Fin n → ℚ)
    (h : ∀ i, a i ≠ 0 ∨ b i ≠ 0) : Function.Injective (spread a b) := by
  intro v w hvw
  apply Prod.ext
  · funext i
    rcases h i with ha | hb
    · have hh := congrArg (fun z : Coordinates (n + 1) => z.2.1 i.castSucc) hvw
      change Fin.snoc (α := fun _ => ℚ) (fun k => a k * v.1 k) 0 i.castSucc =
        Fin.snoc (α := fun _ => ℚ) (fun k => a k * w.1 k) 0 i.castSucc at hh
      simp only [Fin.snoc_castSucc] at hh
      exact mul_left_cancel₀ ha hh
    · have hh := congrArg (fun z : Coordinates (n + 1) => z.2.2.1 i.succ) hvw
      change Fin.cons (α := fun _ => ℚ) 0 (fun k => b k * v.1 k) i.succ =
        Fin.cons (α := fun _ => ℚ) 0 (fun k => b k * w.1 k) i.succ at hh
      simp only [Fin.cons_succ] at hh
      exact mul_left_cancel₀ hb hh
  · exact congrArg (fun z : Coordinates (n + 1) => z.2.2.2) hvw

theorem gather_surjective {n : ℕ} (c e : Fin n → ℚ)
    (h : ∀ j, Fin.snoc (α := fun _ => ℚ) c 0 j ≠ 0 ∨ Fin.cons (α := fun _ => ℚ) 0 e j ≠ 0) :
    Function.Surjective (gather c e) := by
  intro v
  let u : Fin n → ℚ := fun i =>
    if Fin.snoc (α := fun _ => ℚ) c 0 i.succ = 0 then v.2 i.succ / e i else 0
  let t : Fin n → ℚ := fun i => v.2 i.castSucc / c i
  refine ⟨(v.1, u, t, 0), Prod.ext rfl ?_⟩
  let cp := Fin.snoc (α := fun _ => ℚ) c 0
  have ht (j : Fin (n + 1)) :
      Fin.snoc (α := fun _ => ℚ) (fun i => c i * t i) 0 j =
        if cp j ≠ 0 then v.2 j else 0 := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [cp]
    · by_cases hc : c i = 0
      · simp [cp, t, hc]
      · simp [cp, t, hc, mul_div_cancel₀]
  have hu (j : Fin (n + 1)) :
      Fin.cons (α := fun _ => ℚ) 0 (fun i => e i * u i) j =
        if cp j = 0 then v.2 j else 0 := by
    refine Fin.cases ?_ (fun i => ?_) j
    · have hh := h 0
      simp at hh
      simp [cp, hh]
    · by_cases hc : cp i.succ = 0
      · have he : e i ≠ 0 := by
          simpa [cp, hc] using h i.succ
        simp [cp, u, hc, mul_div_cancel₀, he]
      · simp [cp, u, hc]
  funext j
  change Fin.snoc (α := fun _ => ℚ) (fun i => c i * t i) 0 j + Fin.cons (α := fun _ => ℚ) 0 (fun i => e i * u i) j = v.2 j
  rw [ht, hu]
  by_cases hc : cp j = 0 <;> simp [hc]

def dA (n : ℕ) (i : Fin n) : ℚ := 1 + (-1 : ℚ) ^ n * 2 ^ (i : ℕ) * (-1 / 2)
def dB (n : ℕ) (i : Fin n) : ℚ := 2 ^ (n - (i : ℕ) - 1) + (-1 : ℚ) ^ n * (-2)
def dC (n : ℕ) (i : Fin n) : ℚ := -2 + (-1 : ℚ) ^ n * 2 ^ (i : ℕ) * (-1 / 2)
def dE (n : ℕ) (i : Fin n) : ℚ := 2 ^ (n - (i : ℕ) - 1) + (-1 : ℚ) ^ (n + 1) * 2 * (-2)

def differential (n : ℕ) : Coordinates n →ₗ[ℚ] Coordinates (n + 1) :=
  (spread (dA n) (dB n)).comp (gather (dC n) (dE n))

private theorem socle_covered (n : ℕ) (hn : 0 < n) (j : Fin (n + 1)) :
    Fin.snoc (α := fun _ => ℚ) (dC n) 0 j ≠ 0 ∨ Fin.cons (α := fun _ => ℚ) 0 (dE n) j ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  refine Fin.lastCases ?_ (fun i => Fin.cases ?_ (fun k => ?_) i) j
  · have hz : m + 1 - m - 1 = 0 := by omega
    simpa [Fin.cons_last, dE, hz] using (boundary_socle_coordinates_reached (m + 1)).2
  · simpa [dC] using (boundary_socle_coordinates_reached (m + 1)).1
  · have hi := k.isLt
    have hh := socle_coordinate_reached (m + 1) (k.val + 1) (by omega)
    have hsub : m + 1 - (k.val + 1) = m + 1 - k.val - 1 := by omega
    simp only [Fin.snoc_castSucc]
    rw [Fin.castSucc_succ, Fin.cons_succ]
    simpa [dC, dE, hsub] using hh

theorem differential_rank (n : ℕ) (hn : 0 < n) :
    Module.finrank ℚ (differential n).range = 2 * n + 1 := by
  have hs := spread_injective (dA n) (dB n) (fun i => unit_image_ne_zero n i i.isLt)
  have hg := gather_surjective (dC n) (dE n) (socle_covered n hn)
  rw [differential, LinearMap.range_comp, LinearMap.range_eq_top.mpr hg, Submodule.map_top,
    LinearMap.finrank_range_of_inj hs]
  simp [RankCoordinates, Module.finrank_prod]
  omega

theorem differential_apply (n : ℕ) (v : Coordinates n) :
    differential n v =
      (0, Fin.snoc (α := fun _ => ℚ) (fun i => dA n i * v.1 i) 0,
        Fin.cons (α := fun _ => ℚ) 0 (fun i => dB n i * v.1 i),
        Fin.snoc (α := fun _ => ℚ) (fun i => dC n i * v.2.2.1 i) 0 +
          Fin.cons (α := fun _ => ℚ) 0 (fun i => dE n i * v.2.1 i)) := rfl

theorem differential_comp_zero (n : ℕ) :
    (differential (n + 1)).comp (differential n) = 0 := by
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, differential_apply]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext j
    exact Fin.lastCases (by simp) (fun i => by simp) j
  · funext j
    exact Fin.cases (by simp) (fun i => by simp) j
  · funext j
    refine Fin.lastCases ?_ (fun i => Fin.cases ?_ (fun k => ?_) i) j
    · simp [Fin.cons_last]
    · simp
    · simp only [Pi.add_apply, Fin.snoc_castSucc, Fin.cons_succ, Prod.snd_zero, Pi.zero_apply]
      have hk : k.succ.castSucc = k.castSucc.succ := Fin.castSucc_succ k
      rw [hk, Fin.cons_succ, Fin.snoc_castSucc]
      have hcancel :
          dA n k * dE (n + 1) k.castSucc + dB n k * dC (n + 1) k.succ = 0 := by
        have hsub : n + 1 - k.val - 1 = n - k.val := by omega
        simpa [dA, dB, dC, dE, hsub] using consecutive_coefficients_cancel n k.val k.isLt
      linear_combination (v.1 k) * hcancel

theorem differential_exact (n : ℕ) (hn : 0 < n) :
    (differential n).range = (differential (n + 1)).ker := by
  exact exact_of_differential_ranks _ _ (differential_comp_zero n) n
    (differential_rank n hn) (differential_rank _ (by omega))
    (by simp [Coordinates, Module.finrank_prod]; omega)

end QuantumExteriorRank

namespace QuantumExteriorRank

open CategoryTheory CategoryTheory.Abelian

/-- The explicit differentials compute positive Ext once their coordinates
have been identified on Hom out of a projective resolution. -/
theorem ext_vanishes_of_resolution_coordinates
    {C : Type*} [Category C] [Abelian C] [HasExt C] {X Y : C}
    (P : ProjectiveResolution X)
    (e : ∀ n, (P.complex.X n ⟶ Y) ≃+ Coordinates (n + 1))
    (hcompat : ∀ n (f : P.complex.X n ⟶ Y),
      e (n + 1) (P.complex.d (n + 1) n ≫ f) = differential (n + 1) (e n f))
    (n : ℕ) (hn : 0 < n) : Subsingleton (Ext X Y n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  apply subsingleton_of_forall_eq (0 : Ext X Y (m + 1))
  intro α
  obtain ⟨f, hf, rfl⟩ := P.extMk_surjective α (m + 2) rfl
  refine (P.extMk_eq_zero_iff f (m + 2) rfl hf m rfl).mpr ?_
  have hz : differential (m + 2) (e (m + 1) f) = 0 := by
    rw [← hcompat, hf, map_zero]
  have hmem : e (m + 1) f ∈ (differential (m + 1)).range := by
    rw [differential_exact (m + 1) (Nat.succ_pos m)]
    exact LinearMap.mem_ker.mpr hz
  obtain ⟨v, hv⟩ := hmem
  refine ⟨(e m).symm v, (e (m + 1)).injective ?_⟩
  rw [hcompat, AddEquiv.apply_symm_apply, hv]

end QuantumExteriorRank

namespace OMA.S_mo_314142

variable (K A : Type) [Field K] [Ring A] [Algebra K A]

open CategoryTheory CategoryTheory.Abelian

/-- The pairing defined by a linear trace on the algebra. -/
private def traceForm (τ : Module.Dual K A) : A →ₗ[K] Module.Dual K A :=
  { toFun := fun a => τ.comp (LinearMap.mulRight K a)
    map_add' := by intros; ext; simp [mul_add]
    map_smul' := by intro r a; ext x; simp }

/-- Twist the right action of the enveloping algebra by `σ`. -/
def rightTwist (σ : A ≃ₐ[K] A) : A ⊗[K] Aᵐᵒᵖ ≃ₐ[K] A ⊗[K] Aᵐᵒᵖ :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[K] A) (AlgEquiv.op σ)

/-- A nondegenerate Frobenius functional with the indicated cyclicity identifies
its dual bimodule with the regular bimodule after twisting the right action. -/
noncomputable def dualIsoOfTwistedTrace (σ : A ≃ₐ[K] A) (τ : Module.Dual K A)
    (htrace : ∀ x y : A, τ (x * y) = τ (y * σ x))
    (hbij : Function.Bijective (traceForm K A τ)) :
    letI : Module (A ⊗[K] Aᵐᵒᵖ) (Module.Dual K A) :=
      Module.compHom _ (dualAction K A).toRingHom
    letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
    (ModuleCat.restrictScalars (rightTwist K A σ).toRingEquiv.toRingHom).obj
      (ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) A) ≅ ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) (Module.Dual K A) := by
  letI : Module (A ⊗[K] Aᵐᵒᵖ) (Module.Dual K A) :=
    Module.compHom _ (dualAction K A).toRingHom
  let T := traceForm K A τ
  let regular : ModuleCat (A ⊗[K] Aᵐᵒᵖ) :=
    @ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) _ A _ (instModuleTensorProductMop K A)
  let twisted := (ModuleCat.restrictScalars (rightTwist K A σ).toRingEquiv.toRingHom).obj regular
  let f : twisted →ₗ[A ⊗[K] Aᵐᵒᵖ] Module.Dual K A := by
    refine
      { toFun := fun a => T (show A from a)
        map_add' := fun a b => T.map_add (show A from a) (show A from b)
        map_smul' := fun t a => ?_ }
    let aa : A := a
    change T (TensorProduct.Algebra.moduleAux (rightTwist K A σ t) aa) = dualAction K A t (T aa)
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply, T.map_zero]
    | tmul b c =>
        ext x
        change τ (x * TensorProduct.Algebra.moduleAux (rightTwist K A σ (b ⊗ₜ[K] c)) aa) =
          dualAction K A (b ⊗ₜ[K] c) (T aa) x
        rw [show rightTwist K A σ (b ⊗ₜ[K] c) = b ⊗ₜ[K] (AlgEquiv.op σ c) from rfl,
          TensorProduct.Algebra.moduleAux_apply]
        simp only [dualAction, Algebra.TensorProduct.lift_tmul, Module.End.mul_apply]
        change τ (x * (b * (aa * σ c.unop))) = τ (c.unop * (x * b) * aa)
        simpa only [mul_assoc] using (htrace c.unop (x * b * aa)).symm
    | add t u ht hu =>
        simp only [map_add, LinearMap.add_apply, ht, hu]

  exact (LinearEquiv.ofBijective f (show Function.Bijective f from hbij)).toModuleIso

/-- Pull back both arguments of Ext along the inverse right twist. -/
noncomputable def extEquivOfTwistedTrace (σ : A ≃ₐ[K] A) (τ : Module.Dual K A)
    (htrace : ∀ x y : A, τ (x * y) = τ (y * σ x))
    (hbij : Function.Bijective (traceForm K A τ)) (n : ℕ) :
    letI : Module (A ⊗[K] Aᵐᵒᵖ) (Module.Dual K A) :=
      Module.compHom _ (dualAction K A).toRingHom
    letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
    let R := ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) A
    let E := ModuleCat.restrictScalarsEquivalenceOfRingEquiv (rightTwist K A σ).toRingEquiv
    Ext R (E.inverse.obj R) n ≃+
      Ext (ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) (Module.Dual K A)) R n := by
  letI : Module (A ⊗[K] Aᵐᵒᵖ) (Module.Dual K A) :=
    Module.compHom _ (dualAction K A).toRingHom
  letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
  let R := ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) A
  let D := ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) (Module.Dual K A)
  let E := ModuleCat.restrictScalarsEquivalenceOfRingEquiv (rightTwist K A σ).toRingEquiv
  let i : E.functor.obj R ≅ D := dualIsoOfTwistedTrace K A σ τ htrace hbij
  let Y := E.inverse.obj R
  let equiv := AddEquiv.ofBijective (E.functor.mapExtAddHom R Y n)
    (E.functor.mapExt_bijective_of_preservesProjectiveObjects R Y n)
  let changeSource := ((extFunctor n).mapIso i.symm.op).app (E.functor.obj Y)
  let changeTarget := (extFunctorObj D n).mapIso (E.counitIso.app R)
  exact (equiv.trans changeSource.addCommGroupIsoToAddEquiv).trans
    changeTarget.addCommGroupIsoToAddEquiv

end OMA.S_mo_314142

namespace QuantumExterior

open CategoryTheory CategoryTheory.Abelian
open OMA.S_mo_314142

abbrev Enveloping := A ⊗[ℚ] Aᵐᵒᵖ

abbrev Regular : ModuleCat Enveloping :=
  @ModuleCat.of Enveloping _ A _ (instModuleTensorProductMop ℚ A)

noncomputable abbrev InverseTwist : ModuleCat Enveloping :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
    (rightTwist ℚ A sigma).toRingEquiv).inverse.obj Regular

/-- The remaining Ext vanishing would refute the exact statement on main. -/
theorem refutes_of_twisted_ext_vanishing
    (hvanish : ∀ n, 0 < n → Subsingleton (Ext Regular InverseTwist n)) :
    ¬ (∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A],
      ¬ IsSemisimpleRing A →
      letI : Module (A ⊗[K] Aᵐᵒᵖ) (Module.Dual K A) :=
        Module.compHom _ (dualAction K A).toRingHom
      letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
      ∃ i : ℕ, 0 < i ∧
        Nontrivial (Ext (ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) (Module.Dual K A))
          (ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) A) i)) := by
  intro h
  obtain ⟨n, hn, hnt⟩ := h ℚ A not_semisimple
  have e := extEquivOfTwistedTrace ℚ A sigma trace twisted_trace tracePairing_bijective n
  let := hvanish n hn
  have hs := e.symm.injective.subsingleton
  exact (not_nontrivial_iff_subsingleton.mpr hs) hnt

end QuantumExterior

open scoped TensorProduct
open CategoryTheory MulOpposite OMA.S_mo_314142

namespace QuantumExterior

private lemma scalar_coordinates (r : ℚ) (a : A) :
    coeff (r • a) = (r * c0 a, r * c1 a, r * c2 a, r * c3 a) := rfl

private theorem sigma_symm_x : sigma.symm x = (-1 / 2 : ℚ) • x := by
  apply sigma.injective
  rw [AlgEquiv.apply_symm_apply, map_smul]
  have h : sigma x = mk 0 (-2) 0 0 := by
    change twistHom x = _
    apply ext <;> norm_num [x, twistHom]
  rw [h]
  apply ext <;> norm_num [x, scalar_coordinates]

private theorem sigma_symm_y : sigma.symm y = (-2 : ℚ) • y := by
  apply sigma.injective
  rw [AlgEquiv.apply_symm_apply, map_smul]
  have h : sigma y = mk 0 0 (-1 / 2) 0 := by
    change twistHom y = _
    apply ext <;> norm_num [y, twistHom]
  rw [h]
  apply ext <;> norm_num [y, scalar_coordinates]

private def unTwist (z : InverseTwist) : A := z

private theorem unTwist_add (a b : InverseTwist) :
    unTwist (a + b) = unTwist a + unTwist b := rfl

private theorem twisted_tmul (a b : A) (z : InverseTwist) :
    unTwist ((a ⊗ₜ[ℚ] op b) • z) = a * (unTwist z * sigma.symm b) := by
  change TensorProduct.Algebra.moduleAux ((rightTwist ℚ A sigma).symm (a ⊗ₜ[ℚ] op b)) (unTwist z) = _
  rw [show (rightTwist ℚ A sigma).symm (a ⊗ₜ[ℚ] op b) =
    a ⊗ₜ[ℚ] op (sigma.symm b) from rfl]
  rw [TensorProduct.Algebra.moduleAux_apply]
  rfl

theorem twisted_xBoundary (n i : ℕ) (a : InverseTwist) :
    unTwist (xBoundary n i • a) =
      x * unTwist a + ((-1 : ℚ) ^ n * 2 ^ i * (-1 / 2)) • (unTwist a * x) := by
  rw [xBoundary, add_smul, unTwist_add]
  change unTwist ((x ⊗ₜ[ℚ] op 1) • a) +
    unTwist ((((-1 : ℚ) ^ n * 2 ^ i) • ((1 : A) ⊗ₜ[ℚ] op x)) • a) = _
  rw [TensorProduct.smul_tmul', twisted_tmul, twisted_tmul, map_one, mul_one, sigma_symm_x]
  simp [smul_smul]
  congr 1; ring

theorem twisted_yBoundary (n i : ℕ) (a : InverseTwist) :
    unTwist (yBoundary n i • a) =
      ((2 : ℚ) ^ (n - i - 1)) • (y * unTwist a) + ((-1 : ℚ) ^ n * (-2)) • (unTwist a * y) := by
  rw [yBoundary, add_smul, unTwist_add]
  change unTwist ((((2 : ℚ) ^ (n - i - 1)) • (y ⊗ₜ[ℚ] op 1)) • a) +
    unTwist ((((-1 : ℚ) ^ n) • ((1 : A) ⊗ₜ[ℚ] op y)) • a) = _
  rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', twisted_tmul, twisted_tmul,
    map_one, mul_one, sigma_symm_y]
  simp [smul_smul]
  congr 1; ring

private def generator {m : ℕ} (i : Fin m) : Fin m → B := Pi.single i 1

private theorem boundary_generator {n : ℕ} (i : Fin (n + 1)) :
    boundary n (generator i) =
      Fin.snoc (α := fun _ => Fin n → B) (fun j : Fin n => xBoundary n j • generator j) 0 i +
      Fin.cons (α := fun _ => Fin n → B) 0 (fun j : Fin n => yBoundary n j • generator j) i := by
  funext j
  have hx :
      Fin.snoc (α := fun _ => Fin n → B) (fun k : Fin n => xBoundary n k • generator k) 0 i j =
        generator i j.castSucc * xBoundary n j := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · have h : Fin.last n ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
      simp [generator, Ne.symm h]
    · by_cases h : k = j
      · subst k
        simp [generator]
      · have hh : k.castSucc ≠ j.castSucc := fun he => h (Fin.castSucc_injective _ he)
        simp [generator, Ne.symm h, Ne.symm hh]
  have hy :
      Fin.cons (α := fun _ => Fin n → B) 0 (fun k : Fin n => yBoundary n k • generator k) i j =
        generator i j.succ * yBoundary n j := by
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [generator, Fin.succ_ne_zero]
    · by_cases h : k = j
      · subst k
        simp [generator]
      · have hh : k.succ ≠ j.succ := fun he => h (Fin.succ_injective _ he)
        simp [generator, Ne.symm h, Ne.symm hh]
  exact (congrArg₂ (· + ·) hx hy).symm

private noncomputable def valuesEquiv (m : ℕ) :
    (Fin m → InverseTwist) ≃+ QuantumExteriorRank.Coordinates m where
  toFun v := (fun j => c0 (unTwist (v j)), fun j => c1 (unTwist (v j)),
    fun j => c2 (unTwist (v j)), fun j => c3 (unTwist (v j)))
  invFun v j := mk (v.1 j) (v.2.1 j) (v.2.2.1 j) (v.2.2.2 j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] private lemma valuesEquiv_0 {m : ℕ} (v : Fin m → InverseTwist) (j : Fin m) :
    (valuesEquiv m v).1 j = c0 (unTwist (v j)) := rfl

@[simp] private lemma valuesEquiv_1 {m : ℕ} (v : Fin m → InverseTwist) (j : Fin m) :
    (valuesEquiv m v).2.1 j = c1 (unTwist (v j)) := rfl

@[simp] private lemma valuesEquiv_2 {m : ℕ} (v : Fin m → InverseTwist) (j : Fin m) :
    (valuesEquiv m v).2.2.1 j = c2 (unTwist (v j)) := rfl

@[simp] private lemma valuesEquiv_3 {m : ℕ} (v : Fin m → InverseTwist) (j : Fin m) :
    (valuesEquiv m v).2.2.2 j = c3 (unTwist (v j)) := rfl

private noncomputable def evaluateHom (n : ℕ) :
    (ModuleCat.of B (Fin n → B) ⟶ InverseTwist) ≃+ (Fin n → InverseTwist) :=
  ModuleCat.homAddEquiv.trans
    (((Pi.basisFun B (Fin n)).constr ℕ).symm.toAddEquiv)

private theorem evaluateHom_apply (n : ℕ)
    (f : ModuleCat.of B (Fin n → B) ⟶ InverseTwist) (i : Fin n) :
    evaluateHom n f i = f (generator i) := by
  change f ((Pi.basisFun B (Fin n)) i) = _
  rw [Pi.basisFun_apply]
  rfl

private theorem evaluateHom_boundary (n : ℕ)
    (f : ModuleCat.of B (Fin n → B) ⟶ InverseTwist) (i : Fin (n + 1)) :
    evaluateHom (n + 1) (ModuleCat.ofHom (boundary n) ≫ f) i =
      Fin.snoc (α := fun _ => ↑InverseTwist) (fun j : Fin n => xBoundary n j • evaluateHom n f j) 0 i +
      Fin.cons (α := fun _ => ↑InverseTwist) 0 (fun j : Fin n => yBoundary n j • evaluateHom n f j) i := by
  rw [evaluateHom_apply]
  change f.hom (boundary n (generator i)) = _
  rw [boundary_generator, map_add]
  congr 1
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp [evaluateHom_apply, map_smul]
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [evaluateHom_apply, map_smul]

open QuantumExteriorRank

private theorem coordinates_xBoundary {n : ℕ} (i : Fin n) (a : InverseTwist) :
    coeff (unTwist (xBoundary n i • a)) =
      (0, dA n i * c0 (unTwist a), 0, dC n i * c2 (unTwist a)) := by
  rw [twisted_xBoundary]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals simp [x, scalar_coordinates, dA, dC] <;> ring

private theorem coordinates_yBoundary {n : ℕ} (i : Fin n) (a : InverseTwist) :
    coeff (unTwist (yBoundary n i • a)) =
      (0, 0, dB n i * c0 (unTwist a), dE n i * c1 (unTwist a)) := by
  rw [twisted_yBoundary]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals simp [y, scalar_coordinates, dB, dE, pow_succ (-1 : ℚ)] <;> ring

private theorem unTwist_zero : unTwist 0 = 0 := rfl

private theorem values_snoc (n : ℕ) (v : Fin n → InverseTwist) :
    valuesEquiv (n + 1) (Fin.snoc (α := fun _ => ↑InverseTwist) (fun j : Fin n => xBoundary n j • v j) 0) =
      (0, Fin.snoc (α := fun _ => ℚ) (fun j : Fin n => dA n j * c0 (unTwist (v j))) 0, 0,
        Fin.snoc (α := fun _ => ℚ) (fun j : Fin n => dC n j * c2 (unTwist (v j))) 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals
    funext j
    refine Fin.lastCases (by simp [unTwist_zero]) (fun i => ?_) j
    simp [c0, c1, c2, c3, coordinates_xBoundary]

private theorem values_cons (n : ℕ) (v : Fin n → InverseTwist) :
    valuesEquiv (n + 1) (Fin.cons (α := fun _ => ↑InverseTwist) 0 (fun j : Fin n => yBoundary n j • v j)) =
      (0, 0, Fin.cons (α := fun _ => ℚ) 0 (fun j : Fin n => dB n j * c0 (unTwist (v j))),
        Fin.cons (α := fun _ => ℚ) 0 (fun j : Fin n => dE n j * c1 (unTwist (v j)))) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals
    funext j
    refine Fin.cases (by simp [unTwist_zero]) (fun i => ?_) j
    simp [c0, c1, c2, c3, coordinates_yBoundary]

noncomputable def homCoordinates (n : ℕ) :
    (ModuleCat.of B (Fin n → B) ⟶ InverseTwist) ≃+ Coordinates n :=
  (evaluateHom n).trans (valuesEquiv n)

theorem homCoordinates_compatible (n : ℕ) (f : ModuleCat.of B (Fin n → B) ⟶ InverseTwist) :
    homCoordinates (n + 1) (ModuleCat.ofHom (boundary n) ≫ f) =
      differential n (homCoordinates n f) := by
  let v := evaluateHom n f
  have h : evaluateHom (n + 1) (ModuleCat.ofHom (boundary n) ≫ f) =
      Fin.snoc (α := fun _ => ↑InverseTwist) (fun j : Fin n => xBoundary n j • v j) 0 +
      Fin.cons (α := fun _ => ↑InverseTwist) 0 (fun j : Fin n => yBoundary n j • v j) :=
    funext (evaluateHom_boundary n f)
  change valuesEquiv (n + 1) (evaluateHom (n + 1) _) = differential n (valuesEquiv n v)
  rw [h, map_add, values_snoc, values_cons, differential_apply]
  simp

end QuantumExterior

namespace QuantumExterior

open CategoryTheory CategoryTheory.Abelian QuantumExteriorRank

theorem twisted_ext_vanishes (n : ℕ) (hn : 0 < n) :
    Subsingleton (Ext Regular InverseTwist n) := by
  refine ext_vanishes_of_resolution_coordinates quantumProjectiveResolution
    (fun j => homCoordinates (j + 1)) ?_ n hn
  intro j f
  change homCoordinates (j + 2) (resolutionComplex.d (j + 1) j ≫ f) =
    differential (j + 1) (homCoordinates (j + 1) f)
  rw [resolutionComplex_d]
  exact homCoordinates_compatible (j + 1) f

end QuantumExterior

/-- The rational exterior algebra with relation `xy = -2yx` is a counterexample.
The free bimodule complex and its twisted cochain calculation follow Bergh,
*On the Hochschild (co)homology of quantum exterior algebras*,
https://arxiv.org/abs/0708.3912. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314142.main) :=
  QuantumExterior.refutes_of_twisted_ext_vanishing QuantumExterior.twisted_ext_vanishes
