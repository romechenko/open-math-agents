import OMAStatements.S_mo_219592

/-!
The rational cyclotomic subfield has ramification index `p * (p - 1)`.
Ramification in towers gives the same lower bound over the unramified
base prime. The degree of the cyclotomic polynomial gives a matching
upper bound on the extension degree.
-/

open scoped NumberField
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_219592.main := by
  classical
  intro p hp K _ _ P hP hPOver hPUnramified
  let L := CyclotomicField (p ^ 2) K
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have : NumberField L := NumberField.of_module_finite K L
  change IsGalois K L ∧ (∀ a b : L ≃ₐ[K] L, a * b = b * a) ∧ _
  refine ⟨IsCyclotomicExtension.isGalois {p ^ 2} K L, ?_, ?_⟩
  · exact isMulCommutative_iff.mp (IsCyclotomicExtension.isMulCommutative {p ^ 2} K L)
  intro Q hQ hQOver
  let I : Ideal ℤ := Ideal.span ({(p : ℤ)} : Set ℤ)
  have : P.LiesOver I := (Ideal.liesOver_iff P I).2 hPOver.symm
  have : Q.LiesOver P := (Ideal.liesOver_iff Q P).2 hQOver.symm
  have : Q.LiesOver I := Ideal.LiesOver.trans Q P I
  have hTower : Q.ramificationIdx ℤ = Q.ramificationIdx (𝓞 K) := by
    rw [Ideal.ramificationIdx_tower P Q, hPUnramified, one_mul]
  let ζ := IsCyclotomicExtension.zeta (p ^ 2) K L
  have hζ : IsPrimitiveRoot ζ (p ^ 2) := IsCyclotomicExtension.zeta_spec (p ^ 2) K L

  -- The rational cyclotomic subfield gives a lower bound for ramification.
  let F := IntermediateField.adjoin ℚ ({ζ} : Set L)
  have : IsCyclotomicExtension {p ^ 2} ℚ F :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  let T := Q.under (𝓞 F)
  have : Q.LiesOver T := (Ideal.liesOver_iff Q T).2 rfl
  have : T.IsPrime := Ideal.isPrime_of_liesOver Q T
  have : T.LiesOver I := Ideal.LiesOver.tower_bot Q T I
  have hT : T.ramificationIdx ℤ = p * (p - 1) := by
    simpa only [pow_one] using
      (IsCyclotomicExtension.Rat.ramificationIdx_eq_of_prime_pow p 1 F T)
  have hLower : p * (p - 1) ≤ Q.ramificationIdx (𝓞 K) := by
    rw [← hT, ← hTower]
    exact Ideal.ramificationIdx_below_le T Q

  -- The cyclotomic polynomial bounds the relative extension degree.
  have hDegree : Module.finrank K L ≤ p * (p - 1) := by
    have hRoot : aeval ζ (cyclotomic (p ^ 2) K) = 0 := by
      simpa only [aeval_def, eval₂_eq_eval_map, map_cyclotomic, ← IsRoot.def] using
        hζ.isRoot_cyclotomic (pow_pos hp.pos 2)
    have hMin := natDegree_le_of_dvd (minpoly.dvd K ζ hRoot) (cyclotomic_ne_zero (p ^ 2) K)
    rw [natDegree_cyclotomic, Nat.totient_prime_pow_succ hp 1, pow_one] at hMin
    rwa [← hζ.powerBasis_dim K, ← (hζ.powerBasis K).finrank] at hMin

  -- Each prime contributes its ramification index times its positive inertia degree.
  have hPNonzero : P ≠ ⊥ := by
    intro hBot
    rw [hBot, Ideal.comap_bot_of_injective (algebraMap ℤ (𝓞 K))
      (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))] at hPOver
    exact hp.ne_zero (Int.natCast_eq_zero.mp (Ideal.span_singleton_eq_bot.mp hPOver.symm))
  have : P.IsMaximal := hP.isMaximal hPNonzero
  let q : P.primesOver (𝓞 L) := Ideal.primesOver.mk P Q
  have hContribution :
      Q.ramificationIdx (𝓞 K) ≤ Q.ramificationIdx (𝓞 K) * Q.inertiaDeg (𝓞 K) :=
    Nat.le_mul_of_pos_right _ (Q.inertiaDeg_pos (𝓞 K))
  have hSum : Q.ramificationIdx (𝓞 K) * Q.inertiaDeg (𝓞 K) ≤
      ∑ q : P.primesOver (𝓞 L), q.1.ramificationIdx (𝓞 K) * q.1.inertiaDeg (𝓞 K) :=
    Finset.single_le_sum
      (f := fun a : P.primesOver (𝓞 L) => a.1.ramificationIdx (𝓞 K) * a.1.inertiaDeg (𝓞 K))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  rw [Ideal.sum_ramification_inertia_eq_finrank P (𝓞 L),
    ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L] at hSum
  exact le_antisymm (hContribution.trans (hSum.trans hDegree)) hLower
