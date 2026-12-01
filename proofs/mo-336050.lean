import OMAStatements.S_mo_336050
import Mathlib

/-! A perfect triangle with a middle term isomorphic to the sum of its ends splits.
The proof uses finite-ring exactness, detection of null homotopies modulo powers
of maximal ideals, and descent of bounded complexes with finite projective terms. -/


open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace PerfectTriangle

/-- An exact pair of homomorphisms with the cardinality of a split sequence
is surjective at its right-hand term. -/
private theorem surjective_of_exact_card {A B D : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup D] [Finite A] [Finite B] [Finite D]
    (f : A →+ B) (g : B →+ D) (hex : f.range = g.ker)
    (hcard : Nat.card B = Nat.card A * Nat.card D) :
    Function.Surjective g := by
  have hk : Nat.card g.ker ≤ Nat.card A := by
    rw [← hex]
    exact Nat.card_le_card_of_surjective _ f.rangeRestrict_surjective
  have hmul : Nat.card g.ker * Nat.card g.range = Nat.card B := by
    rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index]
  have hb : Nat.card A * Nat.card D ≤ Nat.card A * Nat.card g.range := by
    rw [← hcard, ← hmul]
    exact Nat.mul_le_mul_right _ hk
  have hr : Nat.card D ≤ Nat.card g.range := by
    by_contra! h
    exact (Nat.mul_lt_mul_of_pos_left h Nat.card_pos).not_ge hb
  have hr' := Nat.card_le_card_of_injective (Subtype.val : g.range → D) Subtype.val_injective
  have hh : Function.Surjective (Subtype.val : g.range → D) :=
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, hr'.antisymm hr⟩).2
  intro x
  obtain ⟨⟨y, hy⟩, rfl⟩ := hh x
  exact hy

/-- In a distinguished triangle with finite Hom groups out of the third
object, an isomorphism from the middle object to the sum implies splitting. -/
theorem connecting_eq_zero_of_finite_homs {C : Type*} [Category C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] (T : Triangle C) (hT : T ∈ distTriang C)
    [HasBinaryBiproduct T.obj₁ T.obj₃]
    [Finite (T.obj₃ ⟶ T.obj₁)] [Finite (T.obj₃ ⟶ T.obj₂)] [Finite (T.obj₃ ⟶ T.obj₃)]
    (e : T.obj₂ ≅ T.obj₁ ⊞ T.obj₃) : T.mor₃ = 0 := by
  let f := Preadditive.rightComp T.obj₃ T.mor₁
  let g := Preadditive.rightComp T.obj₃ T.mor₂
  have hex : f.range = g.ker := by
    ext x
    change (∃ y, y ≫ T.mor₁ = x) ↔ x ≫ T.mor₂ = 0
    constructor
    · rintro ⟨y, rfl⟩
      rw [Category.assoc, comp_distTriang_mor_zero₁₂ T hT, comp_zero]
    · intro hx
      obtain ⟨y, hy⟩ := T.coyoneda_exact₂ hT x hx
      exact ⟨y, hy.symm⟩
  let encoding : (T.obj₃ ⟶ T.obj₂) ≃ (T.obj₃ ⟶ T.obj₁) × (T.obj₃ ⟶ T.obj₃) :=
    { toFun := fun u => (u ≫ e.hom ≫ biprod.fst, u ≫ e.hom ≫ biprod.snd)
      invFun := fun u => biprod.lift u.1 u.2 ≫ e.inv
      left_inv := by
        intro u
        rw [← cancel_mono e.hom]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        apply biprod.hom_ext <;> simp
      right_inv := by
        intro u
        apply Prod.ext <;> simp }
  have hcard := (Nat.card_congr encoding).trans (Nat.card_prod _ _)
  obtain ⟨s, hs⟩ := surjective_of_exact_card f g hex hcard (𝟙 T.obj₃)
  change s ≫ T.mor₂ = 𝟙 T.obj₃ at hs
  calc
    T.mor₃ = (s ≫ T.mor₂) ≫ T.mor₃ := by rw [hs, Category.id_comp]
    _ = 0 := by rw [Category.assoc, comp_distTriang_mor_zero₂₃ T hT, comp_zero]

end PerfectTriangle


namespace PerfectTriangle

/-- A boundary approximated modulo every power of a proper ideal of a
Noetherian local ring is already a boundary. -/
theorem mem_range_of_mem_range_sup_pow {R E F : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    [Module.Finite R F] (d : E →ₗ[R] F) (I : Ideal R) (hI : I ≠ ⊤) {x : F}
    (hx : ∀ k : ℕ, x ∈ LinearMap.range d ⊔ I ^ k • (⊤ : Submodule R F)) :
    x ∈ LinearMap.range d := by
  let N := LinearMap.range d
  have hpow (k : ℕ) : N.mkQ x ∈ I ^ k • (⊤ : Submodule R (F ⧸ N)) := by
    have h := Submodule.mem_map_of_mem (f := N.mkQ) (hx k)
    change N.mkQ x ∈ (N ⊔ I ^ k • (⊤ : Submodule R F)).map N.mkQ at h
    simpa only [Submodule.map_sup, Submodule.mkQ_map_self, sup_of_le_right bot_le,
      Submodule.map_smul'', ← LinearMap.range_eq_map, Submodule.range_mkQ] using h
  have hk : N.mkQ x ∈ (⨅ k : ℕ, I ^ k • ⊤ : Submodule R (F ⧸ N)) :=
    (Submodule.mem_iInf _).mpr hpow
  rw [I.iInf_pow_smul_eq_bot_of_isLocalRing hI, Submodule.mem_bot] at hk
  change x ∈ N
  rwa [← Submodule.ker_mkQ N, LinearMap.mem_ker]

end PerfectTriangle


namespace PerfectTriangle

open OMA.S_mo_336050

private theorem finite_component_hom {R : Type} [CommRing R] [Finite R]
    (A B : ModuleCat.{0} R) [Module.Finite R A] [Module.Finite R B] :
    Finite (A ⟶ B) := by
  have : Finite A := Module.finite_of_finite (R := R) (M := A)
  have : Finite B := Module.finite_of_finite (R := R) (M := B)
  refine Finite.of_injective (fun f : A ⟶ B => (f : A → B)) ?_
  intro f g h
  ext a
  exact congrFun h a

private theorem finite_cochain_hom {R : Type} [CommRing R] [Finite R]
    (K L : CochainComplex (ModuleCat.{0} R) ℤ) (lo hi : ℤ)
    [∀ i, Module.Finite R (K.X i)] [∀ i, Module.Finite R (L.X i)]
    (hK : ∀ i : ℤ, i < lo ∨ hi < i → IsZero (K.X i)) :
    Finite (K ⟶ L) := by
  let J := Set.Icc lo hi
  have (i : J) : Finite (K.X i.val ⟶ L.X i.val) :=
    finite_component_hom _ _
  refine Finite.of_injective (fun f : K ⟶ L => fun i : J => f.f i.val) ?_
  intro f g h
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi' : i ∈ J
  · exact congrFun h ⟨i, hi'⟩
  · have hi'' : i < lo ∨ hi < i := by
      change ¬(lo ≤ i ∧ i ≤ hi) at hi'
      omega
    exact (hK i hi'').eq_of_src _ _

private theorem finite_perfect_hom {R : Type} [CommRing R] [Finite R]
    [HasDerivedCategory (ModuleCat.{0} R)] {X Y : DerivedModules R}
    (hX : IsPerfect X) (hY : IsPerfect Y) : Finite (X ⟶ Y) := by
  obtain ⟨K, lo, hi, hK, hKbounded, ⟨eK⟩⟩ := hX
  obtain ⟨L, _, _, hL, _, ⟨eL⟩⟩ := hY
  have (i : ℤ) : Module.Finite R (K.X i) := (hK i).1
  have (i : ℤ) : Module.Finite R (L.X i) := (hL i).1
  have (i : ℤ) : Module.Projective R (K.X i) := (hK i).2
  have (i : ℤ) : Projective (K.X i) := inferInstance
  have : K.IsStrictlyLE hi := (K.isStrictlyLE_iff hi).mpr
    (fun i h => hKbounded i (Or.inr h))
  have : K.IsKProjective := CochainComplex.isKProjective_of_projective K hi
  have : Finite (K ⟶ L) := finite_cochain_hom K L lo hi hKbounded
  let Qₕ := HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ)
  have : Finite (Qₕ.obj K ⟶ Qₕ.obj L) :=
    Finite.of_surjective (Qₕ.map : (K ⟶ L) → _) Qₕ.map_surjective
  have : Finite (DerivedCategory.Qh.obj (Qₕ.obj K) ⟶ DerivedCategory.Qh.obj (Qₕ.obj L)) :=
    Finite.of_surjective (DerivedCategory.Qh.map : (Qₕ.obj K ⟶ Qₕ.obj L) → _)
      (CochainComplex.IsKProjective.Qh_map_bijective K (Qₕ.obj L)).surjective
  let α := DerivedCategory.quotientCompQhIso (ModuleCat.{0} R)
  let e₁ : DerivedCategory.Qh.obj (Qₕ.obj K) ≅ X := α.app K ≪≫ eK
  let e₂ : DerivedCategory.Qh.obj (Qₕ.obj L) ≅ Y := α.app L ≪≫ eL
  exact Finite.of_equiv (DerivedCategory.Qh.obj (Qₕ.obj K) ⟶ DerivedCategory.Qh.obj (Qₕ.obj L))
    (Iso.homCongr e₁ e₂)

/-- The exact statement of MO 336050 for finite ground rings. -/
theorem connecting_eq_zero_over_finite_ring (R : Type) [CommRing R] [Finite R]
    [HasDerivedCategory (ModuleCat.{0} R)]
    (T : Triangle (DerivedModules R)) (h : T ∈ distTriang (DerivedModules R))
    (h₁ : IsPerfect T.obj₁) (h₂ : IsPerfect T.obj₂) (h₃ : IsPerfect T.obj₃)
    (e : Nonempty (T.obj₂ ≅ T.obj₁ ⊞ T.obj₃)) :
    T.mor₃ = 0 := by
  have : Finite (T.obj₃ ⟶ T.obj₁) := finite_perfect_hom h₃ h₁
  have : Finite (T.obj₃ ⟶ T.obj₂) := finite_perfect_hom h₃ h₂
  have : Finite (T.obj₃ ⟶ T.obj₃) := finite_perfect_hom h₃ h₃
  obtain ⟨iso⟩ := e
  exact connecting_eq_zero_of_finite_homs T h iso

end PerfectTriangle



open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CochainComplex OMA.S_mo_336050

local instance {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesBiproductsOfShape WalkingPair F] : PreservesBinaryBiproducts F :=
  preservesBinaryBiproducts_of_preservesBiproducts F

namespace PerfectTriangle

section DerivedLift

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

private theorem exists_cochain_map_of_kProjective (K L : CochainComplex A ℤ)
    [K.IsKProjective] (f : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L) :
    ∃ g : K ⟶ L, DerivedCategory.Q.map g = f := by
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let e := DerivedCategory.quotientCompQhIso A
  obtain ⟨φ, hφ⟩ := (CochainComplex.IsKProjective.Qh_map_bijective K (q.obj L)).surjective
    ((e.app K).hom ≫ f ≫ (e.app L).inv)
  obtain ⟨g, hg⟩ := q.map_surjective φ
  refine ⟨g, ?_⟩
  have hnat := e.hom.naturality g
  change DerivedCategory.Qh.map (q.map g) ≫ (e.app L).hom =
    (e.app K).hom ≫ DerivedCategory.Q.map g at hnat
  rw [hg, hφ] at hnat
  apply (cancel_epi (e.app K).hom).mp
  simpa using hnat.symm

private theorem homotopy_of_derived_eq_of_kProjective {K L : CochainComplex A ℤ}
    [K.IsKProjective] {f g : K ⟶ L} (hfg : DerivedCategory.Q.map f = DerivedCategory.Q.map g) :
    Nonempty (Homotopy f g) := by
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let e := DerivedCategory.quotientCompQhIso A
  apply Nonempty.intro
  apply HomotopyCategory.homotopyOfEq
  apply (CochainComplex.IsKProjective.Qh_map_bijective K (q.obj L)).injective
  apply (cancel_mono (e.app L).hom).mp
  change (q ⋙ DerivedCategory.Qh).map f ≫ e.hom.app L =
    (q ⋙ DerivedCategory.Qh).map g ≫ e.hom.app L
  rw [e.hom.naturality, e.hom.naturality, hfg]

/-- Isomorphic objects represented by K-projective complexes have
homotopy-equivalent cochain models. -/
theorem homotopyEquiv_of_derived_iso (K L : CochainComplex A ℤ)
    [K.IsKProjective] [L.IsKProjective]
    (e : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj L) :
    Nonempty (HomotopyEquiv K L) := by
  obtain ⟨f, hf⟩ := exists_cochain_map_of_kProjective K L e.hom
  obtain ⟨g, hg⟩ := exists_cochain_map_of_kProjective L K e.inv
  obtain ⟨hfg⟩ := homotopy_of_derived_eq_of_kProjective
    (f := f ≫ g) (g := 𝟙 K) (by simp [hf, hg])
  obtain ⟨hgf⟩ := homotopy_of_derived_eq_of_kProjective
    (f := g ≫ f) (g := 𝟙 L) (by simp [hf, hg])
  exact ⟨⟨f, g, hfg, hgf⟩⟩

end DerivedLift

/-- The triangle is represented by an ordinary mapping cone after inverse
rotation. Null-homotopy of its defining map forces the original connecting
morphism to vanish. -/
theorem exists_mappingCone_model {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
    (T : Triangle (DerivedCategory A)) (hT : T ∈ distTriang (DerivedCategory A))
    (K L : CochainComplex A ℤ) [K.IsKProjective]
    (eK : DerivedCategory.Q.obj K ≅ T.obj₃) (eL : DerivedCategory.Q.obj L ≅ T.obj₁) :
    ∃ f : K⟦(-1 : ℤ)⟧ ⟶ L,
      Nonempty (DerivedCategory.Q.obj (mappingCone f) ≅ T.obj₂) ∧
        (Nonempty (Homotopy f 0) → T.mor₃ = 0) := by
  let U := T.invRotate
  let aIso : DerivedCategory.Q.obj L ≅ U.obj₂ := eL
  let s : DerivedCategory.Q.obj (K⟦(-1 : ℤ)⟧) ≅ U.obj₁ :=
    (DerivedCategory.Q.commShiftIso (-1 : ℤ)).app K ≪≫
      (CategoryTheory.shiftFunctor (DerivedCategory A) (-1 : ℤ)).mapIso eK
  obtain ⟨f, hf⟩ := exists_cochain_map_of_kProjective (K⟦(-1 : ℤ)⟧) L
    (s.hom ≫ U.mor₁ ≫ aIso.inv)
  let V := DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle f)
  have he : V.mor₁ ≫ aIso.hom = s.hom ≫ U.mor₁ := by
    change DerivedCategory.Q.map f ≫ aIso.hom = s.hom ≫ U.mor₁
    rw [hf]
    calc
      (s.hom ≫ U.mor₁ ≫ aIso.inv) ≫ aIso.hom =
          (s.hom ≫ U.mor₁) ≫ (aIso.inv ≫ aIso.hom) := by simp only [Category.assoc]
      _ = s.hom ≫ U.mor₁ := by rw [aIso.inv_hom_id, Category.comp_id]
  let ev := isoTriangleOfIso₁₂ V U (DerivedCategory.mappingCone_triangle_distinguished f)
    (inv_rot_of_distTriang T hT) s aIso he
  refine ⟨f, ⟨Triangle.π₃.mapIso ev⟩, ?_⟩
  rintro ⟨hnull⟩
  have hq : DerivedCategory.Q.map f = 0 := by
    let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
    let e := DerivedCategory.quotientCompQhIso A
    have h := HomotopyCategory.eq_of_homotopy f 0 hnull
    have hnat := e.hom.naturality f
    change DerivedCategory.Qh.map (q.map f) ≫ e.hom.app L =
      e.hom.app (K⟦(-1 : ℤ)⟧) ≫ DerivedCategory.Q.map f at hnat
    change q.map f = q.map 0 at h
    rw [h, Functor.map_zero, Functor.map_zero, zero_comp] at hnat
    apply (cancel_epi (e.app (K⟦(-1 : ℤ)⟧)).hom).mp
    simpa using hnat.symm
  have hu : U.mor₁ = 0 := by
    change DerivedCategory.Q.map f ≫ aIso.hom = s.hom ≫ U.mor₁ at he
    rw [hq, zero_comp] at he
    rw [← cancel_epi s.hom, comp_zero]
    exact he.symm
  exact (T.mor₃_eq_zero_iff_mono₁ hT).2 (U.mono₂ (inv_rot_of_distTriang T hT) hu)

end PerfectTriangle


namespace PerfectTriangle

/-- Bounded cochain models with finite projective terms. -/
structure BoundedFiniteProjective {R : Type} [CommRing R]
    (K : CochainComplex (ModuleCat.{0} R) ℤ) where
  lo : ℤ
  hi : ℤ
  finite (i : ℤ) : Module.Finite R (K.X i)
  projective (i : ℤ) : Projective (K.X i)
  zeroOutside (i : ℤ) : i < lo ∨ hi < i → IsZero (K.X i)

namespace BoundedFiniteProjective

variable {R : Type} [CommRing R] {K L : CochainComplex (ModuleCat.{0} R) ℤ}

theorem isKProjective (hK : BoundedFiniteProjective K) : K.IsKProjective := by
  have (i : ℤ) : Projective (K.X i) := hK.projective i
  have : K.IsStrictlyLE hK.hi := (K.isStrictlyLE_iff hK.hi).mpr
    (fun i hi => hK.zeroOutside i (Or.inr hi))
  exact CochainComplex.isKProjective_of_projective K hK.hi

theorem perfect_obj (hK : BoundedFiniteProjective K)
    [HasDerivedCategory (ModuleCat.{0} R)] : IsPerfect (DerivedCategory.Q.obj K) := by
  refine ⟨K, hK.lo, hK.hi, ?_, hK.zeroOutside, ⟨Iso.refl _⟩⟩
  intro i
  have := hK.projective i
  exact ⟨hK.finite i, inferInstance⟩

private theorem finite_of_moduleIso {X Y : ModuleCat.{0} R} (e : X ≅ Y)
    (hX : Module.Finite R X) : Module.Finite R Y :=
  Module.Finite.equiv e.toLinearEquiv

private theorem finite_biprod_term {X Y : ModuleCat.{0} R}
    (hX : Module.Finite R X) (hY : Module.Finite R Y) : Module.Finite R ↑(X ⊞ Y : ModuleCat.{0} R) := by
  have : Module.Finite R (ModuleCat.of R (X × Y)) := inferInstance
  exact finite_of_moduleIso (ModuleCat.biprodIsoProd X Y).symm this

noncomputable def shift (hK : BoundedFiniteProjective K) (n : ℤ) :
    BoundedFiniteProjective (K⟦n⟧) where
  lo := hK.lo - n
  hi := hK.hi - n
  finite i := finite_of_moduleIso (K.shiftFunctorObjXIso n i (i + n) rfl).symm (hK.finite _)
  projective i := Projective.of_iso (K.shiftFunctorObjXIso n i (i + n) rfl).symm
    (hK.projective _)
  zeroOutside i hi := (hK.zeroOutside (i + n) (by omega)).of_iso
    (K.shiftFunctorObjXIso n i (i + n) rfl)

noncomputable def sum (hK : BoundedFiniteProjective K) (hL : BoundedFiniteProjective L) :
    BoundedFiniteProjective (K ⊞ L) where
  lo := min hK.lo hL.lo
  hi := max hK.hi hL.hi
  finite i := finite_of_moduleIso (HomologicalComplex.biprodXIso K L i).symm
    (finite_biprod_term (hK.finite i) (hL.finite i))
  projective i := by
    have := hK.projective i
    have := hL.projective i
    exact Projective.of_iso (HomologicalComplex.biprodXIso K L i).symm inferInstance
  zeroOutside i hi := by
    have hk := hK.zeroOutside i (by omega)
    have hl := hL.zeroOutside i (by omega)
    exact ((biprod_isZero_iff _ _).mpr ⟨hk, hl⟩).of_iso (HomologicalComplex.biprodXIso K L i)

noncomputable def cone (hK : BoundedFiniteProjective K) (hL : BoundedFiniteProjective L)
    (f : K ⟶ L) : BoundedFiniteProjective (mappingCone f) where
  lo := min (hK.lo - 1) hL.lo
  hi := max (hK.hi - 1) hL.hi
  finite i := finite_of_moduleIso (HomologicalComplex.homotopyCofiber.XIsoBiprod f i (i + 1) rfl).symm
    (finite_biprod_term (hK.finite _) (hL.finite _))
  projective i := by
    have := hK.projective (i + 1)
    have := hL.projective i
    exact Projective.of_iso (HomologicalComplex.homotopyCofiber.XIsoBiprod f i (i + 1) rfl).symm inferInstance
  zeroOutside i hi := (mappingCone.isZero_X_iff f i).mpr
    ⟨hK.zeroOutside (i + 1) (by omega), hL.zeroOutside i (by omega)⟩

end BoundedFiniteProjective

/-- The problem on perfect complexes reduces to a null-homotopy of the map
defining a cone that is homotopy equivalent to the split sum. -/
theorem exists_perfect_cone_model {R : Type} [CommRing R]
    [HasDerivedCategory (ModuleCat.{0} R)]
    (T : Triangle (DerivedModules R)) (hT : T ∈ distTriang (DerivedModules R))
    (h₁ : IsPerfect T.obj₁) (h₃ : IsPerfect T.obj₃)
    (he : Nonempty (T.obj₂ ≅ T.obj₁ ⊞ T.obj₃)) :
    ∃ (K L : CochainComplex (ModuleCat.{0} R) ℤ), ∃ (_ : BoundedFiniteProjective K)
        (_ : BoundedFiniteProjective L) (f : K⟦(-1 : ℤ)⟧ ⟶ L),
      Nonempty (HomotopyEquiv (mappingCone f) (L ⊞ K)) ∧
        (Nonempty (Homotopy f 0) → T.mor₃ = 0) := by
  obtain ⟨K, klo, khi, hk, hkzero, ⟨eK⟩⟩ := h₃
  obtain ⟨L, llo, lhi, hl, hlzero, ⟨eL⟩⟩ := h₁
  obtain ⟨e⟩ := he
  let hK : BoundedFiniteProjective K :=
    ⟨klo, khi, fun i => (hk i).1, fun i => by have := (hk i).2; infer_instance, hkzero⟩
  let hL : BoundedFiniteProjective L :=
    ⟨llo, lhi, fun i => (hl i).1, fun i => by have := (hl i).2; infer_instance, hlzero⟩
  have : K.IsKProjective := hK.isKProjective
  obtain ⟨f, ⟨ec⟩, hnull⟩ := exists_mappingCone_model T hT K L eK eL
  have : (mappingCone f).IsKProjective := ((hK.shift (-1)).cone hL f).isKProjective
  have : (L ⊞ K).IsKProjective := (hL.sum hK).isKProjective
  let Q : CochainComplex (ModuleCat.{0} R) ℤ ⥤ DerivedModules R := DerivedCategory.Q
  let eSum : Q.obj (L ⊞ K) ≅ T.obj₁ ⊞ T.obj₃ :=
    (DerivedCategory.Q (C := ModuleCat.{0} R)).mapBiprod L K ≪≫ biprod.mapIso eL eK
  exact ⟨K, L, hK, hL, f, homotopyEquiv_of_derived_iso _ _ (ec ≪≫ e ≪≫ eSum.symm), hnull⟩

end PerfectTriangle


namespace PerfectTriangle

/-- Additive functors preserve the homotopy equivalence between a cone and a split sum. -/
theorem map_cone_equiv_biprod {A B : Type*} [Category A] [Category B]
    [Preadditive A] [Preadditive B] [HasZeroObject A] [HasZeroObject B]
    [HasBinaryBiproducts A] [HasBinaryBiproducts B]
    (F : A ⥤ B) [F.Additive] {K L W : CochainComplex A ℤ} (f : K ⟶ L)
    (e : Nonempty (HomotopyEquiv (mappingCone f) (L ⊞ W))) :
    let F' := F.mapHomologicalComplex (ComplexShape.up ℤ)
    Nonempty (HomotopyEquiv (mappingCone (F'.map f)) (F'.obj L ⊞ F'.obj W)) := by
  obtain ⟨e⟩ := e
  exact ⟨(HomotopyEquiv.ofIso (mappingCone.mapHomologicalComplexIso f F).symm).trans
    ((F.mapHomotopyEquiv e).trans
      (HomotopyEquiv.ofIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).mapBiprod L W)))⟩

end PerfectTriangle


namespace PerfectTriangle

private instance extendScalars_additive {R S : Type} [CommRing R] [CommRing S]
    (g : R →+* S) : (ModuleCat.extendScalars g).Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (ModuleCat.extendScalars g)
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- Extension of scalars preserves boundedness and finite projectivity termwise. -/
noncomputable def BoundedFiniteProjective.baseChange {R S : Type} [CommRing R] [CommRing S]
    (g : R →+* S) {K : CochainComplex (ModuleCat.{0} R) ℤ} (hK : BoundedFiniteProjective K) :
    BoundedFiniteProjective
      (((ModuleCat.extendScalars g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) where
  lo := hK.lo
  hi := hK.hi
  finite i := by
    let : Algebra R S := g.toAlgebra
    have := hK.finite i
    change Module.Finite S (TensorProduct R S (K.X i))
    infer_instance
  projective i := (ModuleCat.extendRestrictScalarsAdj g).map_projective _ (hK.projective i)
  zeroOutside i hi := (ModuleCat.extendScalars g).map_isZero (hK.zeroOutside i hi)

end PerfectTriangle


namespace PerfectTriangle

/-- The finite-ring result applied directly to a cone with the split homotopy type. -/
theorem nullHomotopy_of_cone_equiv_biprod_of_finite_ring {R : Type} [CommRing R] [Finite R]
    [HasDerivedCategory (ModuleCat.{0} R)]
    {K L W : CochainComplex (ModuleCat.{0} R) ℤ}
    (hK : BoundedFiniteProjective K) (hL : BoundedFiniteProjective L)
    (f : K ⟶ L) (eW : K⟦(1 : ℤ)⟧ ≅ W)
    (he : Nonempty (HomotopyEquiv (mappingCone f) (L ⊞ W))) :
    Nonempty (Homotopy f 0) := by
  obtain ⟨he⟩ := he
  let Q := DerivedCategory.Q (C := ModuleCat.{0} R)
  let U := Q.mapTriangle.obj (mappingCone.triangle f)
  have hU : U ∈ distTriang (DerivedModules R) :=
    DerivedCategory.mappingCone_triangle_distinguished f
  let eShift : Q.obj (K⟦(1 : ℤ)⟧) ≅ U.rotate.obj₃ := (Q.commShiftIso (1 : ℤ)).app K
  let e : Q.obj (mappingCone f) ≅ Q.obj (L ⊞ W) :=
    ((DerivedCategory.quotientCompQhIso (ModuleCat.{0} R)).app _).symm ≪≫
      DerivedCategory.Qh.mapIso (HomotopyCategory.isoOfHomotopyEquiv he) ≪≫
      (DerivedCategory.quotientCompQhIso (ModuleCat.{0} R)).app _
  have hSum : Nonempty (U.rotate.obj₂ ≅ U.rotate.obj₁ ⊞ U.rotate.obj₃) := by
    exact ⟨e ≪≫ Q.mapBiprod L W ≪≫ biprod.mapIso (Iso.refl _) ((Q.mapIso eW).symm ≪≫ eShift)⟩
  have hThird : IsPerfect U.rotate.obj₃ := by
    obtain ⟨C, lo, hi, hf, hz, ⟨e'⟩⟩ := (hK.shift 1).perfect_obj
    exact ⟨C, lo, hi, hf, hz, ⟨e' ≪≫ eShift⟩⟩
  have hz := connecting_eq_zero_over_finite_ring R U.rotate (rot_of_distTriang _ hU)
    hL.perfect_obj (hK.cone hL f).perfect_obj hThird hSum
  have hf : Q.map f = 0 := (U.mor₁_eq_zero_iff_epi₃ hU).2 (U.rotate.epi₂ (rot_of_distTriang _ hU) hz)
  have : K.IsKProjective := hK.isKProjective
  exact homotopy_of_derived_eq_of_kProjective (hf.trans (Q.map_zero _ _).symm)

end PerfectTriangle



namespace PerfectTriangle

theorem eq_zero_of_mem_maximal_ideal_powers {R M : Type*} [CommRing R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] (x : M)
    (hx : ∀ (I : Ideal R), I.IsMaximal → ∀ k : ℕ, x ∈ I ^ k • (⊤ : Submodule R M)) :
    x = 0 := by
  let I : Ideal R := (⊥ : Submodule R M).comap (LinearMap.toSpanSingleton R M x)
  have hI (a : R) : a ∈ I ↔ a • x = 0 := by
    change a • x ∈ (⊥ : Submodule R M) ↔ _
    rw [Submodule.mem_bot]
  by_contra hne
  have hp : I ≠ ⊤ := by
    intro htop
    apply hne
    simpa only [one_smul] using (hI 1).mp (by simp [htop])
  obtain ⟨m, hm, him⟩ := I.exists_le_maximal hp
  have hmPow : x ∈ (⨅ k : ℕ, m ^ k • ⊤ : Submodule R M) :=
    (Submodule.mem_iInf _).mpr (hx m hm)
  obtain ⟨r, hr⟩ := (m.mem_iInf_smul_pow_eq_bot_iff x).mp hmPow
  have hsub : 1 - (r : R) ∈ m := him ((hI _).mpr (by rw [sub_smul, one_smul, hr, sub_self]))
  have hone : (1 : R) ∈ m := by simpa using m.add_mem hsub r.property
  exact hm.ne_top (m.eq_top_iff_one.mpr hone)

theorem mem_range_of_approximations_at_all_maximal_ideals {R E F : Type*}
    [CommRing R] [IsNoetherianRing R] [AddCommGroup E] [Module R E]
    [AddCommGroup F] [Module R F] [Module.Finite R F] (d : E →ₗ[R] F) {x : F}
    (hx : ∀ (I : Ideal R), I.IsMaximal → ∀ k : ℕ,
      x ∈ LinearMap.range d ⊔ I ^ k • (⊤ : Submodule R F)) : x ∈ LinearMap.range d := by
  let N := LinearMap.range d
  have hz : N.mkQ x = 0 := by
    apply eq_zero_of_mem_maximal_ideal_powers (R := R)
    intro I hI k
    have h := Submodule.mem_map_of_mem (f := N.mkQ) (hx I hI k)
    change N.mkQ x ∈ (N ⊔ I ^ k • (⊤ : Submodule R F)).map N.mkQ at h
    simpa only [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq,
      Submodule.map_smul'', ← LinearMap.range_eq_map, Submodule.range_mkQ] using h
  change x ∈ N
  rwa [← Submodule.ker_mkQ N, LinearMap.mem_ker]

theorem int_isJacobsonRing : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro I hI
  by_cases hzero : I = ⊥
  · subst I
    refine le_antisymm (fun a ha => ?_) bot_le
    by_contra hne
    change a ≠ 0 at hne
    obtain ⟨p, hp, pp⟩ := Nat.exists_infinite_primes (a.natAbs + 1)
    let hp' : Fact p.Prime := ⟨pp⟩
    have ha' : a ∈ Ideal.span {(p : ℤ)} :=
      Ideal.mem_sInf.mp ha ⟨bot_le, inferInstance⟩
    have hd := Int.natAbs_dvd_natAbs.mpr (Ideal.mem_span_singleton.mp ha')
    rw [Int.natAbs_natCast] at hd
    exact (not_le_of_gt hp) (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd)
  · let hmax := hI.isMaximal hzero
    exact Ideal.jacobson_eq_self_of_isMaximal

theorem finite_maximal_quotient_of_finite_type_int {R : Type*} [CommRing R]
    [Algebra.FiniteType ℤ R] (m : Ideal R) [m.IsMaximal] : Finite (R ⧸ m) := by
  let := Ideal.Quotient.field m
  have := int_isJacobsonRing
  let p := m.under ℤ
  have hfinite : Module.Finite ℤ (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℤ _
  have hintegral : Algebra.IsIntegral ℤ (R ⧸ m) := Algebra.IsIntegral.of_finite ℤ _
  have hp : p.IsMaximal := by
    have hp' : p = Ideal.comap (algebraMap ℤ (R ⧸ m)) ⊥ := by
      ext a
      change algebraMap ℤ R a ∈ m ↔ algebraMap ℤ (R ⧸ m) a = 0
      rw [IsScalarTower.algebraMap_apply ℤ R (R ⧸ m), Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem]
    rw [hp']
    exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := ℤ) (S := R ⧸ m) ⊥
  have hp0 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp Int.not_isField
  have hpn : Ideal.absNorm p ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hp0
  let : NeZero (Ideal.absNorm p) := ⟨hpn⟩
  have hspan : Ideal.span {((Ideal.absNorm p : ℕ) : ℤ)} = p := Int.ideal_span_absNorm_eq_self p
  let : Finite (ℤ ⧸ p) := by
    rw [← hspan]
    exact Finite.of_injective (Int.quotientSpanNatEquivZMod (Ideal.absNorm p))
      (Int.quotientSpanNatEquivZMod (Ideal.absNorm p)).injective
  let : m.LiesOver p := inferInstance
  have : Module.Finite (ℤ ⧸ p) (R ⧸ m) :=
    Module.Finite.of_restrictScalars_finite ℤ (ℤ ⧸ p) (R ⧸ m)
  exact Module.finite_of_finite (ℤ ⧸ p)

theorem finite_maximal_quotient_pow_of_finite_type_int {R : Type*} [CommRing R]
    [Algebra.FiniteType ℤ R] (m : Ideal R) [m.IsMaximal] (k : ℕ) : Finite (R ⧸ m ^ k) := by
  have := finite_maximal_quotient_of_finite_type_int m
  have := Algebra.FiniteType.isNoetherianRing ℤ R
  exact Ideal.finite_quotient_pow (IsNoetherian.noetherian m) k

end PerfectTriangle



open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits
open CochainComplex.HomComplex

namespace PerfectTriangle

section Quotient

variable {R P Q : Type*} [CommRing R] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]

/-- For a finite projective source, pointwise ideal divisibility is exactly
divisibility by the ideal in the module of linear maps. -/
theorem mem_ideal_smul_linearMap_iff [Module.Finite R P] [Module.Projective R P]
    (I : Ideal R) (f : P →ₗ[R] Q) :
    f ∈ I • (⊤ : Submodule R (P →ₗ[R] Q)) ↔
      ∀ x, f x ∈ I • (⊤ : Submodule R Q) := by
  constructor
  · intro h x
    have h' := Submodule.mem_map_of_mem (f := LinearMap.applyₗ (R := R) x) h
    rw [Submodule.map_smul''] at h'
    have hle : I • (⊤ : Submodule R (P →ₗ[R] Q)).map (LinearMap.applyₗ (R := R) x) ≤
        I • (⊤ : Submodule R Q) := smul_le_smul_left I le_top
    exact hle h'
  · intro h
    obtain ⟨n, π, s, _, _, hπs⟩ := Module.Finite.exists_comp_eq_id_of_projective R P
    let b := Pi.basisFun R (Fin n)
    let c (i : Fin n) : P →ₗ[R] R := (LinearMap.proj i).comp s
    have heq : f = ∑ i : Fin n, LinearMap.smulRightₗ (c i) (f (π (b i))) := by
      ext x
      simp only [LinearMap.sum_apply, LinearMap.smulRightₗ_apply_apply, c,
        LinearMap.comp_apply, LinearMap.proj_apply]
      simp_rw [← map_smul, ← map_sum]
      have H := b.sum_repr (s x)
      simp only [b, Pi.basisFun_repr] at H
      rw [H]
      have hx : π (s x) = x := by simpa using congrArg (fun g : P →ₗ[R] P => g x) hπs
      rw [hx]
    rw [heq]
    apply Submodule.sum_mem
    intro i _
    have hi := Submodule.mem_map_of_mem
      (f := LinearMap.smulRightₗ (R := R) (c i)) (h (π (b i)))
    rw [Submodule.map_smul''] at hi
    have hle : I • (⊤ : Submodule R Q).map (LinearMap.smulRightₗ (R := R) (c i)) ≤
        I • (⊤ : Submodule R (P →ₗ[R] Q)) := smul_le_smul_left I le_top
    exact hle hi

noncomputable def quotientTensorUnit (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :
    M →ₗ[R] (R ⧸ I) ⊗[R] M := TensorProduct.mk R (R ⧸ I) M 1

theorem quotientTensorUnit_surjective (I : Ideal R) :
    Function.Surjective (quotientTensorUnit I Q) := by
  intro z
  obtain ⟨x, hx⟩ := (I • (⊤ : Submodule R Q)).mkQ_surjective
    (TensorProduct.quotTensorEquivQuotSMul Q I z)
  refine ⟨x, (TensorProduct.quotTensorEquivQuotSMul Q I).injective ?_⟩
  simpa [quotientTensorUnit] using hx

theorem quotientTensorUnit_eq_zero_iff (I : Ideal R) (x : Q) :
    quotientTensorUnit I Q x = 0 ↔ x ∈ I • (⊤ : Submodule R Q) := by
  rw [← (TensorProduct.quotTensorEquivQuotSMul Q I).map_eq_zero_iff]
  simp [quotientTensorUnit, Submodule.Quotient.mk_eq_zero]

/-- A morphism after quotient extension of scalars lifts when its source
before extension is projective. -/
theorem baseChange_quotient_surjective [Module.Projective R P] (I : Ideal R) :
    Function.Surjective (fun f : P →ₗ[R] Q => f.baseChange (R ⧸ I)) := by
  intro f
  obtain ⟨g, hg⟩ := Module.projective_lifting_property (quotientTensorUnit I Q)
    ((f.restrictScalars R).comp (quotientTensorUnit I P)) (quotientTensorUnit_surjective I)
  refine ⟨g, LinearMap.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := quotientTensorUnit_surjective (Q := P) I y
  rw [quotientTensorUnit, TensorProduct.mk_apply, LinearMap.baseChange_tmul]
  exact congrArg (fun q : P →ₗ[R] (R ⧸ I) ⊗[R] Q => q x) hg

theorem baseChange_quotient_eq_zero_iff [Module.Finite R P] [Module.Projective R P]
    (I : Ideal R) (f : P →ₗ[R] Q) :
    f.baseChange (R ⧸ I) = 0 ↔ f ∈ I • (⊤ : Submodule R (P →ₗ[R] Q)) := by
  rw [mem_ideal_smul_linearMap_iff]
  constructor
  · intro h x
    apply (quotientTensorUnit_eq_zero_iff I (f x)).mp
    simpa only [quotientTensorUnit, TensorProduct.mk_apply, LinearMap.baseChange_tmul,
      LinearMap.zero_apply] using congrArg
      (fun u : (R ⧸ I) ⊗[R] P →ₗ[R ⧸ I] (R ⧸ I) ⊗[R] Q => u (1 ⊗ₜ x)) h
  · intro h
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := quotientTensorUnit_surjective (Q := P) I y
    simpa only [quotientTensorUnit, TensorProduct.mk_apply, LinearMap.baseChange_tmul,
      LinearMap.zero_apply] using (quotientTensorUnit_eq_zero_iff I (f x)).mpr (h x)

end Quotient

section Complexes

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

noncomputable def tensorModules : ModuleCat R ⥤ ModuleCat S where
  obj M := ModuleCat.of S (S ⊗[R] M)
  map f := ModuleCat.ofHom (f.hom.baseChange S)
  map_id M := by
    apply ModuleCat.hom_injective
    exact LinearMap.baseChange_id (A := S)
  map_comp f g := by
    apply ModuleCat.hom_injective
    exact LinearMap.baseChange_comp (A := S) f.hom g.hom

instance tensorModules_additive : (tensorModules (R := R) (S := S)).Additive where
  map_add := by
    intro M N f g
    apply ModuleCat.hom_injective
    exact LinearMap.baseChange_add (A := S) f.hom g.hom

variable (K L : CochainComplex (ModuleCat R) ℤ)

noncomputable def cochainComponents (n lo hi : ℤ)
    (bounded : ∀ i, i < lo ∨ hi < i → IsZero (K.X i)) :
    Cochain K L n ≃ₗ[R] ((i : ↥(Finset.Icc lo hi)) → (K.X i ⟶ L.X ((i : ℤ) + n))) where
  toFun z i := z.v i (i + n) rfl
  invFun a := Cochain.mk fun p q hpq =>
    if h : p ∈ Finset.Icc lo hi then a ⟨p, h⟩ ≫ eqToHom (congrArg L.X hpq) else 0
  left_inv z := by
    apply Cochain.ext
    intro p q hpq
    subst q
    rw [Cochain.mk_v]
    by_cases h : p ∈ Finset.Icc lo hi
    · simp only [dif_pos h, eqToHom_refl, Category.comp_id]
    · rw [dif_neg h]
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at h
      exact (bounded p h).eq_of_src _ _
  right_inv a := by
    funext i
    simp only [Cochain.mk_v, dif_pos i.property, eqToHom_refl, Category.comp_id]
  map_add' a b := by
    funext i
    rfl
  map_smul' r a := by
    funext i
    rfl

theorem homModule_finite (P Q : ModuleCat R) [Module.Finite R P]
    [Module.Projective R P] [Module.Finite R Q] : Module.Finite R (P ⟶ Q) := by
  obtain ⟨n, π, s, _, _, hs⟩ := Module.Finite.exists_comp_eq_id_of_projective R P
  let extend : ((Fin n → R) →ₗ[R] Q) →ₗ[R] (P →ₗ[R] Q) := LinearMap.lcomp R Q s
  have extend_surj : Function.Surjective extend := by
    intro f
    refine ⟨f.comp π, ?_⟩
    change (f.comp π).comp s = f
    rw [LinearMap.comp_assoc, hs, LinearMap.comp_id]
  have : Module.Finite R (P →ₗ[R] Q) := Module.Finite.of_surjective extend extend_surj
  exact Module.Finite.equiv (ModuleCat.homLinearEquiv (S := R) (M := P) (N := Q)).symm

theorem cochainModule_finite (n lo hi : ℤ)
    (hK : ∀ i, Module.Finite R (K.X i)) (hKp : ∀ i, Module.Projective R (K.X i))
    (hL : ∀ i, Module.Finite R (L.X i))
    (bounded : ∀ i, i < lo ∨ hi < i → IsZero (K.X i)) : Module.Finite R (Cochain K L n) := by
  have (i : ↥(Finset.Icc lo hi)) : Module.Finite R (K.X i ⟶ L.X ((i : ℤ) + n)) := by
    have := hK i
    have := hKp i
    have := hL ((i : ℤ) + n)
    exact homModule_finite _ _
  exact Module.Finite.equiv (cochainComponents K L n lo hi bounded).symm

end Complexes

section Homotopies

variable {A B : Type*} [Category A] [Category B] [Preadditive A] [Preadditive B]
  (F : A ⥤ B) [F.Additive] {K L : CochainComplex A ℤ}

noncomputable def mapCochain (n : ℤ) (z : Cochain K L n) :
    Cochain ((F.mapHomologicalComplex _).obj K) ((F.mapHomologicalComplex _).obj L) n :=
  Cochain.mk fun p q hpq => F.map (z.v p q hpq)

theorem mapCochain_sub (n : ℤ) (u v : Cochain K L n) :
    mapCochain F n (u - v) = mapCochain F n u - mapCochain F n v := by
  apply Cochain.ext
  intro p q hpq
  simp [mapCochain]
  rfl

theorem mapCochain_ofHom (f : K ⟶ L) : mapCochain F 0 (Cochain.ofHom f) =
    Cochain.ofHom ((F.mapHomologicalComplex _).map f) := by
  apply Cochain.ext₀
  intro i
  change F.map ((Cochain.ofHom f).v i i (add_zero i)) =
    (Cochain.ofHom ((F.mapHomologicalComplex _).map f)).v i i (add_zero i)
  rw [Cochain.ofHom_v, Cochain.ofHom_v]
  rfl

theorem mapCochain_delta (z : Cochain K L (-1)) :
    mapCochain F 0 (δ (-1) 0 z) = δ (-1) 0 (mapCochain F (-1) z) := by
  apply Cochain.ext₀
  intro i
  rw [show (mapCochain F 0 (δ (-1) 0 z)).v i i (add_zero i) =
    F.map ((δ (-1) 0 z).v i i (add_zero i)) from rfl]
  simp only [δ_v (-1) 0 (neg_add_cancel 1) _ i i (add_zero i) (i - 1) (i + 1) rfl rfl,
    Int.negOnePow_zero, one_smul, Functor.map_add, Functor.map_comp,
    Functor.mapHomologicalComplex_obj_d, mapCochain]
  rfl

end Homotopies

section Approximation

variable {R : Type} [CommRing R]

theorem mem_ideal_smul_pi {ι : Type*} [Fintype ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (I : Ideal R) (v : ∀ i, M i)
    (h : ∀ i, v i ∈ I • (⊤ : Submodule R (M i))) :
    v ∈ I • (⊤ : Submodule R (∀ i, M i)) := by
  classical
  have hv : v = ∑ i, LinearMap.single R M i (v i) := by
    funext j
    simp [LinearMap.single_apply]
  rw [hv]
  apply Submodule.sum_mem
  intro i _
  let g := LinearMap.single R M i
  have hv' := Submodule.mem_map_of_mem (f := g) (h i)
  rw [Submodule.map_smul''] at hv'
  have hle : I • (⊤ : Submodule R (M i)).map g ≤ I • (⊤ : Submodule R (∀ i, M i)) :=
    smul_le_smul_left I le_top
  exact hle hv'

variable {K L : CochainComplex (ModuleCat R) ℤ}

theorem cochain_mem_ideal_smul (n lo hi : ℤ)
    (bounded : ∀ i, i < lo ∨ hi < i → IsZero (K.X i)) (I : Ideal R)
    (z : Cochain K L n)
    (hz : ∀ p, z.v p (p + n) rfl ∈ I • (⊤ : Submodule R (K.X p ⟶ L.X (p + n)))) :
    z ∈ I • (⊤ : Submodule R (Cochain K L n)) := by
  let e := cochainComponents K L n lo hi bounded
  have h : e z ∈ I • (⊤ : Submodule R
      ((i : ↥(Finset.Icc lo hi)) → (K.X i ⟶ L.X ((i : ℤ) + n)))) :=
    mem_ideal_smul_pi _ I (e z) (fun i => hz i)
  have h' := Submodule.mem_map_of_mem (f := e.symm.toLinearMap) h
  rw [Submodule.map_smul''] at h'
  have hle : I • (⊤ : Submodule R _).map e.symm.toLinearMap ≤
      I • (⊤ : Submodule R (Cochain K L n)) := smul_le_smul_left I le_top
  simpa only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using hle h'

theorem quotient_cochain_lift (I : Ideal R) (n : ℤ)
    (projective : ∀ i, Module.Projective R (K.X i)) :
    Function.Surjective (mapCochain (K := K) (L := L) (tensorModules (R := R) (S := R ⧸ I)) n) := by
  intro z
  have lift (p q : ℤ) (hpq : p + n = q) :
      ∃ g : K.X p ⟶ L.X q, (tensorModules (R := R) (S := R ⧸ I)).map g = z.v p q hpq := by
    have := projective p
    obtain ⟨g, hg⟩ := baseChange_quotient_surjective (P := K.X p) (Q := L.X q) I
      (z.v p q hpq).hom
    exact ⟨ModuleCat.ofHom g, ModuleCat.hom_injective hg⟩
  choose g hg using lift
  refine ⟨Cochain.mk g, ?_⟩
  apply Cochain.ext
  intro p q hpq
  exact hg p q hpq

theorem quotient_cochain_eq_zero_mem_ideal (I : Ideal R) (n lo hi : ℤ)
    (bounded : ∀ i, i < lo ∨ hi < i → IsZero (K.X i))
    (finite : ∀ i, Module.Finite R (K.X i)) (projective : ∀ i, Module.Projective R (K.X i))
    (z : Cochain K L n)
    (hz : mapCochain (tensorModules (R := R) (S := R ⧸ I)) n z = 0) :
    z ∈ I • (⊤ : Submodule R (Cochain K L n)) := by
  apply cochain_mem_ideal_smul n lo hi bounded I z
  intro p
  have := finite p
  have := projective p
  have he := Cochain.congr_v hz p (p + n) rfl
  change (tensorModules (R := R) (S := R ⧸ I)).map (z.v p (p + n) rfl) = 0 at he
  let e := ModuleCat.homLinearEquiv (S := R) (M := K.X p) (N := L.X (p + n))
  have hm := (baseChange_quotient_eq_zero_iff I (z.v p (p + n) rfl).hom).mp
    (congrArg ModuleCat.Hom.hom he)
  change e (z.v p (p + n) rfl) ∈ _ at hm
  have h' := Submodule.mem_map_of_mem (f := e.symm.toLinearMap) hm
  rw [Submodule.map_smul''] at h'
  have hle : I • (⊤ : Submodule R _).map e.symm.toLinearMap ≤
      I • (⊤ : Submodule R (K.X p ⟶ L.X (p + n))) := smul_le_smul_left I le_top
  simpa only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using hle h'

theorem mem_range_sup_of_quotient_homotopy (I : Ideal R) (lo hi : ℤ)
    (bounded : ∀ i, i < lo ∨ hi < i → IsZero (K.X i))
    (finite : ∀ i, Module.Finite R (K.X i)) (projective : ∀ i, Module.Projective R (K.X i))
    (f : K ⟶ L)
    (h : Nonempty (Homotopy
      (((tensorModules (R := R) (S := R ⧸ I)).mapHomologicalComplex _).map f) 0)) :
    Cochain.ofHom f ∈ LinearMap.range (δ_hom R K L (-1) 0) ⊔
      I • (⊤ : Submodule R (Cochain K L 0)) := by
  let F := tensorModules (R := R) (S := R ⧸ I)
  let d := δ_hom R K L (-1) 0
  obtain ⟨h⟩ := h
  obtain ⟨u, hu⟩ := quotient_cochain_lift (K := K) (L := L) I (-1) projective
    (Cochain.ofHomotopy h)
  have hz : mapCochain F 0 (Cochain.ofHom f - d u) = 0 := by
    change mapCochain F 0 (Cochain.ofHom f - δ (-1) 0 u) = 0
    rw [mapCochain_sub, mapCochain_ofHom, mapCochain_delta]
    change mapCochain F (-1) u = Cochain.ofHomotopy h at hu
    rw [hu, δ_ofHomotopy]
    simp [F]
  have hres := quotient_cochain_eq_zero_mem_ideal I 0 lo hi bounded finite projective
    (Cochain.ofHom f - d u) hz
  have hsum := Submodule.add_mem_sup (show d u ∈ LinearMap.range d from ⟨u, rfl⟩) hres
  simpa only [add_sub_cancel] using hsum

end Approximation

end PerfectTriangle



open CategoryTheory CategoryTheory.Limits
open CochainComplex.HomComplex

namespace PerfectTriangle

/-- A map out of a bounded complex of finite projectives is null-homotopic
if its images are null-homotopic modulo every power of every maximal ideal. -/
theorem nullHomotopy_of_maximal_quotients {R : Type} [CommRing R] [IsNoetherianRing R]
    {K L : CochainComplex (ModuleCat R) ℤ} (f : K ⟶ L) (lo hi : ℤ)
    (bounded : ∀ i, i < lo ∨ hi < i → IsZero (K.X i))
    (hK : ∀ i, Module.Finite R (K.X i)) (hKp : ∀ i, Module.Projective R (K.X i))
    (hL : ∀ i, Module.Finite R (L.X i))
    (h : ∀ (I : Ideal R), I.IsMaximal → ∀ k : ℕ,
      Nonempty (Homotopy (((tensorModules (R := R) (S := R ⧸ I ^ k)).mapHomologicalComplex _).map f) 0)) :
    Nonempty (Homotopy f 0) := by
  have := cochainModule_finite K L 0 lo hi hK hKp hL bounded
  let d := δ_hom R K L (-1) 0
  have hm : Cochain.ofHom f ∈ LinearMap.range d := by
    refine mem_range_of_approximations_at_all_maximal_ideals d ?_
    intro I hI k
    exact mem_range_sup_of_quotient_homotopy (I ^ k) lo hi bounded hK hKp f (h I hI k)
  obtain ⟨u, hu⟩ := hm
  refine ⟨(Cochain.equivHomotopy f 0).symm ⟨u, ?_⟩⟩
  change δ (-1) 0 u = Cochain.ofHom f at hu
  simp [hu]

end PerfectTriangle



open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CochainComplex OMA.S_mo_336050
open scoped TensorProduct

namespace PerfectTriangle

noncomputable def BoundedFiniteProjective.tensorModel {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] {K : CochainComplex (ModuleCat R) ℤ} (hK : BoundedFiniteProjective K) :
    BoundedFiniteProjective (((tensorModules (R := R) (S := S)).mapHomologicalComplex _).obj K) where
  lo := hK.lo
  hi := hK.hi
  finite i := by
    have := hK.finite i
    change Module.Finite S (S ⊗[R] K.X i)
    infer_instance
  projective i := by
    have := hK.finite i
    have := hK.projective i
    obtain ⟨n, π, s, _, _, hs⟩ := Module.Finite.exists_comp_eq_id_of_projective R (K.X i)
    have : Module.Projective S (S ⊗[R] (Fin n → R)) :=
      Module.Projective.of_basis ((Pi.basisFun R (Fin n)).baseChange S)
    have hp : Module.Projective S (S ⊗[R] K.X i) := by
      apply Module.Projective.of_split (s.baseChange S) (π.baseChange S)
      rw [← LinearMap.baseChange_comp, hs, LinearMap.baseChange_id]
    change Projective (ModuleCat.of S (S ⊗[R] K.X i))
    let := hp
    infer_instance
  zeroOutside i hi := (tensorModules (R := R) (S := S)).map_isZero (hK.zeroOutside i hi)

theorem nullHomotopy_of_cone_equiv_biprod_of_finiteType {R : Type} [CommRing R]
    [Algebra.FiniteType ℤ R] {K L W : CochainComplex (ModuleCat R) ℤ}
    (hK : BoundedFiniteProjective K) (hL : BoundedFiniteProjective L)
    (f : K ⟶ L) (eW : K⟦(1 : ℤ)⟧ ≅ W)
    (he : Nonempty (HomotopyEquiv (mappingCone f) (L ⊞ W))) : Nonempty (Homotopy f 0) := by
  have := Algebra.FiniteType.isNoetherianRing ℤ R
  apply nullHomotopy_of_maximal_quotients f hK.lo hK.hi hK.zeroOutside hK.finite ?_ hL.finite
  · intro I hI k
    let : I.IsMaximal := hI
    let S := R ⧸ I ^ k
    have : Finite S := finite_maximal_quotient_pow_of_finite_type_int I k
    let := HasDerivedCategory.standard (ModuleCat S)
    let F := tensorModules (R := R) (S := S)
    let G := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let eShift : (G.obj K)⟦(1 : ℤ)⟧ ≅ G.obj W :=
      ((G.commShiftIso (1 : ℤ)).symm.app K) ≪≫ G.mapIso eW
    exact nullHomotopy_of_cone_equiv_biprod_of_finite_ring
      (hK.tensorModel (S := S)) (hL.tensorModel (S := S)) (G.map f) eShift
      (map_cone_equiv_biprod F f he)
  · intro i
    have := hK.projective i
    infer_instance

theorem connecting_eq_zero_of_finiteType {R : Type} [CommRing R] [Algebra.FiniteType ℤ R]
    [HasDerivedCategory (ModuleCat R)] (T : Triangle (DerivedModules R))
    (hT : T ∈ distTriang (DerivedModules R)) (h₁ : IsPerfect T.obj₁) (h₃ : IsPerfect T.obj₃)
    (he : Nonempty (T.obj₂ ≅ T.obj₁ ⊞ T.obj₃)) : T.mor₃ = 0 := by
  obtain ⟨K, L, hK, hL, f, hcone, finish⟩ := exists_perfect_cone_model T hT h₁ h₃ he
  apply finish
  let eShift : (K⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ ≅ K := (shiftEquiv _ (-1 : ℤ)).unitIso.symm.app K
  exact nullHomotopy_of_cone_equiv_biprod_of_finiteType (hK.shift (-1)) hL f eShift hcone

end PerfectTriangle



open scoped TensorProduct
open TensorProduct

namespace PerfectTriangle

/-- All coefficients of a finite family of matrices lie in one subalgebra
of finite type over the integers. The matrices lift entry by entry. -/
theorem lift_matrix_family_to_finiteType {R ι : Type} [CommRing R] [Finite ι]
    (rows cols : ι → ℕ) (A : ∀ i, Matrix (Fin (rows i)) (Fin (cols i)) R) :
    ∃ S : Subalgebra ℤ R, Algebra.FiniteType ℤ S ∧
      ∃ B : ∀ i, Matrix (Fin (rows i)) (Fin (cols i)) S,
        ∀ i, (B i).map (algebraMap S R) = A i := by
  classical
  let entries : (Σ i, Fin (rows i) × Fin (cols i)) → R := fun x => A x.1 x.2.1 x.2.2
  let coefficients : Set R := Set.range entries
  let S := Algebra.adjoin ℤ coefficients
  have hfinite : coefficients.Finite := Set.finite_range entries
  have hfg : S.FG := ⟨hfinite.toFinset, by simp [S, hfinite.coe_toFinset]⟩
  refine ⟨S, (S.fg_iff_finiteType).mp hfg, ?_⟩
  let B : ∀ i, Matrix (Fin (rows i)) (Fin (cols i)) S :=
    fun i j k => ⟨A i j k, Algebra.subset_adjoin ⟨⟨i, j, k⟩, rfl⟩⟩
  exact ⟨B, fun _ => rfl⟩

section Retracts

variable {R P Q T : Type} [CommRing R]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] [AddCommGroup T] [Module R T]

structure FiniteFreeRetract (R : Type) [CommRing R] (P : Type) [AddCommGroup P] [Module R P] where
  size : ℕ
  incl : P →ₗ[R] (Fin size → R)
  proj : (Fin size → R) →ₗ[R] P
  proj_incl : proj.comp incl = LinearMap.id

namespace FiniteFreeRetract

theorem nonempty_of_finite_projective [Module.Finite R P] [Module.Projective R P] :
    Nonempty (FiniteFreeRetract R P) := by
  obtain ⟨n, π, s, _, _, hs⟩ := Module.Finite.exists_comp_eq_id_of_projective R P
  exact ⟨⟨n, s, π, hs⟩⟩

theorem proj_incl_apply (p : FiniteFreeRetract R P) (x : P) : p.proj (p.incl x) = x :=
  congrArg (fun u : P →ₗ[R] P => u x) p.proj_incl

noncomputable def matrixMap (p : FiniteFreeRetract R P) (q : FiniteFreeRetract R Q) :
    (P →ₗ[R] Q) →ₗ[R] Matrix (Fin q.size) (Fin p.size) R :=
  LinearMap.toMatrix'.toLinearMap.comp ((q.incl.compRight R).comp (LinearMap.lcomp R Q p.proj))

theorem matrixMap_toLin'_apply (p : FiniteFreeRetract R P) (q : FiniteFreeRetract R Q)
    (f : P →ₗ[R] Q) (v : Fin p.size → R) :
    (matrixMap p q f).toLin' v = q.incl (f (p.proj v)) := by
  change (LinearMap.toMatrix' (q.incl.comp (f.comp p.proj))).toLin' v = _
  rw [Matrix.toLin'_toMatrix']
  rfl

theorem matrixMap_injective (p : FiniteFreeRetract R P) (q : FiniteFreeRetract R Q) :
    Function.Injective (matrixMap p q) := by
  intro f g h
  change LinearMap.toMatrix' (q.incl.comp (f.comp p.proj)) =
    LinearMap.toMatrix' (q.incl.comp (g.comp p.proj)) at h
  have h' := LinearMap.toMatrix'.injective h
  ext x
  simpa only [LinearMap.comp_apply, p.proj_incl_apply, q.proj_incl_apply] using
    congrArg (fun u : (Fin p.size → R) →ₗ[R] (Fin q.size → R) => q.proj (u (p.incl x))) h'

theorem matrixMap_comp (p : FiniteFreeRetract R P) (q : FiniteFreeRetract R Q)
    (t : FiniteFreeRetract R T) (f : P →ₗ[R] Q) (g : Q →ₗ[R] T) :
    matrixMap p t (g.comp f) = matrixMap q t g * matrixMap p q f := by
  change LinearMap.toMatrix' (t.incl.comp ((g.comp f).comp p.proj)) =
    LinearMap.toMatrix' (t.incl.comp (g.comp q.proj)) *
      LinearMap.toMatrix' (q.incl.comp (f.comp p.proj))
  rw [← LinearMap.toMatrix'_comp]
  congr 1
  ext x i
  simp only [LinearMap.comp_apply, q.proj_incl_apply]

theorem matrixMap_idempotent (p : FiniteFreeRetract R P) :
    IsIdempotentElem (matrixMap p p LinearMap.id) := by
  change _ * _ = _
  rw [← matrixMap_comp p p p, LinearMap.id_comp]

end FiniteFreeRetract

end Retracts

section Idempotents

variable {R : Type} [CommRing R]

theorem toLin'_fixed_of_mem_range {n : ℕ} (e : Matrix (Fin n) (Fin n) R)
    (he : IsIdempotentElem e) (x : LinearMap.range e.toLin') : e.toLin' x = x := by
  obtain ⟨y, hy⟩ := x.property
  change e.toLin' y = x.val at hy
  rw [← hy, ← Matrix.toLin'_mul_apply, show e * e = e from he]

theorem range_of_idempotent_matrix {n : ℕ} (e : Matrix (Fin n) (Fin n) R)
    (he : IsIdempotentElem e) :
    Module.Finite R (LinearMap.range e.toLin') ∧ Module.Projective R (LinearMap.range e.toLin') := by
  constructor
  · exact Module.Finite.of_surjective e.toLin'.rangeRestrict e.toLin'.surjective_rangeRestrict
  · apply Module.Projective.of_split (LinearMap.range e.toLin').subtype e.toLin'.rangeRestrict
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact toLin'_fixed_of_mem_range e he x

/-- A matrix whose image is fixed by the target idempotent restricts to
a map between the projective summands. -/
noncomputable def restrictMatrixToRanges {n m : ℕ} (e : Matrix (Fin n) (Fin n) R)
    (f : Matrix (Fin m) (Fin m) R) (A : Matrix (Fin m) (Fin n) R) (h : f * A = A) :
    LinearMap.range e.toLin' →ₗ[R] LinearMap.range f.toLin' :=
  (A.toLin'.comp (LinearMap.range e.toLin').subtype).codRestrict _ fun x =>
    ⟨A.toLin' x, by rw [← Matrix.toLin'_mul_apply, h]; rfl⟩

end Idempotents

section SubringModels

variable {R P Q : Type} [CommRing R]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

namespace FiniteFreeRetract

variable (S : Subalgebra ℤ R)

/-- Vectors whose chosen free coordinates lie in the subalgebra. -/
def pointsOver (p : FiniteFreeRetract R P) : Submodule S P where
  carrier := {x | ∀ i, p.incl x i ∈ S}
  zero_mem' := fun i => by simp
  add_mem' {x y} hx hy := fun i => by
    rw [map_add, Pi.add_apply]
    exact S.add_mem (hx i) (hy i)
  smul_mem' a {x} hx := fun i => by
    change p.incl ((a : R) • x) i ∈ S
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact S.mul_mem a.property (hx i)

theorem toLin'_mem_of_entries {n m : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (hA : ∀ j k, A j k ∈ S) (v : Fin n → R) (hv : ∀ k, v k ∈ S) (j : Fin m) :
    A.toLin' v j ∈ S := by
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  exact S.sum_mem fun k _ => S.mul_mem (hA j k) (hv k)

theorem maps_pointsOver (p : FiniteFreeRetract R P) (q : FiniteFreeRetract R Q)
    (f : P →ₗ[R] Q) (hf : ∀ i j, matrixMap p q f i j ∈ S) {x : P}
    (hx : x ∈ pointsOver S p) : f x ∈ pointsOver S q := by
  intro i
  have hi := toLin'_mem_of_entries S (matrixMap p q f) hf (p.incl x) hx i
  rwa [matrixMap_toLin'_apply, p.proj_incl_apply] at hi

/-- Restrict a matrix with coefficients in the subalgebra to its model. -/
noncomputable def mapOver (p : FiniteFreeRetract R P) (q : FiniteFreeRetract R Q)
    (f : P →ₗ[R] Q) (hf : ∀ i j, matrixMap p q f i j ∈ S) :
    pointsOver S p →ₗ[S] pointsOver S q :=
  ((f.restrictScalars S).comp (pointsOver S p).subtype).codRestrict _
    fun x => maps_pointsOver S p q f hf x.property

@[simp]
theorem coe_mapOver (p : FiniteFreeRetract R P) (q : FiniteFreeRetract R Q)
    (f : P →ₗ[R] Q) (hf : ∀ i j, matrixMap p q f i j ∈ S) (x : pointsOver S p) :
    (mapOver S p q f hf x : Q) = f x := rfl

noncomputable def pointsOver_incl (p : FiniteFreeRetract R P) :
    pointsOver S p →ₗ[S] (Fin p.size → S) where
  toFun x i := ⟨p.incl x i, x.property i⟩
  map_add' x y := by
    funext i
    apply Subtype.ext
    exact congrArg (fun v : Fin p.size → R => v i) (p.incl.map_add x y)
  map_smul' a x := by
    funext i
    apply Subtype.ext
    exact congrArg (fun v : Fin p.size → R => v i) (p.incl.map_smul (a : R) x)

noncomputable def pointsOver_proj (p : FiniteFreeRetract R P)
    (hp : ∀ i j, matrixMap p p LinearMap.id i j ∈ S) :
    (Fin p.size → S) →ₗ[S] pointsOver S p where
  toFun v := ⟨p.proj (fun i => v i), by
    intro j
    have hj := toLin'_mem_of_entries S (matrixMap p p LinearMap.id) hp
      (fun i => v i) (fun i => (v i).property) j
    rwa [matrixMap_toLin'_apply, LinearMap.id_apply] at hj⟩
  map_add' v w := by
    apply Subtype.ext
    exact p.proj.map_add (fun i => v i) (fun i => w i)
  map_smul' a v := by
    apply Subtype.ext
    exact p.proj.map_smul (a : R) (fun i => v i)

theorem pointsOver_retract (p : FiniteFreeRetract R P)
    (hp : ∀ i j, matrixMap p p LinearMap.id i j ∈ S) :
    (pointsOver_proj S p hp).comp (pointsOver_incl S p) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact p.proj_incl_apply x

theorem pointsOver_finite_projective (p : FiniteFreeRetract R P)
    (hp : ∀ i j, matrixMap p p LinearMap.id i j ∈ S) :
    Module.Finite S (pointsOver S p) ∧ Module.Projective S (pointsOver S p) := by
  have hr := pointsOver_retract S p hp
  exact ⟨Module.Finite.of_surjective (pointsOver_proj S p hp)
    (fun x => ⟨pointsOver_incl S p x, congrArg (fun f : pointsOver S p →ₗ[S] pointsOver S p => f x) hr⟩),
    Module.Projective.of_split (pointsOver_incl S p) (pointsOver_proj S p hp) hr⟩

private noncomputable def scalarPiEquiv (n : ℕ) :
    R ⊗[S] (Fin n → S) ≃ₗ[R] (Fin n → R) :=
  ((Pi.basisFun S (Fin n)).baseChange R).equivFun

private theorem scalarPiEquiv_tmul (n : ℕ) (a : R) (v : Fin n → S) :
    scalarPiEquiv S n (a ⊗ₜ[S] v) = a • (fun i => (v i : R)) := by
  funext i
  simp [scalarPiEquiv, Module.Basis.equivFun_apply, Algebra.smul_def, mul_comm]

/-- The scalar extension of the inclusion of the model into the original module. -/
noncomputable def extendPoints (p : FiniteFreeRetract R P) : R ⊗[S] pointsOver S p →ₗ[R] P :=
  AlgebraTensorModule.lift ((LinearMap.id : R →ₗ[R] R).smulRight (pointsOver S p).subtype)

@[simp]
theorem extendPoints_tmul (p : FiniteFreeRetract R P) (a : R) (x : pointsOver S p) :
    extendPoints S p (a ⊗ₜ[S] x) = a • (x : P) := rfl

theorem extendPoints_bijective (p : FiniteFreeRetract R P)
    (hp : ∀ i j, matrixMap p p LinearMap.id i j ∈ S) :
    Function.Bijective (extendPoints S p) := by
  let i := (pointsOver_incl S p).baseChange R
  let q := (pointsOver_proj S p hp).baseChange R
  let e := scalarPiEquiv S p.size
  have hInc : p.incl.comp (extendPoints S p) = e.toLinearMap.comp i := by
    apply AlgebraTensorModule.ext
    intro a x
    simp only [LinearMap.comp_apply, extendPoints_tmul, map_smul]
    change a • p.incl (x : P) = e (a ⊗ₜ[S] pointsOver_incl S p x)
    rw [scalarPiEquiv_tmul]
    rfl
  have hProj : (extendPoints S p).comp q = p.proj.comp e.toLinearMap := by
    apply AlgebraTensorModule.ext
    intro a v
    change a • p.proj (fun j => v j) = p.proj (e (a ⊗ₜ[S] v))
    rw [scalarPiEquiv_tmul, map_smul]
  have hSplit : q.comp i = LinearMap.id := by
    dsimp [i, q]
    rw [← LinearMap.baseChange_comp, pointsOver_retract S p hp, LinearMap.baseChange_id]
  constructor
  · intro a b hab
    apply LinearMap.injective_of_comp_eq_id i q hSplit
    apply e.injective
    change (e.toLinearMap.comp i) a = (e.toLinearMap.comp i) b
    rw [← hInc]
    exact congrArg p.incl hab
  · intro x
    refine ⟨q (e.symm (p.incl x)), ?_⟩
    change ((extendPoints S p).comp q) (e.symm (p.incl x)) = x
    rw [hProj, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact p.proj_incl_apply x

noncomputable def extendPointsEquiv (p : FiniteFreeRetract R P)
    (hp : ∀ i j, matrixMap p p LinearMap.id i j ∈ S) :
    R ⊗[S] pointsOver S p ≃ₗ[R] P :=
  LinearEquiv.ofBijective (extendPoints S p) (extendPoints_bijective S p hp)

theorem extendPoints_mapOver (p : FiniteFreeRetract R P) (q : FiniteFreeRetract R Q)
    (f : P →ₗ[R] Q) (hf : ∀ i j, matrixMap p q f i j ∈ S) :
    (extendPoints S q).comp ((mapOver S p q f hf).baseChange R) =
      f.comp (extendPoints S p) := by
  apply AlgebraTensorModule.ext
  intro a x
  simp

end FiniteFreeRetract

end SubringModels

end PerfectTriangle



open CategoryTheory CategoryTheory.Limits CochainComplex
open scoped TensorProduct

namespace PerfectTriangle

variable {R : Type} [CommRing R] (S : Subalgebra ℤ R)

structure ComplexModel (K : CochainComplex (ModuleCat R) ℤ) where
  frame (i : ℤ) : FiniteFreeRetract R (K.X i)
  idEntries (i : ℤ) : ∀ a b, (frame i).matrixMap (frame i) LinearMap.id a b ∈ S
  differentialEntries (i j : ℤ) : ∀ a b, (frame i).matrixMap (frame j) (K.d i j).hom a b ∈ S

namespace ComplexModel

variable {S} {K L M : CochainComplex (ModuleCat R) ℤ}

noncomputable def descend (P : ComplexModel S K) : CochainComplex (ModuleCat S) ℤ where
  X i := ModuleCat.of S (FiniteFreeRetract.pointsOver S (P.frame i))
  d i j := ModuleCat.ofHom ((P.frame i).mapOver S (P.frame j) (K.d i j).hom
    (P.differentialEntries i j))
  shape i j hij := by
    apply ModuleCat.hom_injective
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (K.d i j) (x : K.X i) = 0
    rw [K.shape i j hij]
    simp
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_injective
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (K.d j k) ((K.d i j) (x : K.X i)) = 0
    have h := K.d_comp_d i j k
    exact congrArg (fun g : K.X i ⟶ K.X k => g x) h

noncomputable def descendGradedMap (P : ComplexModel S K) (Q : ComplexModel S L)
    {i j : ℤ} (f : K.X i ⟶ L.X j)
    (hf : ∀ a b, (P.frame i).matrixMap (Q.frame j) f.hom a b ∈ S) :
    P.descend.X i ⟶ Q.descend.X j :=
  ModuleCat.ofHom ((P.frame i).mapOver S (Q.frame j) f.hom hf)

@[simp]
theorem descendGradedMap_apply (P : ComplexModel S K) (Q : ComplexModel S L)
    {i j : ℤ} (f : K.X i ⟶ L.X j)
    (hf : ∀ a b, (P.frame i).matrixMap (Q.frame j) f.hom a b ∈ S)
    (x : FiniteFreeRetract.pointsOver S (P.frame i)) :
    (show FiniteFreeRetract.pointsOver S (Q.frame j) from descendGradedMap P Q f hf x).val = f x := rfl

noncomputable def descendGradedIso (P : ComplexModel S K) (Q : ComplexModel S L)
    {i j : ℤ} (e : K.X i ≅ L.X j)
    (he : ∀ a b, (P.frame i).matrixMap (Q.frame j) e.hom.hom a b ∈ S)
    (hi : ∀ a b, (Q.frame j).matrixMap (P.frame i) e.inv.hom a b ∈ S) :
    P.descend.X i ≅ Q.descend.X j where
  hom := descendGradedMap P Q e.hom he
  inv := descendGradedMap Q P e.inv hi
  hom_inv_id := by
    apply ModuleCat.hom_injective
    apply LinearMap.ext
    intro x
    change FiniteFreeRetract.pointsOver S (P.frame i) at x
    apply Subtype.ext
    change e.inv (e.hom (x : K.X i)) = (x : K.X i)
    exact congrArg (fun f : K.X i ⟶ K.X i => f x) e.hom_inv_id
  inv_hom_id := by
    apply ModuleCat.hom_injective
    apply LinearMap.ext
    intro x
    change FiniteFreeRetract.pointsOver S (Q.frame j) at x
    apply Subtype.ext
    change e.hom (e.inv (x : L.X j)) = (x : L.X j)
    exact congrArg (fun f : L.X j ⟶ L.X j => f x) e.inv_hom_id

abbrev mapEntries (P : ComplexModel S K) (Q : ComplexModel S L) (f : K ⟶ L) : Prop :=
  ∀ i a b, (P.frame i).matrixMap (Q.frame i) (f.f i).hom a b ∈ S

noncomputable def descendMap (P : ComplexModel S K) (Q : ComplexModel S L) (f : K ⟶ L)
    (hf : mapEntries P Q f) : P.descend ⟶ Q.descend where
  f i := ModuleCat.ofHom ((P.frame i).mapOver S (Q.frame i) (f.f i).hom (hf i))
  comm' i j _ := by
    apply ModuleCat.hom_injective
    apply LinearMap.ext
    intro x
    change FiniteFreeRetract.pointsOver S (P.frame i) at x
    apply Subtype.ext
    change (L.d i j) ((f.f i) (x : K.X i)) = (f.f j) ((K.d i j) (x : K.X i))
    exact congrArg (fun g : K.X i ⟶ L.X j => g x) (f.comm i j)

theorem descend_boundedFiniteProjective (P : ComplexModel S K) (hK : BoundedFiniteProjective K) :
    Nonempty (BoundedFiniteProjective P.descend) := by
  refine ⟨⟨hK.lo, hK.hi, ?_, ?_, ?_⟩⟩
  · intro i
    exact ((P.frame i).pointsOver_finite_projective S (P.idEntries i)).1
  · intro i
    change Projective (ModuleCat.of S (FiniteFreeRetract.pointsOver S (P.frame i)))
    have := ((P.frame i).pointsOver_finite_projective S (P.idEntries i)).2
    exact ModuleCat.projective_of_categoryTheory_projective _
  · intro i hi
    change IsZero (ModuleCat.of S (FiniteFreeRetract.pointsOver S (P.frame i)))
    have := ModuleCat.isZero_iff_subsingleton.mp (hK.zeroOutside i hi)
    exact ModuleCat.isZero_iff_subsingleton.mpr (inferInstance :
      Subsingleton (FiniteFreeRetract.pointsOver S (P.frame i)))

noncomputable def scalarIso (P : ComplexModel S K) :
    ((tensorModules (R := S) (S := R)).mapHomologicalComplex _).obj P.descend ≅ K := by
  let e (i : ℤ) := (P.frame i).extendPointsEquiv S (P.idEntries i)
  refine HomologicalComplex.Hom.isoOfComponents (fun i => (e i).toModuleIso) ?_
  intro i j _
  apply ModuleCat.hom_injective
  exact ((P.frame i).extendPoints_mapOver S (P.frame j) (K.d i j).hom
    (P.differentialEntries i j)).symm

theorem scalarIso_naturality (P : ComplexModel S K) (Q : ComplexModel S L)
    (f : K ⟶ L) (hf : mapEntries P Q f) :
    ((tensorModules (R := S) (S := R)).mapHomologicalComplex _).map (descendMap P Q f hf) ≫
      (Q.scalarIso).hom = (P.scalarIso).hom ≫ f := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_injective
  exact (P.frame i).extendPoints_mapOver S (Q.frame i) (f.f i).hom (hf i)

theorem mapEntries_id (P : ComplexModel S K) : mapEntries P P (𝟙 K) := P.idEntries

theorem mapEntries_comp (P : ComplexModel S K) (Q : ComplexModel S L) (U : ComplexModel S M)
    {f : K ⟶ L} {g : L ⟶ M} (hf : mapEntries P Q f) (hg : mapEntries Q U g) :
    mapEntries P U (f ≫ g) := by
  intro i a b
  change (P.frame i).matrixMap (U.frame i) ((g.f i).hom.comp (f.f i).hom) a b ∈ S
  rw [FiniteFreeRetract.matrixMap_comp, Matrix.mul_apply]
  exact S.sum_mem fun k _ => S.mul_mem (hg i a k) (hf i k b)

theorem descendMap_id (P : ComplexModel S K) :
    descendMap P P (𝟙 K) (mapEntries_id P) = 𝟙 P.descend := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_injective
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

theorem descendMap_comp (P : ComplexModel S K) (Q : ComplexModel S L) (U : ComplexModel S M)
    {f : K ⟶ L} {g : L ⟶ M} (hf : mapEntries P Q f) (hg : mapEntries Q U g) :
    descendMap P U (f ≫ g) (mapEntries_comp P Q U hf hg) =
      descendMap P Q f hf ≫ descendMap Q U g hg := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_injective
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

theorem mapEntries_zero (P : ComplexModel S K) (Q : ComplexModel S L) : mapEntries P Q 0 := by
  intro i a b
  simp

theorem mapEntries_add (P : ComplexModel S K) (Q : ComplexModel S L) {f g : K ⟶ L}
    (hf : mapEntries P Q f) (hg : mapEntries P Q g) : mapEntries P Q (f + g) := by
  intro i a b
  simpa only [HomologicalComplex.add_f_apply, ModuleCat.hom_add, map_add, Matrix.add_apply] using
    S.add_mem (hf i a b) (hg i a b)

theorem descendMap_zero (P : ComplexModel S K) (Q : ComplexModel S L) :
    descendMap P Q 0 (mapEntries_zero P Q) = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_injective
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

theorem descendMap_add (P : ComplexModel S K) (Q : ComplexModel S L) {f g : K ⟶ L}
    (hf : mapEntries P Q f) (hg : mapEntries P Q g) :
    descendMap P Q (f + g) (mapEntries_add P Q hf hg) =
      descendMap P Q f hf + descendMap P Q g hg := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_injective
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

theorem descendMap_congr (P : ComplexModel S K) (Q : ComplexModel S L) {f g : K ⟶ L}
    (hf : mapEntries P Q f) (hg : mapEntries P Q g) (h : f = g) :
    descendMap P Q f hf = descendMap P Q g hg := by
  subst g
  rfl

abbrev homotopyEntries (P : ComplexModel S K) (Q : ComplexModel S L) {f g : K ⟶ L}
    (h : Homotopy f g) : Prop :=
  ∀ i j a b, (P.frame i).matrixMap (Q.frame j) (h.hom i j).hom a b ∈ S

noncomputable def descendHomotopy (P : ComplexModel S K) (Q : ComplexModel S L)
    {f g : K ⟶ L} (hf : mapEntries P Q f) (hg : mapEntries P Q g) (h : Homotopy f g)
    (hh : homotopyEntries P Q h) : Homotopy (descendMap P Q f hf) (descendMap P Q g hg) where
  hom i j := descendGradedMap P Q (h.hom i j) (hh i j)
  zero i j hij := by
    apply ModuleCat.hom_injective
    apply LinearMap.ext
    intro x
    change FiniteFreeRetract.pointsOver S (P.frame i) at x
    apply Subtype.ext
    change (h.hom i j) (x : K.X i) = 0
    exact congrArg (fun u : K.X i ⟶ L.X j => u x) (h.zero i j hij)
  comm i := by
    have hnext : (ComplexShape.up ℤ).Rel i (i + 1) := by simp
    have hprev : (ComplexShape.up ℤ).Rel (i - 1) i := by simp
    rw [dNext_eq _ hnext, prevD_eq _ hprev]
    have he := h.comm i
    rw [dNext_eq _ hnext, prevD_eq _ hprev] at he
    apply ModuleCat.hom_injective
    apply LinearMap.ext
    intro x
    change FiniteFreeRetract.pointsOver S (P.frame i) at x
    apply Subtype.ext
    change (f.f i) (x : K.X i) = (h.hom (i + 1) i) ((K.d i (i + 1)) (x : K.X i)) +
      (L.d (i - 1) i) ((h.hom i (i - 1)) (x : K.X i)) + (g.f i) (x : K.X i)
    exact congrArg (fun u : K.X i ⟶ L.X i => u x) he

noncomputable def descendHomotopyEquiv (P : ComplexModel S K) (Q : ComplexModel S L)
    (e : HomotopyEquiv K L) (he : mapEntries P Q e.hom) (hi : mapEntries Q P e.inv)
    (hh : homotopyEntries P P e.homotopyHomInvId) (hg : homotopyEntries Q Q e.homotopyInvHomId) :
    HomotopyEquiv P.descend Q.descend where
  hom := descendMap P Q e.hom he
  inv := descendMap Q P e.inv hi
  homotopyHomInvId := by
    rw [← descendMap_comp P Q P he hi, ← descendMap_id P]
    exact descendHomotopy P P _ _ e.homotopyHomInvId hh
  homotopyInvHomId := by
    rw [← descendMap_comp Q P Q hi he, ← descendMap_id Q]
    exact descendHomotopy Q Q _ _ e.homotopyInvHomId hg

theorem nullHomotopy_of_model (P : ComplexModel S K) (Q : ComplexModel S L)
    (f : K ⟶ L) (hf : mapEntries P Q f)
    (h : Nonempty (Homotopy (descendMap P Q f hf) 0)) : Nonempty (Homotopy f 0) := by
  obtain ⟨h⟩ := h
  let F := tensorModules (R := S) (S := R)
  let G := F.mapHomologicalComplex (ComplexShape.up ℤ)
  have hF : Homotopy (G.map (descendMap P Q f hf)) 0 := by
    simpa only [Functor.map_zero] using F.mapHomotopy h
  have hcomp := (hF.compLeft P.scalarIso.inv).compRight Q.scalarIso.hom
  have hn := scalarIso_naturality P Q f hf
  change G.map (descendMap P Q f hf) ≫ Q.scalarIso.hom = P.scalarIso.hom ≫ f at hn
  refine ⟨?_⟩
  simpa [Category.assoc, hn] using hcomp

/-- The restricted inclusions and projections of a binary biproduct are
also a biproduct for the complexes over the subalgebra. -/
noncomputable def descendBiprodIso (P : ComplexModel S K) (Q : ComplexModel S L)
    (D : ComplexModel S (K ⊞ L)) (ι₁ : mapEntries P D biprod.inl)
    (ι₂ : mapEntries Q D biprod.inr) (π₁ : mapEntries D P biprod.fst)
    (π₂ : mapEntries D Q biprod.snd) : D.descend ≅ P.descend ⊞ Q.descend := by
  let c : BinaryBicone P.descend Q.descend :=
    { pt := D.descend
      inl := descendMap P D biprod.inl ι₁
      inr := descendMap Q D biprod.inr ι₂
      fst := descendMap D P biprod.fst π₁
      snd := descendMap D Q biprod.snd π₂
      inl_fst := by
        rw [← descendMap_comp P D P ι₁ π₁, ← descendMap_id P]
        exact descendMap_congr P P _ _ biprod.inl_fst
      inl_snd := by
        rw [← descendMap_comp P D Q ι₁ π₂, ← descendMap_zero P Q]
        exact descendMap_congr P Q _ _ biprod.inl_snd
      inr_fst := by
        rw [← descendMap_comp Q D P ι₂ π₁, ← descendMap_zero Q P]
        exact descendMap_congr Q P _ _ biprod.inr_fst
      inr_snd := by
        rw [← descendMap_comp Q D Q ι₂ π₂, ← descendMap_id Q]
        exact descendMap_congr Q Q _ _ biprod.inr_snd }
  refine biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal c ?_)
  change descendMap D P biprod.fst π₁ ≫ descendMap P D biprod.inl ι₁ +
    descendMap D Q biprod.snd π₂ ≫ descendMap Q D biprod.inr ι₂ = 𝟙 D.descend
  rw [← descendMap_comp D P D π₁ ι₁, ← descendMap_comp D Q D π₂ ι₂,
    ← descendMap_add D D, ← descendMap_id D]
  exact descendMap_congr D D _ _ biprod.total

noncomputable def descendShiftOneIso (P : ComplexModel S K)
    (W : ComplexModel S (K⟦(1 : ℤ)⟧))
    (h : ∀ i a b, (W.frame i).matrixMap (P.frame (i + 1)) LinearMap.id a b ∈ S)
    (g : ∀ i a b, (P.frame (i + 1)).matrixMap (W.frame i) LinearMap.id a b ∈ S) :
    W.descend ≅ P.descend⟦(1 : ℤ)⟧ := by
  let e (i : ℤ) : W.descend.X i ≅ P.descend.X (i + 1) :=
    descendGradedIso W P (i := i) (j := i + 1) (Iso.refl (K.X (i + 1))) (h i) (g i)
  refine HomologicalComplex.Hom.isoOfComponents e ?_
  intro i j _
  apply ModuleCat.hom_injective
  apply LinearMap.ext
  intro x
  change FiniteFreeRetract.pointsOver S (W.frame i) at x
  apply Subtype.ext
  change ((1 : ℤ).negOnePow • K.d (i + 1) (j + 1)) x.val =
    ((K⟦(1 : ℤ)⟧).d i j) x.val
  rfl

end ComplexModel

section Coefficients

variable {K L : CochainComplex (ModuleCat R) ℤ}

def coefficientSet (p : ∀ i, FiniteFreeRetract R (K.X i))
    (q : ∀ i, FiniteFreeRetract R (L.X i)) (f : ∀ i j, K.X i ⟶ L.X j) : Set R :=
  ⋃ (i : ℤ) (j : ℤ), Set.range fun ab : Fin (q j).size × Fin (p i).size =>
    (p i).matrixMap (q j) (f i j).hom ab.1 ab.2

theorem coefficientSet_finite (p : ∀ i, FiniteFreeRetract R (K.X i))
    (q : ∀ i, FiniteFreeRetract R (L.X i)) (f : ∀ i j, K.X i ⟶ L.X j)
    (hK : BoundedFiniteProjective K) (hL : BoundedFiniteProjective L) :
    (coefficientSet p q f).Finite := by
  let entries (i j : ℤ) := Set.range fun ab : Fin (q j).size × Fin (p i).size =>
    (p i).matrixMap (q j) (f i j).hom ab.1 ab.2
  let boundedEntries := ⋃ i ∈ Set.Icc hK.lo hK.hi, ⋃ j ∈ Set.Icc hL.lo hL.hi, entries i j
  have hfin : boundedEntries.Finite :=
    (Set.finite_Icc _ _).biUnion fun i _ =>
      (Set.finite_Icc _ _).biUnion fun j _ => Set.finite_range _
  apply (hfin.insert (0 : R)).subset
  intro x hx
  change x ∈ ⋃ (i : ℤ) (j : ℤ), entries i j at hx
  obtain ⟨i, j, ⟨ab, rfl⟩⟩ := Set.mem_iUnion₂.mp hx
  have hzero (hz : f i j = 0) :
      (p i).matrixMap (q j) (f i j).hom ab.1 ab.2 ∈ insert 0 boundedEntries := by
    rw [hz, ModuleCat.hom_zero, map_zero, Matrix.zero_apply]
    exact Set.mem_insert _ _
  by_cases hi : i ∈ Set.Icc hK.lo hK.hi
  · by_cases hj : j ∈ Set.Icc hL.lo hL.hi
    · exact Set.mem_insert_of_mem _ (Set.mem_iUnion₂.mpr ⟨i, hi,
        Set.mem_iUnion₂.mpr ⟨j, hj, ⟨ab, rfl⟩⟩⟩)
    · have hj' : j < hL.lo ∨ hL.hi < j := by simpa only [Set.mem_Icc, not_and_or, not_le] using hj
      exact hzero ((hL.zeroOutside j hj').eq_of_tgt _ _)
  · have hi' : i < hK.lo ∨ hK.hi < i := by simpa only [Set.mem_Icc, not_and_or, not_le] using hi
    exact hzero ((hK.zeroOutside i hi').eq_of_src _ _)

private noncomputable def gradedIdentity (K : CochainComplex (ModuleCat R) ℤ) (i j : ℤ) :
    K.X i ⟶ K.X j := if h : i = j then eqToHom (congrArg K.X h) else 0

/-- One finitely generated subalgebra contains all entries of the bounded
complexes and of a finite collection of graded maps between them. -/
theorem exists_models_for_finite_diagram {V E : Type} [Finite V] [Finite E]
    (K : V → CochainComplex (ModuleCat R) ℤ) (hK : ∀ v, BoundedFiniteProjective (K v))
    (src tgt : E → V) (f : ∀ e i j, (K (src e)).X i ⟶ (K (tgt e)).X j) :
    ∃ A : Subalgebra ℤ R, Algebra.FiniteType ℤ A ∧
      ∃ P : ∀ v, ComplexModel A (K v), ∀ e i j a b,
        ((P (src e)).frame i).matrixMap ((P (tgt e)).frame j) (f e i j).hom a b ∈ A := by
  classical
  let p (v : V) (i : ℤ) : FiniteFreeRetract R ((K v).X i) := by
    have := (hK v).finite i
    have := (hK v).projective i
    exact Classical.choice FiniteFreeRetract.nonempty_of_finite_projective
  let localEntries (v : V) := coefficientSet (p v) (p v) (gradedIdentity (K v)) ∪
    coefficientSet (p v) (p v) (K v).d
  let edgeEntries (e : E) := coefficientSet (p (src e)) (p (tgt e)) (f e)
  let entries := (⋃ v, localEntries v) ∪ ⋃ e, edgeEntries e
  have hfin : entries.Finite :=
    (Set.finite_iUnion fun v =>
      (coefficientSet_finite _ _ _ (hK v) (hK v)).union
        (coefficientSet_finite _ _ _ (hK v) (hK v))).union
          (Set.finite_iUnion fun e => coefficientSet_finite _ _ _ (hK (src e)) (hK (tgt e)))
  let A := Algebra.adjoin ℤ entries
  have hfg : A.FG := ⟨hfin.toFinset, by simp [A, hfin.coe_toFinset]⟩
  let P (v : V) : ComplexModel A (K v) :=
    { frame := p v
      idEntries := fun i a b => Algebra.subset_adjoin (Set.mem_union_left _
        (Set.mem_iUnion.mpr ⟨v, Set.mem_union_left _ (Set.mem_iUnion₂.mpr ⟨i, i,
          ⟨(a, b), by simp [gradedIdentity]⟩⟩)⟩))
      differentialEntries := fun i j a b => Algebra.subset_adjoin (Set.mem_union_left _
        (Set.mem_iUnion.mpr ⟨v, Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨i, j,
          ⟨(a, b), rfl⟩⟩)⟩)) }
  refine ⟨A, A.fg_iff_finiteType.mp hfg, P, ?_⟩
  intro e i j a b
  exact Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨e,
    Set.mem_iUnion₂.mpr ⟨i, j, ⟨(a, b), rfl⟩⟩⟩))

end Coefficients

end PerfectTriangle



open CategoryTheory CategoryTheory.Limits CochainComplex HomologicalComplex
open HomologicalComplex.homotopyCofiber

namespace PerfectTriangle.ComplexModel

variable {R : Type} [CommRing R] {S : Subalgebra ℤ R}
  {K L : CochainComplex (ModuleCat R) ℤ}

structure ConeMapEntries (P : ComplexModel S K) (Q : ComplexModel S L) (f : K ⟶ L)
    (D : ComplexModel S (mappingCone f)) : Prop where
  inl (i : ℤ) : ∀ a b, (P.frame (i + 1)).matrixMap (D.frame i)
    (inlX f (i + 1) i rfl).hom a b ∈ S
  inr (i : ℤ) : ∀ a b, (Q.frame i).matrixMap (D.frame i) (inrX f i).hom a b ∈ S
  fst (i : ℤ) : ∀ a b, (D.frame i).matrixMap (P.frame (i + 1))
    (fstX f i (i + 1) rfl).hom a b ∈ S
  snd (i : ℤ) : ∀ a b, (D.frame i).matrixMap (Q.frame i) (sndX f i).hom a b ∈ S

private theorem cone_total (f : K ⟶ L) (i : ℤ) :
    fstX f i (i + 1) rfl ≫ inlX f (i + 1) i rfl +
      sndX f i ≫ inrX f i = 𝟙 (mappingCone f).X i := by
  have h : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
  apply ext_to_X f i (i + 1) h
  · simp only [Preadditive.add_comp, Category.assoc, inlX_fstX f (i + 1) i h,
      inrX_fstX f i (i + 1) h, Category.comp_id, comp_zero, add_zero]
    exact (Category.id_comp (fstX f i (i + 1) h)).symm
  · simp only [Preadditive.add_comp, Category.assoc, inlX_sndX f (i + 1) i h,
      inrX_sndX f i, Category.comp_id, comp_zero, zero_add]
    exact (Category.id_comp (sndX f i)).symm

noncomputable def descendConeIso (P : ComplexModel S K) (Q : ComplexModel S L)
    (f : K ⟶ L) (hf : mapEntries P Q f) (D : ComplexModel S (mappingCone f))
    (hD : ConeMapEntries P Q f D) : D.descend ≅ mappingCone (descendMap P Q f hf) := by
  let g := descendMap P Q f hf
  let l (i : ℤ) := descendGradedMap P D (inlX f (i + 1) i rfl) (hD.inl i)
  let r (i : ℤ) := descendGradedMap Q D (inrX f i) (hD.inr i)
  let p (i : ℤ) := descendGradedMap D P (fstX f i (i + 1) rfl) (hD.fst i)
  let q (i : ℤ) := descendGradedMap D Q (sndX f i) (hD.snd i)
  let b (i : ℤ) : BinaryBicone (P.descend.X (i + 1)) (Q.descend.X i) :=
    { pt := D.descend.X i
      inl := l i
      inr := r i
      fst := p i
      snd := q i
      inl_fst := by
        apply ModuleCat.hom_injective
        apply LinearMap.ext
        intro x
        change FiniteFreeRetract.pointsOver S (P.frame (i + 1)) at x
        apply Subtype.ext
        exact congrArg (fun u : K.X (i + 1) ⟶ K.X (i + 1) => u x.val) (inlX_fstX f _ _ rfl)
      inl_snd := by
        apply ModuleCat.hom_injective
        apply LinearMap.ext
        intro x
        change FiniteFreeRetract.pointsOver S (P.frame (i + 1)) at x
        apply Subtype.ext
        exact congrArg (fun u : K.X (i + 1) ⟶ L.X i => u x.val) (inlX_sndX f _ _ rfl)
      inr_fst := by
        apply ModuleCat.hom_injective
        apply LinearMap.ext
        intro x
        change FiniteFreeRetract.pointsOver S (Q.frame i) at x
        apply Subtype.ext
        exact congrArg (fun u : L.X i ⟶ K.X (i + 1) => u x.val) (inrX_fstX f _ _ rfl)
      inr_snd := by
        apply ModuleCat.hom_injective
        apply LinearMap.ext
        intro x
        change FiniteFreeRetract.pointsOver S (Q.frame i) at x
        apply Subtype.ext
        exact congrArg (fun u : L.X i ⟶ L.X i => u x.val) (inrX_sndX f i) }
  have btotal (i : ℤ) : (b i).fst ≫ (b i).inl + (b i).snd ≫ (b i).inr = 𝟙 (b i).pt := by
    apply ModuleCat.hom_injective
    apply LinearMap.ext
    intro x
    change FiniteFreeRetract.pointsOver S (D.frame i) at x
    apply Subtype.ext
    exact congrArg (fun u : (mappingCone f).X i ⟶ (mappingCone f).X i => u x.val) (cone_total f i)
  let e (i : ℤ) : D.descend.X i ≅ homotopyCofiber.X g i :=
    biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal (b i) (btotal i)) ≪≫
      (XIsoBiprod g i (i + 1) rfl).symm
  have ep (i : ℤ) : (e i).hom ≫ fstX g i (i + 1) rfl = p i := by
    let E := XIsoBiprod g i (i + 1) rfl
    change (biprod.lift (p i) (q i) ≫ E.inv) ≫ E.hom ≫ biprod.fst = p i
    simp
  have eq (i : ℤ) : (e i).hom ≫ sndX g i = q i := by
    have h : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
    have hn := (ComplexShape.up ℤ).next_eq' h
    have hs : sndX g i = (XIsoBiprod g i (i + 1) h).hom ≫ biprod.snd := by
      have hd (j : ℤ) (hj : (ComplexShape.up ℤ).Rel i j) (he : j = i + 1) :
          (XIsoBiprod g i j hj).hom ≫ biprod.snd = (XIsoBiprod g i (i + 1) h).hom ≫ biprod.snd := by
        subst j
        rfl
      have hnext : (ComplexShape.up ℤ).Rel i ((ComplexShape.up ℤ).next i) := hn.symm ▸ h
      dsimp [sndX]
      rw [dif_pos hnext]
      exact hd _ hnext hn
    rw [hs]
    let E := XIsoBiprod g i (i + 1) h
    change (biprod.lift (p i) (q i) ≫ E.inv) ≫ E.hom ≫ biprod.snd = q i
    simp
  refine HomologicalComplex.Hom.isoOfComponents e ?_
  intro i j hij
  change i + 1 = j at hij
  subst j
  change (e i).hom ≫ homotopyCofiber.d g i (i + 1) =
    D.descend.d i (i + 1) ≫ (e (i + 1)).hom
  have h (j : ℤ) : (ComplexShape.up ℤ).Rel j (j + 1) := rfl
  apply ext_to_X g (i + 1) (i + 1 + 1) (h (i + 1))
  · rw [Category.assoc, Category.assoc, ep (i + 1),
      d_fstX g i (i + 1) (i + 1 + 1) (h i) (h (i + 1)), Preadditive.comp_neg,
      ← Category.assoc (e i).hom, ep i]
    apply ModuleCat.hom_injective
    apply LinearMap.ext
    intro x
    change FiniteFreeRetract.pointsOver S (D.frame i) at x
    apply Subtype.ext
    simp only [ModuleCat.hom_neg]
    change -(K.d (i + 1) (i + 1 + 1)) (fstX f i (i + 1) (h i) x.val) =
      fstX f (i + 1) (i + 1 + 1) (h (i + 1)) (homotopyCofiber.d f i (i + 1) x.val)
    have hR : -(fstX f i (i + 1) (h i) ≫ K.d (i + 1) (i + 1 + 1)) =
        homotopyCofiber.d f i (i + 1) ≫ fstX f (i + 1) (i + 1 + 1) (h (i + 1)) :=
      (d_fstX f i (i + 1) (i + 1 + 1) (h i) (h (i + 1))).symm
    exact congrArg (fun u : homotopyCofiber.X f i ⟶ K.X (i + 1 + 1) => u.hom x.val) hR
  · rw [Category.assoc, Category.assoc, eq (i + 1), d_sndX g i (i + 1) (h i),
      Preadditive.comp_add, ← Category.assoc (e i).hom, ep i, ← Category.assoc (e i).hom, eq i]
    apply ModuleCat.hom_injective
    apply LinearMap.ext
    intro x
    change FiniteFreeRetract.pointsOver S (D.frame i) at x
    apply Subtype.ext
    exact congrArg (fun u : (mappingCone f).X i ⟶ L.X (i + 1) => u x.val)
      (d_sndX f i (i + 1) (h i)).symm

end PerfectTriangle.ComplexModel



open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CochainComplex HomologicalComplex.homotopyCofiber OMA.S_mo_336050

namespace PerfectTriangle

private inductive Vertex where
  | source | target | shifted | cone | sum
  deriving DecidableEq

private instance : Fintype Vertex := Fintype.ofList
  [.source, .target, .shifted, .cone, .sum] (by intro v; cases v <;> simp)

private inductive Edge where
  | definingMap | shiftHom | shiftInv | coneInl | coneInr | coneFst | coneSnd
  | sumInl | sumInr | sumFst | sumSnd | comparison | comparisonInv | coneHomotopy | sumHomotopy
  deriving DecidableEq

private instance : Fintype Edge := Fintype.ofList
  [.definingMap, .shiftHom, .shiftInv, .coneInl, .coneInr, .coneFst, .coneSnd,
    .sumInl, .sumInr, .sumFst, .sumSnd, .comparison, .comparisonInv, .coneHomotopy, .sumHomotopy]
  (by intro e; cases e <;> simp)

private abbrev Edge.src : Edge → Vertex
  | .definingMap | .shiftInv | .coneInl => .source
  | .shiftHom | .sumInr => .shifted
  | .coneInr | .sumInl => .target
  | .coneFst | .coneSnd | .comparison | .coneHomotopy => .cone
  | .sumFst | .sumSnd | .comparisonInv | .sumHomotopy => .sum

private abbrev Edge.tgt : Edge → Vertex
  | .definingMap | .coneSnd | .sumFst => .target
  | .shiftHom | .coneFst => .source
  | .shiftInv | .sumSnd => .shifted
  | .coneInl | .coneInr | .comparisonInv | .coneHomotopy => .cone
  | .sumInl | .sumInr | .comparison | .sumHomotopy => .sum

section Diagram

variable {R : Type} [CommRing R] {K L : CochainComplex (ModuleCat R) ℤ}

private noncomputable abbrev vertices (f : K ⟶ L) : Vertex → CochainComplex (ModuleCat R) ℤ
  | .source => K
  | .target => L
  | .shifted => K⟦(1 : ℤ)⟧
  | .cone => mappingCone f
  | .sum => L ⊞ K⟦(1 : ℤ)⟧

private def diagonal {A B : CochainComplex (ModuleCat R) ℤ} (f : ∀ i, A.X i ⟶ B.X i)
    (i j : ℤ) : A.X i ⟶ B.X j :=
  if h : i = j then f i ≫ eqToHom (congrArg B.X h) else 0

private def upperDiagonal {A B : CochainComplex (ModuleCat R) ℤ}
    (f : ∀ i : ℤ, A.X i ⟶ B.X (i + 1)) (i j : ℤ) : A.X i ⟶ B.X j :=
  if h : i + 1 = j then f i ≫ eqToHom (congrArg B.X h) else 0

private def lowerDiagonal {A B : CochainComplex (ModuleCat R) ℤ}
    (f : ∀ j : ℤ, A.X (j + 1) ⟶ B.X j) (i j : ℤ) : A.X i ⟶ B.X j :=
  if h : j + 1 = i then eqToHom (congrArg A.X h.symm) ≫ f j else 0

@[simp] private theorem diagonal_same {A B : CochainComplex (ModuleCat R) ℤ}
    (f : ∀ i, A.X i ⟶ B.X i) (i : ℤ) : diagonal f i i = f i := by simp [diagonal]

@[simp] private theorem upperDiagonal_next {A B : CochainComplex (ModuleCat R) ℤ}
    (f : ∀ i : ℤ, A.X i ⟶ B.X (i + 1)) (i : ℤ) : upperDiagonal f i (i + 1) = f i := by
  simp [upperDiagonal]

@[simp] private theorem lowerDiagonal_next {A B : CochainComplex (ModuleCat R) ℤ}
    (f : ∀ i : ℤ, A.X (i + 1) ⟶ B.X i) (i : ℤ) : lowerDiagonal f (i + 1) i = f i := by
  simp [lowerDiagonal]

private noncomputable abbrev edges (f : K ⟶ L)
    (e : HomotopyEquiv (mappingCone f) (L ⊞ K⟦(1 : ℤ)⟧)) :
    (a : Edge) → ∀ i j, (vertices f a.src).X i ⟶ (vertices f a.tgt).X j
  | .definingMap => diagonal f.f
  | .shiftHom => upperDiagonal (fun i => 𝟙 (K.X (i + 1)))
  | .shiftInv => lowerDiagonal (fun i => 𝟙 (K.X (i + 1)))
  | .coneInl => lowerDiagonal (fun i => inlX f (i + 1) i rfl)
  | .coneInr => diagonal (fun i => inrX f i)
  | .coneFst => upperDiagonal (fun i => fstX f i (i + 1) rfl)
  | .coneSnd => diagonal (fun i => sndX f i)
  | .sumInl => diagonal (biprod.inl : L ⟶ L ⊞ K⟦(1 : ℤ)⟧).f
  | .sumInr => diagonal (biprod.inr : K⟦(1 : ℤ)⟧ ⟶ L ⊞ K⟦(1 : ℤ)⟧).f
  | .sumFst => diagonal (biprod.fst : L ⊞ K⟦(1 : ℤ)⟧ ⟶ L).f
  | .sumSnd => diagonal (biprod.snd : L ⊞ K⟦(1 : ℤ)⟧ ⟶ K⟦(1 : ℤ)⟧).f
  | .comparison => diagonal e.hom.f
  | .comparisonInv => diagonal e.inv.f
  | .coneHomotopy => e.homotopyHomInvId.hom
  | .sumHomotopy => e.homotopyInvHomId.hom

private theorem diagonalEntries {S : Subalgebra ℤ R} {A B : CochainComplex (ModuleCat R) ℤ}
    (P : ComplexModel S A) (Q : ComplexModel S B) (f : ∀ i, A.X i ⟶ B.X i)
    (h : ∀ i a b, (P.frame i).matrixMap (Q.frame i) (diagonal f i i).hom a b ∈ S) :
    ∀ i a b, (P.frame i).matrixMap (Q.frame i) (f i).hom a b ∈ S := by
  intro i a b
  simpa only [diagonal_same] using h i a b

private theorem upperEntries {S : Subalgebra ℤ R} {A B : CochainComplex (ModuleCat R) ℤ}
    (P : ComplexModel S A) (Q : ComplexModel S B) (f : ∀ i, A.X i ⟶ B.X (i + 1))
    (h : ∀ i a b, (P.frame i).matrixMap (Q.frame (i + 1)) (upperDiagonal f i (i + 1)).hom a b ∈ S) :
    ∀ i a b, (P.frame i).matrixMap (Q.frame (i + 1)) (f i).hom a b ∈ S := by
  intro i a b
  simpa only [upperDiagonal_next] using h i a b

private theorem lowerEntries {S : Subalgebra ℤ R} {A B : CochainComplex (ModuleCat R) ℤ}
    (P : ComplexModel S A) (Q : ComplexModel S B) (f : ∀ i, A.X (i + 1) ⟶ B.X i)
    (h : ∀ i a b, (P.frame (i + 1)).matrixMap (Q.frame i) (lowerDiagonal f (i + 1) i).hom a b ∈ S) :
    ∀ i a b, (P.frame (i + 1)).matrixMap (Q.frame i) (f i).hom a b ∈ S := by
  intro i a b
  simpa only [lowerDiagonal_next] using h i a b

set_option maxHeartbeats 1500000 in
theorem nullHomotopy_of_splitCone (hK : BoundedFiniteProjective K) (hL : BoundedFiniteProjective L)
    (f : K ⟶ L) (e : HomotopyEquiv (mappingCone f) (L ⊞ K⟦(1 : ℤ)⟧)) :
    Nonempty (Homotopy f 0) := by
  have models (v : Vertex) : BoundedFiniteProjective (vertices f v) := by
    cases v
    · exact hK
    · exact hL
    · exact hK.shift 1
    · exact hK.cone hL f
    · exact hL.sum (hK.shift 1)
  obtain ⟨S, hS, model, h⟩ := exists_models_for_finite_diagram (vertices f) models
    Edge.src Edge.tgt (edges f e)
  let P : ComplexModel S K := model .source
  let Q : ComplexModel S L := model .target
  let W : ComplexModel S (K⟦(1 : ℤ)⟧) := model .shifted
  let C : ComplexModel S (mappingCone f) := model .cone
  let D : ComplexModel S (L ⊞ K⟦(1 : ℤ)⟧) := model .sum
  have hf : P.mapEntries Q f := diagonalEntries P Q f.f (fun i => h .definingMap i i)
  have hC : P.ConeMapEntries Q f C :=
    ⟨lowerEntries P C _ (fun i => h .coneInl (i + 1) i),
      diagonalEntries Q C _ (fun i => h .coneInr i i),
      upperEntries C P _ (fun i => h .coneFst i (i + 1)),
      diagonalEntries C Q _ (fun i => h .coneSnd i i)⟩
  have shiftHom := upperEntries W P (fun i => 𝟙 (K.X (i + 1))) (fun i => h .shiftHom i (i + 1))
  have shiftInv := lowerEntries P W (fun i => 𝟙 (K.X (i + 1))) (fun i => h .shiftInv (i + 1) i)
  let eshift := P.descendShiftOneIso W shiftHom shiftInv
  let econe := P.descendConeIso Q f hf C hC
  let esum := Q.descendBiprodIso W D
    (diagonalEntries Q D _ (fun i => h .sumInl i i))
    (diagonalEntries W D _ (fun i => h .sumInr i i))
    (diagonalEntries D Q _ (fun i => h .sumFst i i))
    (diagonalEntries D W _ (fun i => h .sumSnd i i))
  let eover := C.descendHomotopyEquiv D e
    (diagonalEntries C D e.hom.f (fun i => h .comparison i i))
    (diagonalEntries D C e.inv.f (fun i => h .comparisonInv i i))
    (fun i j a b => h .coneHomotopy i j a b)
    (fun i j a b => h .sumHomotopy i j a b)
  obtain ⟨hP⟩ := P.descend_boundedFiniteProjective hK
  obtain ⟨hQ⟩ := Q.descend_boundedFiniteProjective hL
  have he : Nonempty (HomotopyEquiv (mappingCone (P.descendMap Q f hf)) (Q.descend ⊞ W.descend)) :=
    ⟨(HomotopyEquiv.ofIso econe.symm).trans (eover.trans (HomotopyEquiv.ofIso esum))⟩
  exact P.nullHomotopy_of_model Q f hf
    (nullHomotopy_of_cone_equiv_biprod_of_finiteType hP hQ _ eshift.symm he)

end Diagram

end PerfectTriangle

theorem OMA.solution : type_of% @OMA.S_mo_336050.main := by
  intro R _ _ T hT hA _ hC hsplit
  obtain ⟨K, L, hK, hL, f, ⟨e⟩, finish⟩ := PerfectTriangle.exists_perfect_cone_model T hT hA hC hsplit
  let hShift : (K⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ ≅ K := (shiftEquiv _ (-1 : ℤ)).unitIso.symm.app K
  let e' := e.trans (HomotopyEquiv.ofIso (biprod.mapIso (Iso.refl L) hShift.symm))
  exact finish (PerfectTriangle.nullHomotopy_of_splitCone (hK.shift (-1)) hL f e')

