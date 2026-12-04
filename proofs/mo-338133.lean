import OMAStatements.S_mo_338133

/-!
# A uniserial Kronecker module with a self-extension

Jeremy Rickard identified this example in the discussion of MathOverflow
338133. The two diagonal coordinates are the vertex idempotents. The
remaining two coordinates are the square-zero arrow bimodule. The example
uses the first arrow as the identity and the second as zero. A nonsplit
extension and a resolution by the two idempotent summands of the regular
module give projective dimension exactly one.
-/

namespace OMA.MO338133

open MulOpposite TrivSqZeroExt

universe u

/-- Keep the two arrow coordinates distinct from the two diagonal coordinates.
The diagonal acts on the left via its first coordinate and on the right via its second. -/
def Arrows (K : Type u) := K × K

variable (K : Type u) [Field K]

instance : AddCommGroup (Arrows K) := inferInstanceAs (AddCommGroup (K × K))
instance : Module K (Arrows K) := inferInstanceAs (Module K (K × K))

def rightCharacter : (K × K)ᵐᵒᵖ →+* K where
  toFun a := a.unop.2
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' a b := mul_comm b.unop.2 a.unop.2

instance : Module (K × K) (Arrows K) := Module.compHom _ (RingHom.fst K K)
instance : Module (K × K)ᵐᵒᵖ (Arrows K) := Module.compHom _ (rightCharacter K)

instance : SMulCommClass (K × K) (K × K)ᵐᵒᵖ (Arrows K) where
  smul_comm a b v := by
    change a.1 • (b.unop.2 • v) = b.unop.2 • (a.1 • v)
    exact smul_comm _ _ _

instance : IsScalarTower K (K × K) (Arrows K) where
  smul_assoc r a v := by
    change (r * a.1) • v = r • (a.1 • v)
    exact mul_smul _ _ _

instance : IsScalarTower K (K × K)ᵐᵒᵖ (Arrows K) where
  smul_assoc r a v := by
    change (r * a.unop.2) • v = r • (a.unop.2 • v)
    exact mul_smul _ _ _

abbrev A := TrivSqZeroExt (K × K) (Arrows K)

def coordinates : A K ≃ₗ[K] (K × K) × (K × K) where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional K (A K) := .of_injective (coordinates K).toLinearMap (coordinates K).injective

theorem rank_algebra : Module.finrank K (A K) = 4 := by
  rw [(coordinates K).finrank_eq]
  simp

def elem (a d b c : K) : A K := ((a, d), (b, c))

def diag₁ (a : A K) : K := a.fst.1
def diag₂ (a : A K) : K := a.fst.2
def arrow₁ (a : A K) : K := (show K × K from a.snd).1
def arrow₂ (a : A K) : K := (show K × K from a.snd).2

variable {K}

theorem elem_eta (a : A K) : elem K (diag₁ K a) (diag₂ K a) (arrow₁ K a) (arrow₂ K a) = a := rfl

@[simp] theorem elem_mul (a d b c a' d' b' c' : K) :
    elem K a d b c * elem K a' d' b' c' =
      elem K (a * a') (d * d') (a * b' + d' * b) (a * c' + d' * c) := rfl

@[simp] theorem algebraMap_elem (r : K) : algebraMap K (A K) r = elem K r r 0 0 := rfl

end OMA.MO338133


namespace OMA.MO338133

universe u

variable (K : Type u) [Field K]

@[simp] theorem diag₁_elem (a d b c : K) : diag₁ K (elem K a d b c) = a := rfl
@[simp] theorem diag₂_elem (a d b c : K) : diag₂ K (elem K a d b c) = d := rfl
@[simp] theorem arrow₁_elem (a d b c : K) : arrow₁ K (elem K a d b c) = b := rfl
@[simp] theorem arrow₂_elem (a d b c : K) : arrow₂ K (elem K a d b c) = c := rfl

@[simp] theorem elem_one : elem K 1 1 0 0 = 1 := rfl
@[simp] theorem elem_zero : elem K 0 0 0 0 = 0 := rfl

theorem elem_add (a d b c a' d' b' c' : K) :
    elem K a d b c + elem K a' d' b' c' = elem K (a + a') (d + d') (b + b') (c + c') := rfl

section

variable {X Y : Type u} [AddCommGroup X] [AddCommGroup Y] [Module K X] [Module K Y]

def repAction (f g : Y →ₗ[K] X) (a : A K) (p : X × Y) : X × Y :=
  (diag₁ K a • p.1 + arrow₁ K a • f p.2 + arrow₂ K a • g p.2, diag₂ K a • p.2)

theorem repAction_elem (f g : Y →ₗ[K] X) (a d b c : K) (p : X × Y) :
    repAction K f g (elem K a d b c) p = (a • p.1 + b • f p.2 + c • g p.2, d • p.2) := rfl

/-- A pair of parallel linear maps from the source vertex to the target vertex
induces the corresponding module over the Kronecker algebra. -/
abbrev representation (f g : Y →ₗ[K] X) : Module (A K) (X × Y) where
  smul := repAction K f g
  one_smul p := by
    change repAction K f g 1 p = p
    rw [← elem_one K, repAction_elem]
    simp
  mul_smul a b p := by
    change repAction K f g (a * b) p = repAction K f g a (repAction K f g b p)
    rw [← elem_eta a, ← elem_eta b]
    apply Prod.ext
    · simp only [elem_mul, repAction_elem, Prod.fst, Prod.snd, map_smul, add_smul, smul_add]
      module
    · simp [elem_mul, repAction_elem, mul_smul]
  smul_zero a := by
    change repAction K f g a 0 = 0
    simp [repAction]
  smul_add a p q := by
    change repAction K f g a (p + q) = repAction K f g a p + repAction K f g a q
    apply Prod.ext
    · simp only [repAction, Prod.fst_add, Prod.snd_add, Prod.fst, smul_add, map_add]
      abel
    · simp [repAction, smul_add]
  add_smul a b p := by
    change repAction K f g (a + b) p = repAction K f g a p + repAction K f g b p
    rw [← elem_eta a, ← elem_eta b]
    simp only [elem_add, repAction_elem, add_smul]
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst]
      abel
    · rfl
  zero_smul p := by
    change repAction K f g 0 p = 0
    rw [← elem_zero K, repAction_elem]
    simp

theorem representation_isScalarTower (f g : Y →ₗ[K] X) :
    letI := representation K f g
    IsScalarTower K (A K) (X × Y) := by
  letI := representation K f g
  refine ⟨fun r a p => ?_⟩
  rw [← elem_eta a]
  change repAction K f g (elem K (r * diag₁ K a) (r * diag₂ K a)
    (r * arrow₁ K a) (r * arrow₂ K a)) p = r • repAction K f g (elem K (diag₁ K a)
      (diag₂ K a) (arrow₁ K a) (arrow₂ K a)) p
  apply Prod.ext <;> simp [repAction_elem, mul_smul, smul_add]

end

abbrev M := K × K
def E := (K × K) × (K × K)
abbrev P := (K × K) × K

instance : AddCommGroup (E K) := inferInstanceAs (AddCommGroup ((K × K) × (K × K)))

def shift : (K × K) →ₗ[K] K × K where
  toFun p := (p.2, 0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def intoFirst : K →ₗ[K] K × K where
  toFun x := (x, 0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def intoSecond : K →ₗ[K] K × K where
  toFun x := (0, x)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

instance : Module (A K) (M K) := representation K LinearMap.id 0
instance : Module (A K) (E K) := representation K LinearMap.id (shift K)
instance : Module (A K) (P K) := representation K (intoFirst K) (intoSecond K)

instance : IsScalarTower K (A K) (M K) := representation_isScalarTower K LinearMap.id 0

@[simp] theorem smul_M_elem (a d b c : K) (p : M K) :
    elem K a d b c • p = (a * p.1 + b * p.2, d * p.2) := by
  change (a * p.1 + b * p.2 + c * 0, d * p.2) = _
  simp

theorem smul_E_elem (a d b c : K) (p : E K) :
    elem K a d b c • p =
      ((a * p.1.1 + b * p.2.1 + c * p.2.2, a * p.1.2 + b * p.2.2),
        (d * p.2.1, d * p.2.2)) := by
  change ((a * p.1.1 + b * p.2.1 + c * p.2.2, a * p.1.2 + b * p.2.2 + c * 0),
    (d * p.2.1, d * p.2.2)) = _
  simp

theorem smul_P_elem (a d b c : K) (p : P K) :
    elem K a d b c • p = ((a * p.1.1 + b * p.2, a * p.1.2 + c * p.2), d * p.2) := by
  change ((a * p.1.1 + b * p.2 + c * 0, a * p.1.2 + b * 0 + c * p.2), d * p.2) = _
  simp

end OMA.MO338133

namespace OMA.MO338133

open CategoryTheory OMA.S_mo_338133

universe u

variable (K : Type u) [Field K]

theorem uniserial : IsUniserial (ModuleCat.of (A K) (M K)) := by
  intro U V
  have full (W : Submodule (A K) (M K)) {p : M K} (hp : p ∈ W) (hy : p.2 ≠ 0) (q : M K) : q ∈ W := by
    have hx₁ := W.smul_mem (elem K 0 0 (q.1 / p.2) 0) hp
    have hy₁ := W.smul_mem (elem K 0 (q.2 / p.2) 0 0) hp
    have hx₂ : ((q.1, 0) : M K) ∈ W := by simpa [div_mul_cancel₀ _ hy] using hx₁
    have hy₂ : ((0, q.2) : M K) ∈ W := by simpa [div_mul_cancel₀ _ hy] using hy₁
    simpa using W.add_mem hx₂ hy₂
  by_cases hU : ∃ p : M K, p ∈ U ∧ p.2 ≠ 0
  · obtain ⟨p, hpm, hp⟩ := hU
    exact Or.inr (fun q _ => full U hpm hp q)
  by_cases hVY : ∃ p : M K, p ∈ V ∧ p.2 ≠ 0
  · obtain ⟨p, hpm, hp⟩ := hVY
    exact Or.inl (fun q _ => full V hpm hp q)
  by_cases hV : ∃ p : M K, p ∈ V ∧ p.1 ≠ 0
  · obtain ⟨p, hpm, hp⟩ := hV
    left
    intro q hq
    have hq₂ : q.2 = 0 := not_ne_iff.mp (fun h => hU ⟨q, hq, h⟩)
    have hq₁ := V.smul_mem (elem K (q.1 / p.1) 0 0 0) hpm
    have hq' : ((q.1, 0) : M K) = q := Prod.ext rfl hq₂.symm
    rw [← hq']
    simpa [div_mul_cancel₀ _ hp] using hq₁
  right
  intro q hq
  have hq₁ : q.1 = 0 := not_ne_iff.mp (fun h => hV ⟨q, hq, h⟩)
  have hq₂ : q.2 = 0 := not_ne_iff.mp (fun h => hVY ⟨q, hq, h⟩)
  have hzero : q = 0 := Prod.ext hq₁ hq₂
  rw [hzero]
  exact U.zero_mem

def embedExtension (p : M K) : E K := ((p.1, 0), (p.2, 0))

def extensionInclusion : M K →ₗ[A K] E K where
  toFun := embedExtension K
  map_add' p q := by
    exact Prod.ext (Prod.ext rfl (by change (0 : K) = 0 + 0; simp))
      (Prod.ext rfl (by change (0 : K) = 0 + 0; simp))
  map_smul' a p := by
    change embedExtension K (a • p) = a • embedExtension K p
    rw [← elem_eta a, smul_M_elem, smul_E_elem]
    simp [embedExtension] <;> rfl

def extensionProjection : E K →ₗ[A K] M K where
  toFun p := (p.1.2, p.2.2)
  map_add' _ _ := rfl
  map_smul' a p := by
    rw [← elem_eta a]
    simp [smul_E_elem]

theorem extensionInclusion_injective : Function.Injective (extensionInclusion K) := by
  intro p q h
  exact Prod.ext (congrArg (fun z : E K => z.1.1) h) (congrArg (fun z : E K => z.2.1) h)

theorem extensionProjection_surjective : Function.Surjective (extensionProjection K) := by
  intro p
  exact ⟨((0, p.1), (0, p.2)), rfl⟩

theorem extension_exact : LinearMap.range (extensionInclusion K) = LinearMap.ker (extensionProjection K) := by
  ext p
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨q, rfl⟩
    rfl
  · intro h
    refine ⟨(p.1.1, p.2.1), ?_⟩
    exact Prod.ext (Prod.ext rfl (congrArg Prod.fst h).symm) (Prod.ext rfl (congrArg Prod.snd h).symm)

theorem extension_nonsplit : ¬ ∃ s : M K →ₗ[A K] E K,
    (extensionProjection K).comp s = LinearMap.id := by
  rintro ⟨s, hs⟩
  let p : M K := (0, 1)
  let c : A K := elem K 0 0 0 1
  have hproj : (extensionProjection K) (s p) = p := LinearMap.congr_fun hs p
  have hsecond : (s p).2.2 = 1 := congrArg Prod.snd hproj
  have hkill : c • p = 0 := by simp [p, c]
  have hkill' : c • s p = 0 := by rw [← s.map_smul, hkill, map_zero]
  have h := congrArg (fun z : E K => z.1.1) hkill'
  change (c • s p).1.1 = (0 : K) at h
  simp [c, smul_E_elem, hsecond] at h

theorem has_nonsplit_extension : HasNonsplitSelfExtension (ModuleCat.of (A K) (M K)) :=
  ⟨ModuleCat.of (A K) (E K), extensionInclusion K, extensionProjection K,
    extensionInclusion_injective K, extensionProjection_surjective K, extension_exact K,
    extension_nonsplit K⟩

end OMA.MO338133

namespace OMA.MO338133

open CategoryTheory

universe u

variable (K : Type u) [Field K]

def diag₁Hom : A K →+* K where
  toFun := diag₁ K
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def Q := K

instance : AddCommGroup (Q K) := inferInstanceAs (AddCommGroup K)
instance : Module K (Q K) := inferInstanceAs (Module K K)
instance : Module (A K) (Q K) := Module.compHom _ (diag₁Hom K)

def qCoord (x : Q K) : K := x

@[simp] theorem smul_Q_elem (a d b c : K) (x : Q K) :
    (show K from elem K a d b c • x) = a * (show K from x) := rfl

def regularToQ : A K →ₗ[A K] Q K where
  toFun := diag₁ K
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def qToRegular : Q K →ₗ[A K] A K where
  toFun x := elem K (qCoord K x) 0 0 0
  map_add' x y := by
    change elem K (qCoord K x + qCoord K y) 0 0 0 =
      elem K (qCoord K x) 0 0 0 + elem K (qCoord K y) 0 0 0
    rw [elem_add, zero_add]
  map_smul' a x := by
    rw [← elem_eta a]
    change elem K (diag₁ K a * qCoord K x) 0 0 0 = elem K _ _ _ _ * elem K (qCoord K x) 0 0 0
    simp

def regularToP : A K →ₗ[A K] P K where
  toFun a := ((arrow₁ K a, arrow₂ K a), diag₂ K a)
  map_add' _ _ := rfl
  map_smul' a b := by
    rw [← elem_eta a, ← elem_eta b]
    change ((arrow₁ K (_ * _), arrow₂ K (_ * _)), diag₂ K (_ * _)) = _
    simp [smul_P_elem, mul_comm]

def pToRegular : P K →ₗ[A K] A K where
  toFun p := elem K 0 p.2 p.1.1 p.1.2
  map_add' p q := by
    change elem K 0 (p.2 + q.2) (p.1.1 + q.1.1) (p.1.2 + q.1.2) =
      elem K 0 p.2 p.1.1 p.1.2 + elem K 0 q.2 q.1.1 q.1.2
    rw [elem_add, zero_add]
  map_smul' a p := by
    rw [← elem_eta a]
    change elem K 0 (elem K _ _ _ _ • p).2 (elem K _ _ _ _ • p).1.1 (elem K _ _ _ _ • p).1.2 =
      elem K _ _ _ _ * elem K 0 p.2 p.1.1 p.1.2
    simp [smul_P_elem, mul_comm]

instance : Module.Projective (A K) (Q K) :=
  Module.Projective.of_split (qToRegular K) (regularToQ K) (LinearMap.ext fun _ => rfl)

instance : Module.Projective (A K) (P K) :=
  Module.Projective.of_split (pToRegular K) (regularToP K) (LinearMap.ext fun _ => rfl)

def resolutionInclusion : Q K →ₗ[A K] P K where
  toFun x := ((0, qCoord K x), 0)
  map_add' x y := by
    change (((0, qCoord K x + qCoord K y), 0) : P K) =
      ((0, qCoord K x), 0) + ((0, qCoord K y), 0)
    simp
  map_smul' a p := by
    rw [← elem_eta a]
    change (((0, diag₁ K a * qCoord K p), 0) : P K) = elem K _ _ _ _ • ((0, qCoord K p), 0)
    simp [smul_P_elem]

def resolutionProjection : P K →ₗ[A K] M K where
  toFun p := (p.1.1, p.2)
  map_add' _ _ := rfl
  map_smul' a p := by
    rw [← elem_eta a]
    simp [smul_P_elem]

theorem resolution_exact : LinearMap.range (resolutionInclusion K) = LinearMap.ker (resolutionProjection K) := by
  ext p
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨q, rfl⟩
    rfl
  · intro h
    refine ⟨p.1.2, ?_⟩
    exact Prod.ext (Prod.ext (congrArg Prod.fst h).symm rfl) (congrArg Prod.snd h).symm

def resolution : ShortComplex (ModuleCat.{u} (A K)) :=
  ShortComplex.mk (ModuleCat.ofHom (resolutionInclusion K)) (ModuleCat.ofHom (resolutionProjection K))
    (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

theorem resolution_shortExact : (resolution K).ShortExact := by
  apply ShortComplex.ShortExact.mk'
  · exact (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr (resolution_exact K)
  · apply (ModuleCat.mono_iff_injective _).mpr
    intro p q h
    exact congrArg (fun a : P K => a.1.2) h
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro p
    exact ⟨((p.1, 0), p.2), rfl⟩

theorem projective_dimension : projectiveDimension (ModuleCat.of (A K) (M K)) = 1 := by
  let W := ModuleCat.of (A K) (M K)
  have hQ : HasProjectiveDimensionLT (resolution K).X₁ 1 := by
    change HasProjectiveDimensionLT (ModuleCat.of (A K) (Q K)) 1
    infer_instance
  have hP : Projective (resolution K).X₂ := by
    change Projective (ModuleCat.of (A K) (P K))
    infer_instance
  have hdim : HasProjectiveDimensionLE W 1 :=
    ((resolution_shortExact K).hasProjectiveDimensionLT_X₃_iff 0 hP).mpr hQ
  have hnon : ¬ HasProjectiveDimensionLT W 1 := by
    intro hp
    letI : Projective W := projective_iff_hasProjectiveDimensionLT_one.mpr hp
    let g : ModuleCat.of (A K) (E K) ⟶ W := ModuleCat.ofHom (extensionProjection K)
    letI : Epi g := (ModuleCat.epi_iff_surjective g).mpr (extensionProjection_surjective K)
    exact extension_nonsplit K ⟨(Projective.factorThru (𝟙 W) g).hom,
      ModuleCat.hom_ext_iff.mp (Projective.factorThru_comp (𝟙 W) g)⟩
  exact le_antisymm ((projectiveDimension_le_iff W 1).mpr hdim) ((projectiveDimension_ge_iff W 1).mpr hnon)

end OMA.MO338133

theorem OMA.solution : type_of% @OMA.S_mo_338133.main := by
  intro K _
  refine ⟨OMA.MO338133.A K, inferInstance, inferInstance,
    ModuleCat.of (OMA.MO338133.A K) (OMA.MO338133.M K), inferInstance,
    inferInstance, inferInstance, OMA.MO338133.rank_algebra K, ?_,
    OMA.MO338133.uniserial K, OMA.MO338133.has_nonsplit_extension K, OMA.MO338133.projective_dimension K⟩
  change Module.finrank K (K × K) = 2
  simp
