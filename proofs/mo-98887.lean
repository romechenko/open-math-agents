import OMAStatements.S_mo_98887

/-!
The grid estimate compares the two costs on the same coupling in L² of time and
sampled paths. Regular conditional laws lift grid couplings to the path space.
For the affine formula, the same driving path attains the lower bound from the
reverse triangle inequality on the centered marginals.
-/

namespace WassersteinGrid

noncomputable section


abbrev Path := C(ℝ, ℝ)

local instance : MeasurableSpace Path := borel Path
local instance : BorelSpace Path := ⟨rfl⟩

section

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal

instance : StandardBorelSpace Path := by
  have : IsCompletelyMetrizableSpace Path :=
    IsCompletelyMetrizableSpace.of_completeSpace_metrizable
  infer_instance

section Lifting

variable {X Y A B : Type*}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
  [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace A] [StandardBorelSpace B]

private lemma comap_comp_eq {U V Z : Type*}
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace Z]
    (κ : Kernel V Z) (π : Measure U) {f : U → V} (hf : Measurable f) :
    κ.comap f hf ∘ₘ π = κ ∘ₘ (π.map f) := by
  rw [← Kernel.comp_deterministic_eq_comap κ hf, ← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map]

theorem lift_coupling (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → A} {g : Y → B} (hf : Measurable f) (hg : Measurable g)
    (π : Measure (A × B)) [IsProbabilityMeasure π]
    (hπ₁ : π.map Prod.fst = μ.map f) (hπ₂ : π.map Prod.snd = ν.map g) :
    ∃ γ : Measure (X × Y), IsProbabilityMeasure γ ∧
      γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧ γ.map (Prod.map f g) = π := by
  let κ := condDistrib id f μ
  let η := condDistrib id g ν
  let κ₁ : Kernel (A × B) X := κ.comap Prod.fst measurable_fst
  let η₂ : Kernel (A × B) Y := η.comap Prod.snd measurable_snd
  have : IsMarkovKernel κ := inferInstanceAs (IsMarkovKernel (condDistrib id f μ))
  have : IsMarkovKernel η := inferInstanceAs (IsMarkovKernel (condDistrib id g ν))
  have : IsMarkovKernel κ₁ := inferInstanceAs (IsMarkovKernel (κ.comap Prod.fst measurable_fst))
  have : IsMarkovKernel η₂ := inferInstanceAs (IsMarkovKernel (η.comap Prod.snd measurable_snd))
  refine ⟨(κ₁ ×ₖ η₂) ∘ₘ π, inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_comp _ _ measurable_fst]
    rw [← Kernel.fst_eq]
    rw [Kernel.fst_prod]
    dsimp only [κ₁]
    rw [comap_comp_eq, hπ₁]
    simpa [κ] using condDistrib_comp_map hf.aemeasurable (aemeasurable_id (μ := μ))
  · rw [Measure.map_comp _ _ measurable_snd]
    rw [← Kernel.snd_eq]
    rw [Kernel.snd_prod]
    dsimp only [η₂]
    rw [comap_comp_eq, hπ₂]
    simpa [η] using condDistrib_comp_map hg.aemeasurable (aemeasurable_id (μ := ν))
  · have hκ' : κ.map f =ᵐ[μ.map f] Kernel.id := by
      filter_upwards [condDistrib_comp f (aemeasurable_id (μ := μ)) hf,
        condDistrib_self (μ := μ) f] with a ha ha'
      exact ha.symm.trans ha'
    have hη' : η.map g =ᵐ[ν.map g] Kernel.id := by
      filter_upwards [condDistrib_comp g (aemeasurable_id (μ := ν)) hg,
        condDistrib_self (μ := ν) g] with b hb hb'
      exact hb.symm.trans hb'
    rw [← hπ₁] at hκ'
    rw [← hπ₂] at hη'
    have hκ'' : ∀ᵐ z ∂π, (κ.map f) z.1 = Kernel.id z.1 :=
      ae_of_ae_map measurable_fst.aemeasurable hκ'
    have hη'' : ∀ᵐ z ∂π, (η.map g) z.2 = Kernel.id z.2 :=
      ae_of_ae_map measurable_snd.aemeasurable hη'
    rw [Measure.map_comp _ _ (hf.prodMap hg), ← Kernel.map_prod_map _ _ hf hg]
    have heq : ((κ₁.map f) ×ₖ (η₂.map g)) =ᵐ[π] Kernel.id := by
      filter_upwards [hκ'', hη''] with z hz hw
      rw [Kernel.prod_apply, Kernel.map_apply _ hf, Kernel.map_apply _ hg]
      simp only [κ₁, η₂, Kernel.comap_apply]
      rw [← Kernel.map_apply _ hf, ← Kernel.map_apply _ hg, hz, hw]
      simp [Kernel.id_apply, Measure.dirac_prod_dirac]
    rw [Measure.comp_congr heq, Measure.id_comp]

end Lifting

end

section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

open OMA.S_mo_98887 (transport)

def rms {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : ℝ :=
  Real.sqrt (∫ x, f x ^ 2 ∂μ)

theorem rms_eq_norm {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : MemLp f 2 μ) : rms μ f = ‖hf.toLp f‖ := by
  have h := real_inner_self_eq_norm_sq (hf.toLp f)
  rw [L2.inner_def] at h
  have hs : (∫ x, f x ^ 2 ∂μ) = ∫ x, ⟪hf.toLp f x, hf.toLp f x⟫_ℝ ∂μ := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    simp [hx, pow_two]
  rw [rms, hs, h, Real.sqrt_sq (norm_nonneg _)]

theorem abs_rms_sub_rms_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |rms μ f - rms μ g| ≤ rms μ (f - g) := by
  rw [rms_eq_norm hf, rms_eq_norm hg, rms_eq_norm (hf.sub hg), MemLp.toLp_sub]
  exact abs_norm_sub_norm_le _ _

theorem rms_add_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    rms μ (f + g) ≤ rms μ f + rms μ g := by
  rw [rms_eq_norm (hf.add hg), rms_eq_norm hf, rms_eq_norm hg, MemLp.toLp_add]
  exact norm_add_le _ _

theorem integrable_prod_of_bound {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite ν]
    {F : A × B → ℝ} (hF : Measurable F) {G : A → ℝ} (hG : Integrable G μ)
    (h : ∀ᵐ t ∂μ, Integrable (fun z ↦ F (t, z)) ν ∧
      (∫ z, ‖F (t, z)‖ ∂ν) ≤ G t) :
    Integrable F (μ.prod ν) := by
  apply (integrable_prod_iff hF.aestronglyMeasurable).2
  refine ⟨h.mono fun _ ht ↦ ht.1, hG.mono' hF.aestronglyMeasurable.norm.integral_prod_right' ?_⟩
  filter_upwards [h] with t ht
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact ht.2

def admissible {X : Type*} [MeasurableSpace X] (μ ν : Measure X) (c : X × X → ℝ)
    (γ : Measure (X × X)) : Prop :=
  IsProbabilityMeasure γ ∧ γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧ Integrable c γ

theorem sqCost_nonneg {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {c : X × X → ℝ}
    (hc : ∀ z, 0 ≤ c z) :
    BddBelow {x : ℝ | ∃ γ : Measure (X × X), IsProbabilityMeasure γ ∧
        γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧ Integrable c γ ∧ x = ∫ z, c z ∂γ} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨γ, _, _, _, _, rfl⟩
  exact integral_nonneg hc

theorem transport_le {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {c : X × X → ℝ}
    (hc : ∀ z, 0 ≤ c z) {γ : Measure (X × X)} (hγ : admissible μ ν c γ) :
    transport μ ν c ≤ Real.sqrt (∫ z, c z ∂γ) := by
  change Real.sqrt (sInf {x : ℝ | ∃ γ : Measure (X × X), IsProbabilityMeasure γ ∧
        γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧ Integrable c γ ∧ x = ∫ z, c z ∂γ}) ≤ _
  exact Real.sqrt_le_sqrt (csInf_le (sqCost_nonneg hc) ⟨γ, hγ.1, hγ.2.1, hγ.2.2.1, hγ.2.2.2, rfl⟩)

theorem le_transport {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {c : X × X → ℝ}
    (hne : ∃ γ, admissible μ ν c γ) {a : ℝ}
    (h : ∀ γ, admissible μ ν c γ → a ≤ Real.sqrt (∫ z, c z ∂γ)) :
    a ≤ transport μ ν c := by
  by_cases ha : a ≤ 0
  · exact ha.trans (Real.sqrt_nonneg _)
  change a ≤ Real.sqrt (sInf {x : ℝ | ∃ γ : Measure (X × X), IsProbabilityMeasure γ ∧
        γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧ Integrable c γ ∧ x = ∫ z, c z ∂γ})
  apply Real.le_sqrt_of_sq_le
  refine le_csInf ?_ ?_
  · obtain ⟨γ, hγ⟩ := hne
    exact ⟨_, γ, hγ.1, hγ.2.1, hγ.2.2.1, hγ.2.2.2, rfl⟩
  rintro _ ⟨γ, hprob, hfst, hsnd, hint, rfl⟩
  have hle := h γ ⟨hprob, hfst, hsnd, hint⟩
  have hnn : 0 ≤ ∫ z, c z ∂γ := (Real.sqrt_pos.mp ((lt_of_not_ge ha).trans_le hle)).le
  exact (Real.le_sqrt (le_of_lt (lt_of_not_ge ha)) hnn).1 hle

end

section

open MeasureTheory Set
open scoped ENNReal

open OMA.S_mo_98887 (pathCost IncrementBound constantLaw)

def timeVolume (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)

instance (T : ℝ) : IsFiniteMeasure (timeVolume T) :=
  isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioc])

theorem measurable_evalAt (t : ℝ) : Measurable (fun f : Path ↦ f t) :=
  (continuous_eval_const t).measurable

theorem measurable_evalPair : Measurable (fun z : ℝ × Path ↦ z.2 z.1) :=
  (continuous_eval.comp (continuous_snd.prodMk continuous_fst)).measurable

theorem continuous_affine (x b σ : ℝ) :
    Continuous (fun f : Path ↦ (⟨fun t ↦ x + b * t + σ * f t, by fun_prop⟩ : Path)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ((continuous_const.add (continuous_const.mul continuous_snd)).add
    (continuous_const.mul continuous_eval))

def UniformMoments (T M : ℝ) (μ : Measure Path) : Prop :=
  ∀ t ∈ Icc 0 T, Integrable (fun f : Path ↦ (f t) ^ 2) μ ∧
    (∫ f : Path, (f t) ^ 2 ∂μ) ≤ M

theorem squares_of_sub {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ z, (f z - g z) ^ 2 ∂μ) ≤ 2 * (∫ z, f z ^ 2 ∂μ) + 2 * (∫ z, g z ^ 2 ∂μ) := by
  have h := integral_mono (hf.sub hg).integrable_sq
    ((hf.integrable_sq.const_mul 2).add (hg.integrable_sq.const_mul 2))
    (show ∀ z, (f z - g z) ^ 2 ≤ 2 * f z ^ 2 + 2 * g z ^ 2 from fun z ↦ by
      nlinarith [sq_nonneg (f z + g z)])
  simpa only [Pi.sub_apply, Pi.add_apply, integral_add
    (hf.integrable_sq.const_mul 2) (hg.integrable_sq.const_mul 2), integral_const_mul] using h

theorem uniformMoments_of_increment {T C : ℝ} {μ : Measure Path}
    (hC : 0 ≤ C) (h : IncrementBound T C μ) :
    UniformMoments T (2 * C * T + 2 * ∫ f : Path, (f 0) ^ 2 ∂μ) μ := by
  intro t ht
  have ha := h.2 t ht 0 ⟨le_rfl, ht.1.trans ht.2⟩
  have hd : MemLp (fun f : Path ↦ f t - f 0) 2 μ :=
    (memLp_two_iff_integrable_sq
      (((measurable_evalAt t).sub (measurable_evalAt 0)).aestronglyMeasurable)).2 ha.1
  have hz : MemLp (fun f : Path ↦ f 0) 2 μ :=
    (memLp_two_iff_integrable_sq (measurable_evalAt 0).aestronglyMeasurable).2 h.1
  have hneg : MemLp (fun f : Path ↦ -(f 0)) 2 μ := hz.neg
  have hn : (fun f : Path ↦ f t) = (fun f : Path ↦ (f t - f 0) - -(f 0)) := by
    funext f
    ring
  constructor
  · have he : MemLp (fun f : Path ↦ f t) 2 μ := hn.symm ▸ (hd.sub hneg)
    exact he.integrable_sq
  · calc
      _ = ∫ f : Path, ((f t - f 0) - -(f 0)) ^ 2 ∂μ :=
        congrArg (fun g : Path → ℝ ↦ ∫ f, g f ^ 2 ∂μ) hn
      _ ≤ 2 * (∫ f : Path, (f t - f 0) ^ 2 ∂μ) + 2 * (∫ f : Path, (-(f 0)) ^ 2 ∂μ) :=
        squares_of_sub hd hneg
      _ ≤ _ := by
        simp only [neg_sq]
        rw [sub_zero, abs_of_nonneg ht.1] at ha
        linarith only [ha.2, mul_le_mul_of_nonneg_left ht.2 hC]

theorem path_energy {T : ℝ} {γ : Measure (Path × Path)} [IsProbabilityMeasure γ]
    {M N : ℝ} (hM : UniformMoments T M (γ.map Prod.fst))
    (hN : UniformMoments T N (γ.map Prod.snd)) :
    Integrable (fun z : ℝ × (Path × Path) ↦ (z.2.1 z.1 - z.2.2 z.1) ^ 2)
      ((timeVolume T).prod γ) := by
  have h₁ : Measurable (fun z : ℝ × (Path × Path) ↦ z.2.1 z.1) :=
    measurable_evalPair.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h₂ : Measurable (fun z : ℝ × (Path × Path) ↦ z.2.2 z.1) :=
    measurable_evalPair.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  apply integrable_prod_of_bound ((h₁.sub h₂).pow_const 2)
    (integrable_const (2 * M + 2 * N))
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T))]
    with t ht
  have htc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
  have hf := hM t htc
  have hg := hN t htc
  have hmf : MemLp (fun z : Path × Path ↦ z.1 t) 2 γ :=
    MemLp.comp_of_map ((memLp_two_iff_integrable_sq
      (measurable_evalAt t).aestronglyMeasurable).2 hf.1) measurable_fst.aemeasurable
  have hmg : MemLp (fun z : Path × Path ↦ z.2 t) 2 γ :=
    MemLp.comp_of_map ((memLp_two_iff_integrable_sq
      (measurable_evalAt t).aestronglyMeasurable).2 hg.1) measurable_snd.aemeasurable
  refine ⟨(hmf.sub hmg).integrable_sq, ?_⟩
  simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply (squares_of_sub hmf hmg).trans
  rw [← integral_map measurable_fst.aemeasurable ((measurable_evalAt t).pow_const 2).aestronglyMeasurable,
    ← integral_map measurable_snd.aemeasurable ((measurable_evalAt t).pow_const 2).aestronglyMeasurable]
  linarith only [hf.2, hg.2]

theorem pathCost_nonneg {T : ℝ} (hT : 0 ≤ T) (z : Path × Path) :
    0 ≤ pathCost T z := by
  rw [pathCost, intervalIntegral.integral_of_le hT]
  exact integral_nonneg fun _ ↦ sq_nonneg _

theorem pathCost_integrable {T : ℝ} (hT : 0 ≤ T) {γ : Measure (Path × Path)} [SFinite γ]
    (h : Integrable (fun z : ℝ × (Path × Path) ↦ (z.2.1 z.1 - z.2.2 z.1) ^ 2)
      ((timeVolume T).prod γ)) :
    Integrable (pathCost T) γ := by
  change Integrable (fun z : Path × Path ↦ ∫ t in (0 : ℝ)..T, (z.1 t - z.2 t) ^ 2) γ
  simp only [intervalIntegral.integral_of_le hT]
  exact h.swap.integral_prod_left

theorem pathCost_integral {T : ℝ} (hT : 0 ≤ T) {γ : Measure (Path × Path)} [SFinite γ]
    (h : Integrable (fun z : ℝ × (Path × Path) ↦ (z.2.1 z.1 - z.2.2 z.1) ^ 2)
      ((timeVolume T).prod γ)) :
    (∫ z, pathCost T z ∂γ) =
      ∫ t, (∫ z : Path × Path, (z.1 t - z.2 t) ^ 2 ∂γ) ∂timeVolume T := by
  calc
    _ = ∫ z, (z.2.1 z.1 - z.2.2 z.1) ^ 2 ∂(timeVolume T).prod γ := by
      rw [integral_prod_symm _ h]
      simp [pathCost, intervalIntegral.integral_of_le hT, timeVolume]
    _ = _ := integral_prod _ h

end

section

open MeasureTheory Set
open scoped ENNReal

open OMA.S_mo_98887 (gridLaw gridCost IncrementBound)

def gridTime (T : ℝ) (n i : ℕ) : ℝ := i * T / n

def cell (T : ℝ) (n : ℕ) (i : Fin n) : Set ℝ :=
  Ioc (gridTime T n i.val) (gridTime T n (i.val + 1))

theorem gridTime_monotone {T : ℝ} (hT : 0 ≤ T) (n : ℕ) : Monotone (gridTime T n) :=
  fun _ _ hij ↦ div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hT) (Nat.cast_nonneg _)

@[simp] theorem gridTime_zero (T : ℝ) (n : ℕ) : gridTime T n 0 = 0 := by
  simp [gridTime]

theorem gridTime_end (T : ℝ) {n : ℕ} (hn : 0 < n) : gridTime T n n = T := by
  exact mul_div_cancel_left₀ T (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0)

theorem gridTime_width (T : ℝ) (n i : ℕ) :
    gridTime T n (i + 1) - gridTime T n i = T / n := by
  simp only [gridTime, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_div, add_sub_cancel_left]

theorem gridTime_mem {T : ℝ} (hT : 0 ≤ T) {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i ≤ n) :
    gridTime T n i ∈ Icc 0 T := by
  have hm := gridTime_monotone hT n
  exact ⟨by simpa only [gridTime_zero] using hm (Nat.zero_le i),
    by simpa only [gridTime_end T hn] using hm hi⟩

theorem cell_subset {T : ℝ} (hT : 0 ≤ T) {n : ℕ} (i : Fin n) :
    cell T n i ⊆ Ioc 0 T := by
  have hn := i.pos
  exact Ioc_subset_Ioc
    (gridTime_mem hT hn i.isLt.le).1 (gridTime_mem hT hn i.isLt).2

theorem mem_some_cell {T : ℝ} {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ∃ i : Fin n, t ∈ cell T n i := by
  have hs : t ∈ Ioc (gridTime T n 0) (gridTime T n n) := by
    simpa only [gridTime_zero, gridTime_end T hn] using ht
  obtain ⟨i, hi, hit⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc n (gridTime T n) hs)
  exact ⟨⟨i, Finset.mem_range.mp hi⟩, hit⟩

theorem cell_disjoint {T : ℝ} (hT : 0 ≤ T) {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Disjoint (cell T n i) (cell T n j) := by
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · apply Set.disjoint_left.mpr
    intro t ht ht'
    exact (not_lt_of_ge (ht.2.trans (gridTime_monotone hT n hlt))) ht'.1
  · apply Set.disjoint_left.mpr
    intro t ht ht'
    exact (not_lt_of_ge (ht'.2.trans (gridTime_monotone hT n hlt))) ht.1

def gridEval (T : ℝ) (n : ℕ) (f : Path) (i : Fin n) : ℝ :=
  f (gridTime T n i.val)

theorem measurable_gridEval (T : ℝ) (n : ℕ) : Measurable (gridEval T n) :=
  measurable_pi_lambda _ fun i ↦ measurable_evalAt (gridTime T n i.val)

theorem gridLaw_eq_map (T : ℝ) (n : ℕ) (μ : Measure Path) :
    gridLaw T n μ = μ.map (gridEval T n) := rfl

def gridStep (T : ℝ) (n : ℕ) (p : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i, (cell T n i).indicator (fun _ ↦ p i) t

theorem gridStep_on_cell {T : ℝ} (hT : 0 ≤ T) {n : ℕ} (p : Fin n → ℝ) {i : Fin n}
    {t : ℝ} (ht : t ∈ cell T n i) : gridStep T n p t = p i := by
  unfold gridStep
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem ht _
  · intro j _ hj
    exact indicator_of_notMem ((Set.disjoint_left.mp (cell_disjoint hT hj)) · ht) _
  · simp

theorem measurable_gridStep {X : Type*} [MeasurableSpace X]
    (T : ℝ) (n : ℕ) {p : X → Fin n → ℝ} (hp : Measurable p) :
    Measurable (fun z : ℝ × X ↦ gridStep T n (p z.2) z.1) := by
  classical
  unfold gridStep
  apply Finset.measurable_sum
  intro i _
  have he : (fun z : ℝ × X ↦ (cell T n i).indicator (fun _ ↦ p z.2 i) z.1) =
      (Prod.fst ⁻¹' cell T n i).indicator (fun z : ℝ × X ↦ p z.2 i) := by
    funext z
    simp only [indicator, mem_preimage]
  rw [he]
  exact ((measurable_pi_apply i).comp (hp.comp measurable_snd)).indicator
    (measurable_fst measurableSet_Ioc)

theorem integral_split_grid {T : ℝ} (hT : 0 ≤ T) {n : ℕ} (hn : 0 < n) {g : ℝ → ℝ}
    (hg : Integrable g (timeVolume T)) :
    (∫ t, g t ∂timeVolume T) = ∑ i : Fin n, ∫ t in cell T n i, g t := by
  have hm := gridTime_monotone hT n
  change IntegrableOn g (Ioc 0 T) at hg
  have he : ∀ i < n, IntervalIntegrable g volume (gridTime T n i) (gridTime T n (i + 1)) := by
    intro i hi
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hm (Nat.le_succ i))]
    exact hg.mono_set (cell_subset hT ⟨i, hi⟩)
  have hh := intervalIntegral.sum_integral_adjacent_intervals he
  rw [gridTime_zero, gridTime_end T hn, intervalIntegral.integral_of_le hT] at hh
  change (∫ t in Ioc 0 T, g t) = _
  rw [← hh, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_of_le (hm (Nat.le_succ _))

theorem integral_cell_const {T : ℝ} (hT : 0 ≤ T) {n : ℕ} (i : Fin n) (r : ℝ) :
    (∫ _ in cell T n i, r) = T / n * r := by
  simp [cell, Measure.real, Real.volume_Ioc, gridTime_width,
    ENNReal.toReal_ofReal (div_nonneg hT (Nat.cast_nonneg _)), mul_comm]

theorem integral_cell_elapsed {T : ℝ} (hT : 0 ≤ T) {n : ℕ} (i : Fin n) (C : ℝ) :
    (∫ t in cell T n i, C * (t - gridTime T n i.val)) = C * (T / n) ^ 2 / 2 := by
  rw [cell, ← intervalIntegral.integral_of_le (gridTime_monotone hT n (Nat.le_succ _)),
    intervalIntegral.integral_const_mul]
  have he := intervalIntegral.integral_comp_sub_right (f := id)
    (a := gridTime T n i.val) (b := gridTime T n (i.val + 1)) (gridTime T n i.val)
  simp only [id_eq] at he
  rw [he]
  simp only [sub_self, gridTime_width, integral_id, zero_pow (by norm_num : 2 ≠ 0), sub_zero]
  ring

end

section

open MeasureTheory Set
open scoped ENNReal

open OMA.S_mo_98887 (gridCost IncrementBound)

variable {X : Type*} [MeasurableSpace X] {γ : Measure X} [IsProbabilityMeasure γ]

theorem eval_memLp {T M : ℝ} {p : X → Path} (hp : Measurable p)
    (h : UniformMoments T M (γ.map p)) :
    MemLp (fun z : ℝ × X ↦ p z.2 z.1) 2 ((timeVolume T).prod γ) := by
  have he : Measurable (fun z : ℝ × X ↦ p z.2 z.1) :=
    measurable_evalPair.comp (measurable_fst.prodMk (hp.comp measurable_snd))
  apply (memLp_two_iff_integrable_sq he.aestronglyMeasurable).2
  apply integrable_prod_of_bound (he.pow_const 2) (integrable_const M)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T))]
    with t ht
  obtain ⟨hi, hb⟩ := h t ⟨ht.1.le, ht.2⟩
  have hm := ((measurable_evalAt t).pow_const 2).aestronglyMeasurable (μ := γ.map p)
  refine ⟨hi.comp_aemeasurable hp.aemeasurable, ?_⟩
  simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa [Function.comp_def, integral_map hp.aemeasurable hm] using hb

theorem grid_error {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) {n : ℕ} (hn : 0 < n)
    {p : X → Path} (hp : Measurable p) (h : IncrementBound T C (γ.map p)) :
    let e : ℝ × X → ℝ := fun z ↦ p z.2 z.1 - gridStep T n (gridEval T n (p z.2)) z.1
    MemLp e 2 ((timeVolume T).prod γ) ∧
      rms ((timeVolume T).prod γ) e ≤ Real.sqrt C * T / Real.sqrt (2 * (n : ℝ)) := by
  dsimp only
  let e : ℝ × X → ℝ := fun z ↦ p z.2 z.1 - gridStep T n (gridEval T n (p z.2)) z.1
  change MemLp e 2 ((timeVolume T).prod γ) ∧ rms ((timeVolume T).prod γ) e ≤ _
  have hm : Measurable e :=
    (measurable_evalPair.comp (measurable_fst.prodMk (hp.comp measurable_snd))).sub
      (measurable_gridStep T n ((measurable_gridEval T n).comp hp))
  have hloc : ∀ i : Fin n, ∀ t ∈ cell T n i, Integrable (fun z ↦ e (t, z) ^ 2) γ ∧
      (∫ z, e (t, z) ^ 2 ∂γ) ≤ C * (t - gridTime T n i.val) := by
    intro i t ht
    have hs := gridTime_mem hT hn i.isLt.le
    have ht' := cell_subset hT i ht
    have heq : ∀ z : X, e (t, z) = p z t - p z (gridTime T n i.val) := by
      intro z
      simp only [e, gridStep_on_cell hT _ ht, gridEval]
    obtain ⟨hi, hb⟩ := h.2 t ⟨ht'.1.le, ht'.2⟩ (gridTime T n i.val) hs
    have hae := (((measurable_evalAt t).sub
      (measurable_evalAt (gridTime T n i.val))).pow_const 2).aestronglyMeasurable (μ := γ.map p)
    simp_rw [heq]
    refine ⟨hi.comp_aemeasurable hp.aemeasurable, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)] at hb
    have he : (∫ f : Path, (f t - f (gridTime T n i.val)) ^ 2 ∂γ.map p) =
        ∫ z, (p z t - p z (gridTime T n i.val)) ^ 2 ∂γ := by
      simpa only [Pi.sub_apply, Function.comp_apply] using integral_map hp.aemeasurable hae
    rwa [← he]
  have hi : Integrable (fun z ↦ e z ^ 2) ((timeVolume T).prod γ) := by
    apply integrable_prod_of_bound (hm.pow_const 2) (integrable_const (C * T))
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T))]
      with t ht
    obtain ⟨i, hi⟩ := mem_some_cell hn ht
    obtain ⟨hit, hb⟩ := hloc i t hi
    refine ⟨hit, ?_⟩
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb.trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (gridTime_mem hT hn i.isLt.le).1 |>.trans ht.2) hC)
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi, ?_⟩
  have hbound : (∫ z, e z ^ 2 ∂(timeVolume T).prod γ) ≤ C * T ^ 2 / (2 * (n : ℝ)) := by
    rw [integral_prod _ hi, integral_split_grid hT hn hi.integral_prod_left]
    calc
      _ ≤ ∑ i : Fin n, C * (T / n) ^ 2 / 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← integral_cell_elapsed hT i]
        have hg : IntegrableOn (fun t ↦ C * (t - gridTime T n i.val)) (cell T n i) := by
          have hc : Continuous (fun t ↦ C * (t - gridTime T n i.val)) := by fun_prop
          exact hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        have hi' : IntegrableOn (fun t ↦ ∫ z, e (t, z) ^ 2 ∂γ) (Ioc 0 T) :=
          hi.integral_prod_left
        exact setIntegral_mono_on (hi'.mono_set (cell_subset hT i)) hg
          measurableSet_Ioc fun t ht ↦ (hloc i t ht).2
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
  calc
    rms ((timeVolume T).prod γ) e ≤ Real.sqrt (C * T ^ 2 / (2 * (n : ℝ))) :=
      Real.sqrt_le_sqrt hbound
    _ = _ := by rw [Real.sqrt_div (mul_nonneg hC (sq_nonneg T)),
      Real.sqrt_mul hC, Real.sqrt_sq hT]

theorem rms_sub_le {A : Type*} [MeasurableSpace A] {μ : Measure A} {a b : A → ℝ}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    rms μ (a - b) ≤ rms μ a + rms μ b := by
  rw [rms_eq_norm (ha.sub hb), rms_eq_norm ha, rms_eq_norm hb, MemLp.toLp_sub]
  exact norm_sub_le _ _

theorem grid_integral {T : ℝ} (hT : 0 ≤ T) {n : ℕ} (hn : 0 < n)
    {p q : X → Fin n → ℝ}
    (h : Integrable (fun z : ℝ × X ↦ (gridStep T n (p z.2) z.1 -
      gridStep T n (q z.2) z.1) ^ 2) ((timeVolume T).prod γ)) :
    Integrable (fun z ↦ gridCost T n (p z, q z)) γ ∧
      (∫ z, gridCost T n (p z, q z) ∂γ) =
        ∫ z : ℝ × X, (gridStep T n (p z.2) z.1 - gridStep T n (q z.2) z.1) ^ 2
          ∂(timeVolume T).prod γ := by
  have hpt : (fun z ↦ ∫ t, (gridStep T n (p z) t - gridStep T n (q z) t) ^ 2
      ∂timeVolume T) =ᵐ[γ] (fun z ↦ gridCost T n (p z, q z)) := by
    filter_upwards [h.prod_left_ae] with z hz
    rw [integral_split_grid hT hn hz, gridCost, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = ∫ _ in cell T n i, (p z i - q z i) ^ 2 := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        change (gridStep T n (p z) t - gridStep T n (q z) t) ^ 2 = (p z i - q z i) ^ 2
        rw [gridStep_on_cell hT _ ht, gridStep_on_cell hT _ ht]
      _ = _ := integral_cell_const hT i _
  exact ⟨h.swap.integral_prod_left.congr hpt,
    (integral_congr_ae hpt.symm).trans (integral_prod_symm _ h).symm⟩

end

section

open MeasureTheory Set
open scoped ENNReal

open OMA.S_mo_98887 (transport pathCost gridLaw gridCost IncrementBound)

theorem gridCost_nonneg {T : ℝ} (hT : 0 ≤ T) {n : ℕ}
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : 0 ≤ gridCost T n z :=
  mul_nonneg (div_nonneg hT (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem measurable_gridCost (T : ℝ) (n : ℕ) : Measurable (gridCost T n) := by
  unfold gridCost
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)
  exact (((measurable_pi_apply i).comp measurable_fst).sub
    ((measurable_pi_apply i).comp measurable_snd)).pow_const 2

set_option maxHeartbeats 1200000 in
theorem coupled_costs {T C D : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (hD : 0 ≤ D)
    {n : ℕ} (hn : 0 < n) {γ : Measure (Path × Path)} [IsProbabilityMeasure γ]
    (hμ : IncrementBound T C (γ.map Prod.fst)) (hν : IncrementBound T D (γ.map Prod.snd)) :
    let ρ := γ.map (Prod.map (gridEval T n) (gridEval T n))
    Integrable (pathCost T) γ ∧ Integrable (gridCost T n) ρ ∧
      |Real.sqrt (∫ z, pathCost T z ∂γ) - Real.sqrt (∫ z, gridCost T n z ∂ρ)| ≤
        (Real.sqrt C + Real.sqrt D) * T / Real.sqrt (2 * (n : ℝ)) := by
  dsimp only
  let A : ℝ × (Path × Path) → ℝ := fun z ↦ z.2.1 z.1
  let B : ℝ × (Path × Path) → ℝ := fun z ↦ z.2.2 z.1
  let a : ℝ × (Path × Path) → ℝ := fun z ↦ gridStep T n (gridEval T n z.2.1) z.1
  let b : ℝ × (Path × Path) → ℝ := fun z ↦ gridStep T n (gridEval T n z.2.2) z.1
  let m := (timeVolume T).prod γ
  have hA : MemLp A 2 m := eval_memLp measurable_fst (uniformMoments_of_increment hC hμ)
  have hB : MemLp B 2 m := eval_memLp measurable_snd (uniformMoments_of_increment hD hν)
  obtain ⟨he, he'⟩ := grid_error hT hC hn measurable_fst hμ
  obtain ⟨hf, hf'⟩ := grid_error hT hD hn measurable_snd hν
  change MemLp (A - a) 2 m at he
  change MemLp (B - b) 2 m at hf
  change rms m (A - a) ≤ _ at he'
  change rms m (B - b) ≤ _ at hf'
  have haux {f g : ℝ × (Path × Path) → ℝ} : f - (f - g) = g := by
    funext z
    simp
  have ha : MemLp a 2 m :=
    Eq.mp (congrArg (fun f ↦ MemLp f 2 m) (haux (f := A) (g := a))) (hA.sub he)
  have hb : MemLp b 2 m :=
    Eq.mp (congrArg (fun f ↦ MemLp f 2 m) (haux (f := B) (g := b))) (hB.sub hf)
  have hpath : Integrable (fun z : ℝ × (Path × Path) ↦ (z.2.1 z.1 - z.2.2 z.1) ^ 2) m :=
    (hA.sub hB).integrable_sq
  let P := gridEval T n
  let Q := Prod.map P P
  have hQ : Measurable Q := (measurable_gridEval T n).prodMap (measurable_gridEval T n)
  have hgrid : Integrable (fun z : ℝ × (Path × Path) ↦ (a z - b z) ^ 2) m :=
    (ha.sub hb).integrable_sq
  have hgrid' : Integrable (fun z : ℝ × (Path × Path) ↦
      (gridStep T n (P z.2.1) z.1 - gridStep T n (P z.2.2) z.1) ^ 2)
        ((timeVolume T).prod γ) := hgrid
  obtain ⟨hg, hg'⟩ := grid_integral (γ := γ) hT hn
    (p := fun z : Path × Path ↦ P z.1) (q := fun z : Path × Path ↦ P z.2) hgrid'
  have hgm : AEStronglyMeasurable (gridCost T n) (γ.map Q) :=
    (measurable_gridCost T n).aestronglyMeasurable
  have hmap : Integrable (gridCost T n) (γ.map Q) :=
    (integrable_map_measure hgm hQ.aemeasurable).2 hg
  refine ⟨pathCost_integrable hT hpath, hmap, ?_⟩
  have hgridEq : (∫ z, gridCost T n z ∂γ.map Q) = ∫ z, (a z - b z) ^ 2 ∂m :=
    (integral_map hQ.aemeasurable hgm).trans hg'
  have hpathEq : (∫ z, pathCost T z ∂γ) = ∫ z, (A z - B z) ^ 2 ∂m :=
    (pathCost_integral hT hpath).trans (integral_prod _ hpath).symm
  change |Real.sqrt (∫ z, pathCost T z ∂γ) - Real.sqrt (∫ z, gridCost T n z ∂γ.map Q)| ≤ _
  rw [hpathEq, hgridEq]
  change |rms m (A - B) - rms m (a - b)| ≤ _
  have hr := abs_rms_sub_rms_le (hA.sub hB) (ha.sub hb)
  have heq : (A - B) - (a - b) = (A - a) - (B - b) := by
    funext z
    simp only [Pi.sub_apply]
    ring
  rw [heq] at hr
  exact (hr.trans ((rms_sub_le he hf).trans (add_le_add he' hf'))).trans_eq (by ring)

theorem grid_transport {T C D : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (hD : 0 ≤ D)
    {μ ν : Measure Path} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IncrementBound T C μ) (hν : IncrementBound T D ν) {n : ℕ} (hn : 0 < n) :
    |transport μ ν (pathCost T) -
      transport (gridLaw T n μ) (gridLaw T n ν) (gridCost T n)| ≤
        (Real.sqrt C + Real.sqrt D) * T / Real.sqrt (2 * (n : ℝ)) := by
  let P := gridEval T n
  let Q := Prod.map P P
  let ε := (Real.sqrt C + Real.sqrt D) * T / Real.sqrt (2 * (n : ℝ))
  have hP : Measurable P := measurable_gridEval T n
  have hQ : Measurable Q := hP.prodMap hP
  have hpush : ∀ (γ : Measure (Path × Path)) [IsProbabilityMeasure γ],
      γ.map Prod.fst = μ → γ.map Prod.snd = ν →
      admissible μ ν (pathCost T) γ ∧
        admissible (μ.map P) (ν.map P) (gridCost T n) (γ.map Q) ∧
        |Real.sqrt (∫ z, pathCost T z ∂γ) -
          Real.sqrt (∫ z, gridCost T n z ∂γ.map Q)| ≤ ε := by
    intro γ hprob h₁ h₂
    obtain ⟨hp, hq, he⟩ := coupled_costs hT.le hC hD hn (h₁.symm ▸ hμ) (h₂.symm ▸ hν)
    have hg₁ : (γ.map Q).map Prod.fst = μ.map P := by
      rw [Measure.map_map measurable_fst hQ, ← h₁, Measure.map_map hP measurable_fst]
      rfl
    have hg₂ : (γ.map Q).map Prod.snd = ν.map P := by
      rw [Measure.map_map measurable_snd hQ, ← h₂, Measure.map_map hP measurable_snd]
      rfl
    exact ⟨⟨hprob, h₁, h₂, hp⟩, ⟨Measure.isProbabilityMeasure_map hQ.aemeasurable, hg₁, hg₂, hq⟩, he⟩
  have h₁ : (μ.prod ν).map Prod.fst = μ := by simp [Measure.map_fst_prod]
  have h₂ : (μ.prod ν).map Prod.snd = ν := by simp [Measure.map_snd_prod]
  obtain ⟨hnePath, hneGrid, _⟩ := hpush (μ.prod ν) h₁ h₂
  change |transport μ ν (pathCost T) - transport (μ.map P) (ν.map P) (gridCost T n)| ≤ ε
  apply abs_le.mpr
  constructor
  · have h := le_transport ⟨μ.prod ν, hnePath⟩
      (a := transport (μ.map P) (ν.map P) (gridCost T n) - ε) (by
        intro γ hγ
        have hprob := hγ.1
        obtain ⟨_, hρ, he⟩ := hpush γ hγ.2.1 hγ.2.2.1
        have hle := transport_le (gridCost_nonneg hT.le) hρ
        have hlo := (abs_le.mp he).1
        linarith)
    linarith
  · have h := le_transport ⟨(μ.prod ν).map Q, hneGrid⟩
      (a := transport μ ν (pathCost T) - ε) (by
        intro ρ hρ
        have hprob := hρ.1
        obtain ⟨γ, hγ, hγ₁, hγ₂, heq⟩ := lift_coupling μ ν hP hP ρ hρ.2.1 hρ.2.2.1
        obtain ⟨hadm, _, he⟩ := hpush γ hγ₁ hγ₂
        have hle := transport_le (pathCost_nonneg hT.le) hadm
        change γ.map Q = ρ at heq
        rw [heq] at he
        have hhi := (abs_le.mp he).2
        linarith)
    linarith

end

section

open MeasureTheory Set
open scoped ENNReal

open OMA.S_mo_98887 (pathCost constantLaw transport)

def affinePath (x b σ : ℝ) (f : Path) : Path :=
  ⟨fun t ↦ x + b * t + σ * f t, by fun_prop⟩

theorem measurable_affinePath (x b σ : ℝ) : Measurable (affinePath x b σ) :=
  (continuous_affine x b σ).measurable

theorem affinePath_apply (x b σ : ℝ) (f : Path) (t : ℝ) :
    affinePath x b σ f t = x + b * t + σ * f t := rfl

def CenteredMoments {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (v : ℝ) : Prop :=
  MemLp f 2 μ ∧ (∫ z, f z ∂μ) = 0 ∧ (∫ z, f z ^ 2 ∂μ) = v

theorem CenteredMoments.map_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {φ : X → Y} {f : Y → ℝ} {v : ℝ}
    (hφ : Measurable φ) (hf : Measurable f) :
    CenteredMoments (μ.map φ) f v ↔ CenteredMoments μ (f ∘ φ) v := by
  unfold CenteredMoments
  rw [memLp_map_measure_iff hf.aestronglyMeasurable hφ.aemeasurable,
    integral_map hφ.aemeasurable hf.aestronglyMeasurable,
    integral_map hφ.aemeasurable (hf.pow_const 2).aestronglyMeasurable]
  rfl

theorem CenteredMoments.scale {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {v : ℝ} (h : CenteredMoments μ f v) (σ : ℝ) :
    CenteredMoments μ (fun z ↦ σ * f z) (σ ^ 2 * v) := by
  refine ⟨h.1.const_mul σ, ?_, ?_⟩
  · rw [integral_const_mul, h.2.1, mul_zero]
  · simp_rw [mul_pow, integral_const_mul, h.2.2]

theorem CenteredMoments.shift {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} {v : ℝ}
    (h : CenteredMoments μ f v) (m : ℝ) :
    MemLp (fun z ↦ m + f z) 2 μ ∧ (∫ z, (m + f z) ^ 2 ∂μ) = m ^ 2 + v := by
  have hi := h.1.integrable (by norm_num)
  refine ⟨(memLp_const m).add h.1, ?_⟩
  have he : (fun z ↦ (m + f z) ^ 2) = (fun z ↦ m ^ 2 + (2 * m * f z + f z ^ 2)) := by
    funext z
    ring
  have houter := integral_add (integrable_const (μ := μ) (m ^ 2))
    ((hi.const_mul (2 * m)).add h.1.integrable_sq)
  have hinner := integral_add (hi.const_mul (2 * m)) h.1.integrable_sq
  rw [he]
  simp only [Pi.add_apply] at houter hinner
  rw [houter, hinner, integral_const_mul, h.2.1, h.2.2]
  simp

theorem centeredMoments_affine {W : Measure Path} {t : ℝ}
    (h : CenteredMoments W (fun f : Path ↦ f t) t) (x b σ : ℝ) :
    CenteredMoments (constantLaw W x b σ) (fun f : Path ↦ f t - (x + b * t)) (σ ^ 2 * t) := by
  change CenteredMoments (W.map (affinePath x b σ)) _ _
  apply (CenteredMoments.map_iff (measurable_affinePath x b σ)
    (show Measurable (fun f : Path ↦ f t - (x + b * t)) from
      (measurable_evalAt t).sub measurable_const)).2
  simpa [Function.comp_def, affinePath_apply] using h.scale σ

theorem uniformMoments_affine {T : ℝ} {W : Measure Path} [IsProbabilityMeasure W]
    (h : ∀ t ∈ Icc 0 T, CenteredMoments W (fun f : Path ↦ f t) t) (x b σ : ℝ) :
    UniformMoments T ((|x| + |b| * T) ^ 2 + σ ^ 2 * T) (constantLaw W x b σ) := by
  change UniformMoments T _ (W.map (affinePath x b σ))
  have : IsProbabilityMeasure (constantLaw W x b σ) :=
    Measure.isProbabilityMeasure_map (measurable_affinePath x b σ).aemeasurable
  intro t ht
  have hc := centeredMoments_affine (h t ht) x b σ
  obtain ⟨hi, he⟩ := hc.shift (x + b * t)
  have hfun : (fun f : Path ↦ x + b * t + (f t - (x + b * t))) = (fun f : Path ↦ f t) := by
    funext f
    ring
  rw [hfun] at hi
  simp only [← add_sub_assoc, add_sub_cancel_left] at he
  refine ⟨hi.integrable_sq, he.le.trans ?_⟩
  have hb : |x + b * t| ≤ |x| + |b| * T := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg ht.1]
    exact add_le_add_right (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)) _
  have hp : (x + b * t) ^ 2 ≤ (|x| + |b| * T) ^ 2 :=
    (sq_le_sq).2 (by rwa [abs_of_nonneg ((abs_nonneg _).trans hb)])
  exact add_le_add hp (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _))

theorem centered_cost_lower {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f g : X → ℝ} {t σ τ : ℝ}
    (ht : 0 ≤ t) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (hf : CenteredMoments μ f (σ ^ 2 * t)) (hg : CenteredMoments μ g (τ ^ 2 * t))
    (m : ℝ) :
    m ^ 2 + (σ - τ) ^ 2 * t ≤ ∫ z, (m + (f z - g z)) ^ 2 ∂μ := by
  have hcenter : CenteredMoments μ (f - g) (∫ z, (f z - g z) ^ 2 ∂μ) := by
    refine ⟨hf.1.sub hg.1, ?_, rfl⟩
    simpa [hf.2.1, hg.2.1] using integral_sub (hf.1.integrable (by norm_num))
      (hg.1.integrable (by norm_num))
  have he := (hcenter.shift m).2
  simp only [Pi.sub_apply] at he
  rw [he]
  apply add_le_add_right
  have hrev := abs_rms_sub_rms_le hf.1 hg.1
  simp only [rms, hf.2.2, hg.2.2, Real.sqrt_mul (sq_nonneg σ),
    Real.sqrt_mul (sq_nonneg τ), Real.sqrt_sq hσ, Real.sqrt_sq hτ, ← sub_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg t), Pi.sub_apply] at hrev
  have hs := (Real.le_sqrt (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
    (integral_nonneg fun z ↦ sq_nonneg (f z - g z))).1 hrev
  simpa [mul_pow, sq_abs, Real.sq_sqrt ht] using hs

theorem constant_transport {T : ℝ} (hT : 0 < T) {W : Measure Path} [IsProbabilityMeasure W]
    (h : ∀ t ∈ Icc 0 T, Integrable (fun f : Path ↦ (f t) ^ 2) W ∧
      (∫ f : Path, f t ∂W) = 0 ∧ (∫ f : Path, (f t) ^ 2 ∂W) = t)
    (x y b c σ τ : ℝ) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) :
    transport (constantLaw W x b σ) (constantLaw W y c τ) (pathCost T) =
      Real.sqrt (∫ t in (0 : ℝ)..T, ((x - y) + (b - c) * t) ^ 2 + (σ - τ) ^ 2 * t) := by
  let μ := constantLaw W x b σ
  let ν := constantLaw W y c τ
  let ψ := fun f : Path ↦ (affinePath x b σ f, affinePath y c τ f)
  let γ₀ := W.map ψ
  let R := fun t : ℝ ↦ ((x - y) + (b - c) * t) ^ 2 + (σ - τ) ^ 2 * t
  have hψ : Measurable ψ := (measurable_affinePath x b σ).prodMk (measurable_affinePath y c τ)
  have hγ₀ : IsProbabilityMeasure γ₀ := Measure.isProbabilityMeasure_map hψ.aemeasurable
  have h₁ : γ₀.map Prod.fst = μ := Measure.map_map measurable_fst hψ
  have h₂ : γ₀.map Prod.snd = ν := Measure.map_map measurable_snd hψ
  have hW : ∀ t ∈ Icc 0 T, CenteredMoments W (fun f : Path ↦ f t) t := by
    intro t ht
    exact ⟨(memLp_two_iff_integrable_sq (measurable_evalAt t).aestronglyMeasurable).2
      (h t ht).1, (h t ht).2⟩
  have hM := uniformMoments_affine hW x b σ
  have hN := uniformMoments_affine hW y c τ
  change UniformMoments T _ μ at hM
  change UniformMoments T _ ν at hN
  have hen : ∀ (γ : Measure (Path × Path)) [IsProbabilityMeasure γ],
      γ.map Prod.fst = μ → γ.map Prod.snd = ν →
      Integrable (fun z : ℝ × (Path × Path) ↦ (z.2.1 z.1 - z.2.2 z.1) ^ 2)
        ((timeVolume T).prod γ) :=
    fun γ _ h₁ h₂ ↦ path_energy (h₁.symm ▸ hM) (h₂.symm ▸ hN)
  have hen₀ := hen γ₀ h₁ h₂
  have hadm : admissible μ ν (pathCost T) γ₀ :=
    ⟨hγ₀, h₁, h₂, pathCost_integrable hT.le hen₀⟩
  change transport μ ν (pathCost T) = Real.sqrt (∫ t in (0 : ℝ)..T, R t)
  rw [intervalIntegral.integral_of_le hT.le]
  have htc : ∀ᵐ t ∂timeVolume T, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T))).mono
      fun _ ht ↦ ⟨ht.1.le, ht.2⟩
  have hR : Integrable R (timeVolume T) := by
    have hRc : Continuous R := by
      dsimp [R]
      fun_prop
    exact hRc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  apply le_antisymm
  · refine (transport_le (pathCost_nonneg hT.le) hadm).trans_eq ?_
    congr 1
    rw [pathCost_integral hT.le hen₀]
    apply integral_congr_ae
    filter_upwards [htc] with t ht
    have me : Measurable (fun z : Path × Path ↦ (z.1 t - z.2 t) ^ 2) :=
      (((measurable_evalAt t).comp measurable_fst).sub
        ((measurable_evalAt t).comp measurable_snd)).pow_const 2
    rw [integral_map hψ.aemeasurable me.aestronglyMeasurable]
    calc
      _ = ∫ f : Path, (((x - y) + (b - c) * t) + (σ - τ) * f t) ^ 2 ∂W := by
        congr 1
        funext f
        simp only [ψ, affinePath_apply]
        ring
      _ = R t := (((hW t ht).scale (σ - τ)).shift ((x - y) + (b - c) * t)).2
  · apply le_transport ⟨γ₀, hadm⟩
    intro γ hγ
    have hprob := hγ.1
    have hp := hen γ hγ.2.1 hγ.2.2.1
    rw [pathCost_integral hT.le hp]
    apply Real.sqrt_le_sqrt
    apply integral_mono_ae hR hp.integral_prod_left
    filter_upwards [htc] with t ht
    have hcx := centeredMoments_affine (hW t ht) x b σ
    have hcy := centeredMoments_affine (hW t ht) y c τ
    change CenteredMoments μ _ _ at hcx
    change CenteredMoments ν _ _ at hcy
    rw [← hγ.2.1] at hcx
    rw [← hγ.2.2.1] at hcy
    have hx := (CenteredMoments.map_iff (μ := γ) measurable_fst
      ((measurable_evalAt t).sub (measurable_const (a := x + b * t)))).1 hcx
    have hy := (CenteredMoments.map_iff (μ := γ) measurable_snd
      ((measurable_evalAt t).sub (measurable_const (a := y + c * t)))).1 hcy
    refine (centered_cost_lower ht.1 hσ hτ hx hy ((x - y) + (b - c) * t)).trans_eq ?_
    congr 1
    funext z
    simp only [Function.comp_apply, Pi.sub_apply]
    ring

end

end

end WassersteinGrid

theorem OMA.solution : type_of% @OMA.S_mo_98887.main := by
  constructor
  · intro T C D μ ν _ _ hT hC hD hμ hν n hn
    exact WassersteinGrid.grid_transport hT hC hD hμ hν hn
  · intro T W _ hT hW x y b c σ τ hσ hτ
    exact WassersteinGrid.constant_transport hT hW x y b c σ τ hσ hτ
