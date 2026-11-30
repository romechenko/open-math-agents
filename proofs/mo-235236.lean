import OMAStatements.S_mo_235236
import Mathlib

/-!
Pull back the basis test along a weak-operator-continuous family of
contractions. Each basis column independently ranges over an orthonormal
sequence and its weak limit zero. The preimage has no Baire property.
-/

namespace OMA.S_mo_235236

open Set Filter
open scoped Topology OnePoint

noncomputable section

private abbrev Parameters (ι : Type) := ι → OnePoint ℕ
private abbrev Condition (ι : Type) := Finset ι × (ι → ℕ)

private def cylinder {ι : Type} (p : Condition ι) : Set (Parameters ι) :=
  {x | ∀ i ∈ p.1, x i = (p.2 i : OnePoint ℕ)}

private theorem cylinder_open {ι : Type} (p : Condition ι) : IsOpen (cylinder p) := by
  change IsOpen ((p.1 : Set ι).pi fun i => ({(p.2 i : OnePoint ℕ)} : Set (OnePoint ℕ)))
  refine isOpen_set_pi p.1.finite_toSet fun i _ => ?_
  rw [← Set.image_singleton]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_discrete _)

private theorem cylinder_self {ι : Type} (p : Condition ι) :
    (fun i => (p.2 i : OnePoint ℕ)) ∈ cylinder p := fun _ _ => rfl

private theorem contains_cylinder {ι : Type} {U : Set (Parameters ι)}
    (hU : IsOpen U) (hn : U.Nonempty) : ∃ p : Condition ι, cylinder p ⊆ U := by
  classical
  obtain ⟨x, hx⟩ := hn
  obtain ⟨s, v, hv, hsub⟩ := isOpen_pi_iff.mp hU x hx
  have existsNat (i : ι) :
      ∃ n : ℕ, i ∈ s → (n : OnePoint ℕ) ∈ v i := by
    by_cases hi : i ∈ s
    · have hd : DenseRange ((↑) : ℕ → OnePoint ℕ) := OnePoint.denseRange_coe
      obtain ⟨_, hn, ⟨n, rfl⟩⟩ := hd.inter_open_nonempty _ (hv i hi).1 ⟨x i, (hv i hi).2⟩
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose a ha using existsNat
  refine ⟨(s, a), fun z hz => hsub ?_⟩
  intro i hi
  rw [hz i hi]
  exact ha i hi

/-- Find both a point with an infinity in J and a point with finite values
everywhere, through any residual subset of a nonempty open set. -/
private theorem residual_split {ι : Type} {J : Set ι} (hJ : ¬ J.Countable)
    {U R : Set (Parameters ι)} (hU : IsOpen U) (hn : U.Nonempty)
    (hR : R ∈ residual (Parameters ι)) :
    (∃ x ∈ U ∩ R, ∃ j ∈ J, x j = ∞) ∧
    (∃ x ∈ U ∩ R, ∀ j, x j ≠ ∞) := by
  classical
  obtain ⟨S, hsOpen, hsDense, hsCount, hsR⟩ := mem_residual_iff.mp hR
  obtain ⟨G, hG⟩ := (hsCount.insert Set.univ).exists_eq_range
    ⟨Set.univ, Set.mem_insert _ _⟩
  have old (n : ℕ) : G n ∈ insert Set.univ S := hG ▸ mem_range_self n
  have go (n : ℕ) : IsOpen (G n) := by
    rcases Set.mem_insert_iff.mp (old n) with he | hm
    · rw [he]; exact isOpen_univ
    · exact hsOpen _ hm
  have gd (n : ℕ) : Dense (G n) := by
    rcases Set.mem_insert_iff.mp (old n) with he | hm
    · rw [he]; exact dense_univ
    · exact hsDense _ hm
  obtain ⟨p, hp⟩ := contains_cylinder hU hn
  have nextExists (n : ℕ) (q : Condition ι) :
      ∃ r : Condition ι, cylinder r ⊆ cylinder q ∩ G n :=
    contains_cylinder ((cylinder_open q).inter (go n))
      ((gd n).inter_open_nonempty _ (cylinder_open q) ⟨_, cylinder_self q⟩)
  choose next hnext using nextExists
  let conditions : ℕ → Condition ι := Nat.rec p next
  have step (n : ℕ) : cylinder (conditions (n + 1)) ⊆ cylinder (conditions n) ∩ G n :=
    hnext n (conditions n)
  have anti : Antitone (fun n => cylinder (conditions n)) :=
    antitone_nat_of_succ_le (fun n => (step n).trans inter_subset_left)
  let touched : Set ι := ⋃ n, ((conditions n).1 : Set ι)
  have htouched : touched.Countable :=
    Set.countable_iUnion fun n => (conditions n).1.finite_toSet.countable
  have fresh : ∃ j ∈ J, j ∉ touched := by
    by_contra! h
    exact hJ (htouched.mono h)
  obtain ⟨j, hj, hfree⟩ := fresh
  let x (i : ι) : ℕ :=
    if h : ∃ n, i ∈ (conditions n).1 then (conditions (Nat.find h)).2 i else 0
  have consistent (n m : ℕ) (i : ι)
      (hi : i ∈ (conditions n).1) (hi' : i ∈ (conditions m).1) :
      (conditions n).2 i = (conditions m).2 i := by
    rcases le_total n m with h | h
    · exact OnePoint.coe_injective ((anti h (cylinder_self (conditions m)) i hi).symm)
    · exact OnePoint.coe_injective (anti h (cylinder_self (conditions n)) i hi')
  have xeq (n : ℕ) (i : ι) (hi : i ∈ (conditions n).1) : x i = (conditions n).2 i := by
    have he : ∃ n, i ∈ (conditions n).1 := ⟨n, hi⟩
    change (if h : ∃ n, i ∈ (conditions n).1 then (conditions (Nat.find h)).2 i else 0) = _
    rw [dif_pos he]
    exact consistent _ n i (Nat.find_spec he) hi
  have in_every (z : Parameters ι) (hz : ∀ n, z ∈ cylinder (conditions n)) :
      z ∈ U ∩ R := by
    refine ⟨hp (hz 0), hsR ?_⟩
    intro g hg
    have hg' : g ∈ Set.range G := hG ▸ Set.mem_insert_of_mem _ hg
    obtain ⟨n, rfl⟩ := hg'
    exact (step n (hz (n + 1))).2
  refine ⟨⟨Function.update (fun i => (x i : OnePoint ℕ)) j ∞, in_every _ ?_,
      j, hj, by simp⟩, ⟨fun i => (x i : OnePoint ℕ), in_every _ ?_, fun i => by simp⟩⟩
  · intro n i hi
    have hne : i ≠ j := by
      rintro rfl
      exact hfree (mem_iUnion.mpr ⟨n, hi⟩)
    rw [Function.update_of_ne hne, xeq n i hi]
  · intro n i hi
    exact congrArg (fun v : ℕ => (v : OnePoint ℕ)) (xeq n i hi)

private def HasInfinity {ι : Type} (J : Set ι) : Set (Parameters ι) :=
  {x | ∃ j ∈ J, x j = ∞}

private theorem not_borel_hasInfinity {ι : Type} {J : Set ι} (hJ : ¬ J.Countable) :
    ¬ @MeasurableSet (Parameters ι) (borel (Parameters ι)) (HasInfinity J) := by
  classical
  borelize (Parameters ι)
  intro h
  obtain ⟨U, hU, hEq⟩ := h.residualEq_isOpen
  rw [Filter.eventuallyEq_set] at hEq
  by_cases hn : U.Nonempty
  · obtain ⟨x, hx, hfin⟩ := (residual_split hJ hU hn hEq).2
    obtain ⟨j, _, hj⟩ := (hx.2.2 hx.1 : x ∈ HasInfinity J)
    exact hfin j hj
  · obtain ⟨x, hx, hinfty⟩ := (residual_split hJ isOpen_univ
      (⟨fun _ => ∞, Set.mem_univ _⟩ : (Set.univ : Set (Parameters ι)).Nonempty) hEq).1
    exact hn ⟨x, hx.2.1 hinfty⟩

private theorem basisTest_open {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ι ℂ H) (J : Set ι) :
    @IsOpen (Operators H) (strongOperatorTopology H) (basisTest e J) := by
  let : TopologicalSpace (Operators H) := strongOperatorTopology H
  have continuous_eval (u : H) : Continuous (fun T : Operators H => T u) :=
    (continuous_apply u).comp continuous_induced_dom
  have eq_union : basisTest e J = ⋃ j ∈ J, {T : Operators H | ‖T (e j)‖ < 1} := by
    ext T
    simp [basisTest]
  rw [eq_union]
  exact isOpen_biUnion fun j _ => isOpen_lt ((continuous_eval _).norm) continuous_const

section OperatorsConstruction

open scoped Classical ENNReal

variable {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private abbrev Coeffs (ι : Type) := lp (fun _ : ι => ℂ) 2

private def maskVector (a : Parameters ι) (z : Coeffs ι) : Coeffs ι := by
  classical
  refine ⟨fun i => if a i = OnePoint.infty then 0 else z i, (lp.memℓp z).mono' fun i => ?_⟩
  split_ifs <;> simp

private theorem maskVector_apply (a : Parameters ι) (z : Coeffs ι) (i : ι) :
    (maskVector a z i) = if a i = OnePoint.infty then 0 else z i := by
  classical
  rfl

private def mask (a : Parameters ι) : Coeffs ι →L[ℂ] Coeffs ι := by
  classical
  let m : Coeffs ι →ₗ[ℂ] Coeffs ι :=
    { toFun := maskVector a
      map_add' := fun x y => by
        ext i
        simp only [maskVector_apply, lp.coeFn_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c x => by
        ext i
        simp only [maskVector_apply, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
  exact m.mkContinuous 1 fun z => by
    rw [one_mul]
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro i
    change ‖maskVector a z i‖ ≤ ‖z i‖
    rw [maskVector_apply]
    split_ifs <;> simp

private theorem mask_single (a : Parameters ι) (j : ι) :
    mask a (lp.single 2 j (1 : ℂ)) =
      if a j = OnePoint.infty then 0 else lp.single 2 j 1 := by
  classical
  ext i
  change maskVector a (lp.single 2 j (1 : ℂ)) i = _
  rw [maskVector_apply]
  by_cases hi : i = j
  · subst i
    split_ifs <;> simp
  · have hzero : (lp.single 2 j (1 : ℂ) : Coeffs ι) i = 0 := by
      simp [lp.single_apply, hi]
    rw [hzero]
    by_cases hj : a j = OnePoint.infty
    · simp [hj]
    · simp only [hj, if_false, hzero]
      split_ifs <;> rfl

private def pick (v : OnePoint ℕ) : ℕ := v.elim 0 id

private def row (r : ι × ℕ ↪ ι) (a : Parameters ι) (i : ι) : ι :=
  r (i, pick (a i))

private theorem row_injective (r : ι × ℕ ↪ ι) (a : Parameters ι) :
    Function.Injective (row r a) := fun _ _ h => congrArg Prod.fst (r.injective h)

private def columnIsometry (e : HilbertBasis ι ℂ H) (r : ι × ℕ ↪ ι) (a : Parameters ι) :
    Coeffs ι →ₗᵢ[ℂ] H :=
  (e.orthonormal.comp (row r a) (row_injective r a)).orthogonalFamily.linearIsometry

private def op (e : HilbertBasis ι ℂ H) (r : ι × ℕ ↪ ι) (a : Parameters ι) : Operators H :=
  (columnIsometry e r a).toContinuousLinearMap.comp
    ((mask a).comp e.repr.toLinearIsometry.toContinuousLinearMap)

private theorem op_bound (e : HilbertBasis ι ℂ H) (r : ι × ℕ ↪ ι) (a : Parameters ι)
    (u : H) : ‖op e r a u‖ ≤ ‖u‖ := by
  classical
  change ‖columnIsometry e r a (mask a (e.repr u))‖ ≤ ‖u‖
  rw [(columnIsometry e r a).norm_map, ← e.repr.norm_map u]
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro i
  change ‖maskVector a (e.repr u) i‖ ≤ ‖e.repr u i‖
  rw [maskVector_apply]
  split_ifs <;> simp

private def col (e : HilbertBasis ι ℂ H) (r : ι × ℕ ↪ ι) (j : ι) : OnePoint ℕ → H :=
  fun t => t.elim 0 (fun n => e (r (j, n)))

private theorem op_on_basis (e : HilbertBasis ι ℂ H) (r : ι × ℕ ↪ ι) (a : Parameters ι)
    (j : ι) : op e r a (e j) = col e r j (a j) := by
  classical
  change columnIsometry e r a (mask a (e.repr (e j))) = _
  rw [e.repr_self, mask_single]
  have hcases : a j = OnePoint.infty ∨ ∃ n : ℕ, a j = (n : OnePoint ℕ) :=
    OnePoint.exists.mp ⟨a j, rfl⟩
  rcases hcases with ha | ⟨n, ha⟩
  · simp [ha, col]
  · have hnorm := e.orthonormal.comp (row r a) (row_injective r a)
    simp only [ha, OnePoint.coe_ne_infty, if_false]
    change hnorm.orthogonalFamily.linearIsometry (lp.single 2 j (1 : ℂ)) = e (r (j, n))
    rw [OrthogonalFamily.linearIsometry_apply_single, LinearIsometry.toSpanSingleton_apply,
      one_smul]
    change e (r (j, pick (a j))) = _
    simp [ha, pick]

omit [CompleteSpace H] in
private theorem col_continuous (e : HilbertBasis ι ℂ H) (r : ι × ℕ ↪ ι) (j : ι) (v : H) :
    Continuous (fun t : OnePoint ℕ => inner ℂ (col e r j t) v) := by
  rw [OnePoint.continuous_iff_from_nat]
  change Tendsto (fun n : ℕ => inner ℂ (e (r (j, n))) v) atTop (𝓝 (inner ℂ 0 v))
  rw [inner_zero_left]
  have hsum : Summable (fun i : ι => ‖e.repr v i‖ ^ 2) := by
    simpa using (lp.memℓp (e.repr v)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hr : Function.Injective (fun n : ℕ => r (j, n)) :=
    fun _ _ h => congrArg Prod.snd (r.injective h)
  have ht := (hsum.comp_injective hr).tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop] at ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually_lt_const (show 0 < ε ^ 2 by positivity)] with n hn
  rw [dist_zero_right, ← e.repr_apply_apply]
  change ‖e.repr v (r (j, n))‖ ^ 2 < ε ^ 2 at hn
  nlinarith [norm_nonneg (e.repr v (r (j, n)))]

private theorem op_continuous (e : HilbertBasis ι ℂ H) (r : ι × ℕ ↪ ι) :
    @Continuous (Parameters ι) (Operators H) inferInstance (weakOperatorTopology H) (op e r) := by
  let : TopologicalSpace (Operators H) := weakOperatorTopology H
  apply continuous_induced_rng.mpr
  apply continuous_pi
  rintro ⟨u, v⟩
  classical
  let piece (s : Finset ι) := ∑ j ∈ s, e.repr u j • e j
  have hp : Tendsto piece atTop (𝓝 u) := e.hasSum_repr u
  let approx (s : Finset ι) (a : Parameters ι) := inner ℂ (op e r a (piece s)) v
  have hc (s : Finset ι) : Continuous (approx s) := by
    have eq : approx s = fun a =>
        ∑ j ∈ s, inner ℂ (col e r j (a j)) v * star (e.repr u j) := by
      funext a
      simp [approx, piece, op_on_basis]
    rw [eq]
    exact continuous_finsetSum _ fun j _ =>
      ((col_continuous e r j v).comp (continuous_apply j)).mul continuous_const
  have hUniform : TendstoUniformly approx (fun a => inner ℂ (op e r a u) v) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have hδ : 0 < ε / (‖v‖ + 1) := by positivity
    filter_upwards [Metric.tendsto_nhds.mp hp _ hδ] with s hs a
    rw [dist_eq_norm] at hs
    change dist (inner ℂ (op e r a u) v) (inner ℂ (op e r a (piece s)) v) < ε
    rw [dist_comm, dist_eq_norm, ← inner_sub_left, ← map_sub]
    calc
      _ ≤ ‖op e r a (piece s - u)‖ * ‖v‖ := norm_inner_le_norm _ _
      _ ≤ ‖piece s - u‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_right (op_bound e r a _) (norm_nonneg _)
      _ ≤ ‖piece s - u‖ * (‖v‖ + 1) := by gcongr; linarith
      _ < ε := (lt_div_iff₀ (by positivity)).mp hs
  exact hUniform.continuous (Frequently.of_forall hc)

private theorem op_preimage (e : HilbertBasis ι ℂ H) (r : ι × ℕ ↪ ι) (J : Set ι) :
    op e r ⁻¹' basisTest e J = HasInfinity J := by
  ext a
  change (∃ j ∈ J, ‖op e r a (e j)‖ < 1) ↔ (∃ j ∈ J, a j = OnePoint.infty)
  simp_rw [op_on_basis]
  refine exists_congr (fun j => and_congr_right (fun _ => ?_))
  generalize a j = z
  refine OnePoint.rec ?_ (fun n => ?_) z
  · simp [col]
  · simp [col, e.orthonormal.1]

end OperatorsConstruction

private theorem stronglyOpenNotBorel :
    ∀ (ι H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (e : HilbertBasis ι ℂ H) (J : Set ι), ¬ J.Countable → J ≠ Set.univ →
        @IsOpen (Operators H) (strongOperatorTopology H) (basisTest e J) ∧
          ¬ @MeasurableSet (Operators H) (@borel (Operators H) (weakOperatorTopology H))
            (basisTest e J) := by
  intro ι H _ _ _ e J hJ _
  refine ⟨basisTest_open e J, ?_⟩
  let : Infinite ι := not_finite_iff_infinite.mp fun h =>
    hJ (Set.to_countable J)
  obtain ⟨r⟩ : Nonempty (ι × ℕ ↪ ι) := by
    apply (Cardinal.le_def _ _).mp
    simp [Cardinal.mk_prod]
  let : TopologicalSpace (Operators H) := weakOperatorTopology H
  borelize (Parameters ι) (Operators H)
  intro h
  apply not_borel_hasInfinity hJ
  rw [← op_preimage e r J]
  exact (op_continuous e r).measurable h

end
end OMA.S_mo_235236

theorem OMA.solution : type_of% @OMA.S_mo_235236.main :=
  OMA.S_mo_235236.stronglyOpenNotBorel
