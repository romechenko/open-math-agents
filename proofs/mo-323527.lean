import OMAStatements.S_mo_323527
import Mathlib

-- Author: Romechenko
-- Source: https://mathoverflow.net/questions/323527/a-special-connected-subset-of-the-cantor-fan

namespace OMA.S_mo_323527

open Set Filter
open scoped Topology

private abbrev Cantor := ↥cantorSet
private abbrev Height := Set.Icc (0 : ℝ) 1
private noncomputable abbrev label := cantorSetHomeomorphNatToBool

private def fanMk : CantorCylinder → CantorFan := Quotient.mk collapseApex

private theorem continuous_fanMk : Continuous fanMk := continuous_quotient_mk'

private theorem fanMk_surjective : Function.Surjective fanMk :=
  Quotient.mk_surjective

private noncomputable def apex : CantorFan :=
  fanMk (label.symm (fun _ => false), ⟨1, by norm_num⟩)

private theorem fanMk_eq_apex (p : CantorCylinder) : fanMk p = apex ↔ AtApex p := by
  let top : CantorCylinder := (label.symm (fun _ => false), ⟨1, by norm_num⟩)
  change fanMk p = fanMk top ↔ _
  have ht : AtApex top := rfl
  constructor
  · intro h
    have he : p = top ∨ (AtApex p ∧ AtApex top) := Quotient.exact h
    rcases he with rfl | hp
    · exact ht
    · exact hp.1
  · intro hp
    exact Quotient.sound (Or.inr ⟨hp, ht⟩)

private def below (U : Set Cantor) : Set CantorFan :=
  fanMk '' {p | p.1 ∈ U ∧ ¬ AtApex p}

private theorem fanMk_mem_below (p : CantorCylinder) (U : Set Cantor) :
    fanMk p ∈ below U ↔ p.1 ∈ U ∧ ¬ AtApex p := by
  constructor
  · rintro ⟨q, ⟨hq, htop⟩, he⟩
    have h : q = p ∨ (AtApex q ∧ AtApex p) := Quotient.exact he
    rcases h with rfl | hh
    · exact ⟨hq, htop⟩
    · exact (htop hh.1).elim
  · intro h
    exact ⟨p, h, rfl⟩

private theorem isOpen_below {U : Set Cantor} (hU : IsOpen U) : IsOpen (below U) := by
  apply (isQuotientMap_quotient_mk'.isOpen_preimage).mp
  have he : fanMk ⁻¹' below U = {p : CantorCylinder | p.1 ∈ U ∧ ¬ AtApex p} := by
    ext p
    exact fanMk_mem_below p U
  change IsOpen (fanMk ⁻¹' below U)
  rw [he]
  exact (hU.preimage continuous_fst).inter
    (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).isOpen_compl

private theorem apex_not_mem_below (U : Set Cantor) : apex ∉ below U := by
  change fanMk (label.symm (fun _ => false), ⟨1, by norm_num⟩) ∉ _
  rw [fanMk_mem_below]
  exact fun h => h.2 rfl

private theorem disjoint_below {U V : Set Cantor} (hUV : Disjoint U V) :
    Disjoint (below U) (below V) := by
  rw [Set.disjoint_left]
  intro z hz hw
  obtain ⟨p, hp⟩ := fanMk_surjective z
  rw [← hp, fanMk_mem_below] at hz hw
  exact Set.disjoint_left.mp hUV hz.1 hw.1

private theorem below_nonempty {U : Set Cantor} (hU : U.Nonempty) : (below U).Nonempty := by
  obtain ⟨x, hx⟩ := hU
  refine ⟨fanMk (x, ⟨0, by norm_num⟩), (fanMk_mem_below _ _).mpr ⟨hx, ?_⟩⟩
  norm_num [AtApex]

private def firstBit : Set Cantor := {c | label c 0 = true}

private theorem clopen_firstBit : IsClopen firstBit :=
  (isClopen_discrete ({true} : Set Bool)).preimage ((continuous_apply 0).comp label.continuous)

private theorem apex_mem_dense_connected {X : Set CantorFan} (hX : IsConnected X) (hD : Dense X) :
    apex ∈ X := by
  by_contra h
  let U := firstBit
  have hu : U.Nonempty := ⟨label.symm (fun _ => true), by simp [U, firstBit]⟩
  have hc : Uᶜ.Nonempty := ⟨label.symm (fun _ => false), by simp [U, firstBit]⟩
  have hU := isOpen_below clopen_firstBit.2
  have hV := isOpen_below clopen_firstBit.1.isOpen_compl
  obtain ⟨z, hz, hzX⟩ := hD.inter_open_nonempty _ hU (below_nonempty hu)
  obtain ⟨w, hw, hwX⟩ := hD.inter_open_nonempty _ hV (below_nonempty hc)
  have hcover : X ⊆ below U ∪ below Uᶜ := by
    intro y hy
    obtain ⟨p, rfl⟩ := fanMk_surjective y
    have ht : ¬ AtApex p := fun ht => h ((fanMk_eq_apex p).mpr ht ▸ hy)
    by_cases hu' : p.1 ∈ U
    · exact Or.inl ((fanMk_mem_below _ _).mpr ⟨hu', ht⟩)
    · exact Or.inr ((fanMk_mem_below _ _).mpr ⟨hu', ht⟩)
  obtain ⟨y, hyX, hy, hy'⟩ := hX.isPreconnected _ _ hU hV hcover ⟨z, hzX, hz⟩ ⟨w, hwX, hw⟩
  exact Set.disjoint_left.mp (disjoint_below disjoint_compl_right) hy hy'

private noncomputable def retract (U : Set Cantor) : CantorFan → CantorFan := by
  classical
  refine Quotient.lift (fun p : CantorCylinder => if p.1 ∈ U then fanMk p else apex) ?_
  intro p q h
  change p = q ∨ (AtApex p ∧ AtApex q) at h
  rcases h with rfl | ⟨hp, hq⟩
  · rfl
  · simp [(fanMk_eq_apex _).mpr hp, (fanMk_eq_apex _).mpr hq]

private theorem retract_fanMk (U : Set Cantor) (p : CantorCylinder) :
    retract U (fanMk p) =
      @ite CantorFan (p.1 ∈ U) (Classical.propDecidable _) (fanMk p) apex := rfl

private theorem continuous_retract {U : Set Cantor} (hU : IsClopen U) :
    Continuous (retract U) := by
  classical
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  have hC := hU.preimage (continuous_fst : Continuous (Prod.fst : CantorCylinder → Cantor))
  change Continuous ({p : CantorCylinder | p.1 ∈ U}.piecewise fanMk (fun _ => apex))
  apply continuous_fanMk.piecewise _ continuous_const
  intro p hp
  change p ∈ frontier (Prod.fst ⁻¹' U) at hp
  rw [hC.frontier_eq] at hp
  exact hp.elim

private def slice (X : Set CantorFan) (U : Set Cantor) : Set CantorFan :=
  insert apex (X ∩ below U)

private theorem retract_image {X : Set CantorFan} (hA : apex ∈ X) (U : Set Cantor) :
    retract U '' X = slice X U := by
  classical
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨p, rfl⟩ := fanMk_surjective w
    rw [retract_fanMk]
    by_cases hU : p.1 ∈ U
    · rw [if_pos hU]
      by_cases hp : AtApex p
      · exact Or.inl ((fanMk_eq_apex p).mpr hp)
      · exact Or.inr ⟨hw, (fanMk_mem_below p U).mpr ⟨hU, hp⟩⟩
    · rw [if_neg hU]
      exact mem_insert _ _
  · intro hz
    rcases hz with rfl | ⟨hzX, hzU⟩
    · refine ⟨apex, hA, ?_⟩
      obtain ⟨p, hp⟩ := fanMk_surjective apex
      have ht := (fanMk_eq_apex p).mp hp
      rw [← hp, retract_fanMk]
      simp [(fanMk_eq_apex p).mpr ht]
    · obtain ⟨p, rfl⟩ := fanMk_surjective z
      exact ⟨fanMk p, hzX, by rw [retract_fanMk, if_pos ((fanMk_mem_below p U).mp hzU).1]⟩

private theorem isConnected_slice {X : Set CantorFan} (hX : IsConnected X) (hA : apex ∈ X)
    {U : Set Cantor} (hU : IsClopen U) : IsConnected (slice X U) := by
  rw [← retract_image hA U]
  exact hX.image _ (continuous_retract hU).continuousOn

/-- The labels that first differ from c at coordinate n. -/
private def annulus (c : Cantor) (n : ℕ) : Set Cantor :=
  {x | (∀ i < n, label x i = label c i) ∧ label x n ≠ label c n}

private theorem clopen_annulus (c : Cantor) (n : ℕ) : IsClopen (annulus c n) := by
  let E := fun i : ℕ => {x : Cantor | label x i = label c i}
  have h (i : ℕ) : IsClopen (E i) :=
    (isClopen_discrete ({label c i} : Set Bool)).preimage ((continuous_apply i).comp label.continuous)
  have he : annulus c n = (⋂ i ∈ Finset.range n, E i) ∩ (E n)ᶜ := by
    ext x
    simp [annulus, E]
  rw [he]
  exact (isClopen_biInter_finset fun i _ => h i).inter (h n).compl

private theorem disjoint_annulus (c : Cantor) {m n : ℕ} (hne : m ≠ n) :
    Disjoint (annulus c m) (annulus c n) := by
  rw [Set.disjoint_left]
  intro x hx hy
  rcases lt_or_gt_of_ne hne with hm | hn
  · exact hx.2 (hy.1 m hm)
  · exact hy.2 (hx.1 n hn)

private def flipAt (c : ℕ → Bool) (n : ℕ) (i : ℕ) : Bool :=
  if i = n then !c i else c i

private noncomputable def nearby (c : Cantor) (n : ℕ) : Cantor :=
  label.symm (flipAt (label c) n)

private theorem nearby_mem_annulus (c : Cantor) (n : ℕ) :
    nearby c n ∈ annulus c n := by
  change (∀ i < n, label (label.symm (flipAt (label c) n)) i = label c i) ∧
    label (label.symm (flipAt (label c) n)) n ≠ label c n
  simp only [Homeomorph.apply_symm_apply]
  exact ⟨fun i hi => by simp [flipAt, hi.ne], by cases hb : label c n <;> simp [flipAt, hb]⟩

private theorem nearby_tendsto (c : Cantor) (j : ℕ) :
    Tendsto (fun n : ℕ => nearby c (2 * n + j)) atTop (𝓝 c) := by
  have h : Tendsto (fun n : ℕ => flipAt (label c) (2 * n + j)) atTop (𝓝 (label c)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (i + 1)] with n hn
    have hi : i ≠ 2 * n + j := by omega
    simp [flipAt, hi]
  change Tendsto (label.symm ∘ fun n : ℕ => flipAt (label c) (2 * n + j)) atTop (𝓝 c)
  simpa only [Homeomorph.symm_apply_apply] using (label.symm.continuous.tendsto (label c)).comp h

private def band (X : Set CantorFan) (c : Cantor) (j : ℕ) : Set CantorFan :=
  ⋃ n : ℕ, slice X (annulus c (2 * n + j))

private theorem apex_mem_band (X : Set CantorFan) (c : Cantor) (j : ℕ) : apex ∈ band X c j :=
  mem_iUnion.mpr ⟨0, mem_insert _ _⟩

private theorem band_subset {X : Set CantorFan} (hA : apex ∈ X) (c : Cantor) (j : ℕ) :
    band X c j ⊆ X := by
  intro z hz
  obtain ⟨n, hn⟩ := mem_iUnion.mp hz
  rcases hn with rfl | hn
  · exact hA
  · exact hn.1

private theorem isConnected_band {X : Set CantorFan} (hX : IsConnected X) (hA : apex ∈ X)
    (c : Cantor) (j : ℕ) : IsConnected (band X c j) :=
  IsConnected.iUnion_of_reflTransGen
    (fun n : ℕ => isConnected_slice hX hA (clopen_annulus c (2 * n + j)))
    (fun _ _ => Relation.ReflTransGen.single ⟨apex, mem_insert _ _, mem_insert _ _⟩)

private theorem band_inter (X : Set CantorFan) (c : Cantor) :
    band X c 0 ∩ band X c 1 = {apex} := by
  ext z
  constructor
  · rintro ⟨hz, hw⟩
    obtain ⟨m, hm⟩ := mem_iUnion.mp hz
    obtain ⟨n, hn⟩ := mem_iUnion.mp hw
    rcases hm with he | hm
    · exact he
    rcases hn with he | hn
    · exact he
    have hne : 2 * m + 0 ≠ 2 * n + 1 := by omega
    exact (Set.disjoint_left.mp (disjoint_below (disjoint_annulus c hne)) hm.2 hn.2).elim
  · rintro rfl
    exact ⟨apex_mem_band _ _ _, apex_mem_band _ _ _⟩

private theorem fanMk_mem_closure_band {X : Set CantorFan} (hD : Dense X)
    (c : Cantor) (t : Height) (ht : ¬ AtApex (c, t)) (j : ℕ) :
    fanMk (c, t) ∈ closure (band X c j) := by
  apply mem_closure_iff.mpr
  intro V hV hp
  have hcont : Continuous (fun x : Cantor => fanMk (x, t)) :=
    continuous_fanMk.comp (continuous_id.prodMk continuous_const)
  have hlim := (hcont.tendsto c).comp (nearby_tendsto c j)
  have hVevent : ∀ᶠ n : ℕ in atTop, fanMk (nearby c (2 * n + j), t) ∈ V :=
    hlim.eventually (hV.mem_nhds hp)
  obtain ⟨n, hn⟩ := hVevent.exists
  let U := annulus c (2 * n + j)
  have hU : IsOpen (below U) := isOpen_below (clopen_annulus _ _).2
  let z := fanMk (nearby c (2 * n + j), t)
  have hz : z ∈ V ∩ below U := ⟨hn, (fanMk_mem_below _ _).mpr
    ⟨nearby_mem_annulus c _, ht⟩⟩
  obtain ⟨y, ⟨hyV, hyU⟩, hyX⟩ := hD.inter_open_nonempty _ (hV.inter hU) ⟨z, hz⟩
  exact ⟨y, hyV, mem_iUnion.mpr ⟨n, Or.inr ⟨hyX, hyU⟩⟩⟩

private def height : CantorFan → ℝ :=
  Quotient.lift (fun p : CantorCylinder => (p.2 : ℝ)) (by
    intro p q h
    change p = q ∨ (AtApex p ∧ AtApex q) at h
    rcases h with rfl | ⟨hp, hq⟩
    · rfl
    · exact hp.trans hq.symm)

private theorem continuous_height : Continuous height :=
  (continuous_subtype_val.comp continuous_snd).quotient_lift _

private theorem not_preconnected_pair_of_height (p : CantorFan) (hp : height p < 1) :
    ¬ IsPreconnected ({apex, p} : Set CantorFan) := by
  intro h
  have ho := (h.image height continuous_height.continuousOn).ordConnected
  have hp' : height p ∈ height '' ({apex, p} : Set CantorFan) := ⟨p, by simp, rfl⟩
  have ha : (1 : ℝ) ∈ height '' ({apex, p} : Set CantorFan) := ⟨apex, by simp, rfl⟩
  have hmid : (1 + height p) / 2 ∈ height '' ({apex, p} : Set CantorFan) :=
    ho.out hp' ha (by constructor <;> linarith)
  obtain ⟨q, hq, hval⟩ := hmid
  simp only [mem_insert_iff, mem_singleton_iff] at hq
  rcases hq with rfl | rfl
  · change 1 = _ at hval
    linarith
  · linarith

theorem cantorFan_counterexample :
    ∀ X : Set CantorFan, IsConnected X → Dense X →
      ∃ A B : Set CantorFan, A ⊆ X ∧ B ⊆ X ∧ IsConnected A ∧ IsConnected B ∧
        ¬ IsPreconnected (A ∩ B) := by
  intro X hX hD
  have ha := apex_mem_dense_connected hX hD
  have hu : (Set.univ : Set Cantor).Nonempty := ⟨label.symm (fun _ => false), mem_univ _⟩
  obtain ⟨p, hp, hpX⟩ := hD.inter_open_nonempty _ (isOpen_below isOpen_univ) (below_nonempty hu)
  obtain ⟨⟨c, t⟩, rfl⟩ := fanMk_surjective p
  let p := fanMk (c, t)
  have ht : ¬ AtApex (c, t) := ((fanMk_mem_below _ _).mp hp).2
  let A := insert p (band X c 0)
  let B := insert p (band X c 1)
  have hsubset (j : ℕ) : insert p (band X c j) ⊆ X :=
    insert_subset_iff.mpr ⟨hpX, band_subset ha c j⟩
  have hconn (j : ℕ) : IsConnected (insert p (band X c j)) :=
    (isConnected_band hX ha c j).subset_closure (subset_insert _ _) <|
      insert_subset_iff.mpr ⟨fanMk_mem_closure_band hD c t ht j, subset_closure⟩
  refine ⟨A, B, hsubset 0, hsubset 1, hconn 0, hconn 1, ?_⟩
  have he : A ∩ B = {apex, p} := by
    ext z
    change (z = p ∨ z ∈ band X c 0) ∧ (z = p ∨ z ∈ band X c 1) ↔ _
    rw [← or_and_left]
    have hk : z ∈ band X c 0 ∧ z ∈ band X c 1 ↔ z = apex := by
      change z ∈ band X c 0 ∩ band X c 1 ↔ _
      rw [band_inter, mem_singleton_iff]
    simp [hk, or_comm]
  rw [he]
  apply not_preconnected_pair_of_height
  exact lt_of_le_of_ne t.property.2 ht

end OMA.S_mo_323527

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323527.main) := by
  rintro ⟨X, hX, hD, h⟩
  obtain ⟨A, B, hA, hB, hAc, hBc, hf⟩ :=
    OMA.S_mo_323527.cantorFan_counterexample X hX hD
  exact hf (h A B hA hB hAc hBc)
