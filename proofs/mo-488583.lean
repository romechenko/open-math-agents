import OMAStatements.S_mo_488583

/-!
Rank neighbors by distance and label. On the real line, two sufficiently
large gaps isolate the middle group of three consecutive groups. In
independent exponential gap coordinates the specified disjoint blocks
are independent. The homogeneous event transfers to uniform samples:
integration over the total gap length gives n! times the volume of the
event in the unit simplex, and the n! label permutations have disjoint
images in the unit cube.
-/

namespace NearestClique
open Filter MeasureTheory
open scoped Topology
open OMA.S_mo_488583

noncomputable def neighborKey {M : Type*} [Dist M] {n : ℕ}
    (x : Fin n → M) (i j : Fin n) : ℝ ×ₗ Fin n :=
  toLex (dist (x i) (x j), j)

theorem neighborKey_injective {M : Type*} [Dist M] {n : ℕ}
    (x : Fin n → M) (i : Fin n) : Function.Injective (neighborKey x i) := by
  intro a b h
  exact congrArg (fun p => (ofLex p).2) h

theorem chooses_iff_rank {M : Type*} [Dist M] {n k : ℕ}
    (x : Fin n → M) (i j : Fin n) :
    chooses x k i j ↔ j ≠ i ∧
      ((Finset.univ.erase i).filter (fun l => neighborKey x i l < neighborKey x i j)).card < k := by
  classical
  have hfilter :
      (Finset.univ.filter fun l : Fin n => l ≠ i ∧
        (dist (x i) (x l) < dist (x i) (x j) ∨
         (dist (x i) (x l) = dist (x i) (x j) ∧ l < j))) =
      (Finset.univ.erase i).filter (fun l => neighborKey x i l < neighborKey x i j) := by
    ext l
    simp [neighborKey, Prod.Lex.toLex_lt_toLex]
  unfold chooses
  rw [hfilter, ne_comm]

noncomputable def chosen {M : Type*} [Dist M] {n : ℕ}
    (x : Fin n → M) (k : ℕ) (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (chooses x k i)

theorem card_chosen {M : Type*} [Dist M] {n k : ℕ}
    (x : Fin n → M) (i : Fin n) :
    (chosen x k i).card = min k (n - 1) := by
  classical
  let key : Fin n ↪ ℝ ×ₗ Fin n := ⟨neighborKey x i, neighborKey_injective x i⟩
  let s := (Finset.univ : Finset (Fin n)).erase i
  let t := s.map key
  have ht : t.card = n - 1 := by simp [t, s]
  let e : Fin (n - 1) ≃o t := t.orderIsoOfFin ht
  let toKey : s ≃ t :=
    Equiv.ofBijective
      (fun a : s => ⟨key a.val, Finset.mem_map.mpr ⟨a.val, a.prop, rfl⟩⟩)
      (by
        constructor
        · intro a b h
          exact Subtype.ext (key.injective (congrArg Subtype.val h))
        · intro b
          obtain ⟨a, ha, hab⟩ := Finset.mem_map.mp b.prop
          exact ⟨⟨a, ha⟩, Subtype.ext hab⟩)
  let f : Fin (n - 1) ≃ s := e.toEquiv.trans toKey.symm
  have hf (j : Fin (n - 1)) : key (f j).val = (e j).val := by
    exact congrArg Subtype.val (toKey.apply_symm_apply (e j))
  let g : Fin (n - 1) ↪ Fin n := f.toEmbedding.trans (Function.Embedding.subtype _)
  have hg (j : Fin (n - 1)) : g j ∈ s := (f j).prop
  have hrange (a : Fin n) (ha : a ∈ s) : ∃ b : Fin (n - 1), g b = a :=
    ⟨f.symm ⟨a, ha⟩, congrArg Subtype.val (f.apply_symm_apply ⟨a, ha⟩)⟩
  have horder (a b : Fin (n - 1)) :
      neighborKey x i (g a) < neighborKey x i (g b) ↔ a < b := by
    change key (f a).val < key (f b).val ↔ a < b
    rw [hf, hf]
    exact e.lt_iff_lt
  have hpred (b : Fin (n - 1)) :
      s.filter (fun l => neighborKey x i l < neighborKey x i (g b)) =
        (Finset.Iio b).map g := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio]
    constructor
    · rintro ⟨ha, hlt⟩
      obtain ⟨j, rfl⟩ := hrange a ha
      exact ⟨j, (horder j b).mp hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hg j, (horder j b).mpr hj⟩
  have hchosen (b : Fin (n - 1)) : chooses x k i (g b) ↔ b.val < k := by
    have hb : g b ≠ i := (Finset.mem_erase.mp (hg b)).1
    rw [chooses_iff_rank, hpred, Finset.card_map, Fin.card_Iio]
    exact and_iff_right hb
  let h : Fin (min k (n - 1)) ↪ Fin (n - 1) :=
    Fin.castLEEmb (min_le_right _ _)
  have hchosenSet :
      chosen x k i =
        (Finset.univ : Finset (Fin (min k (n - 1)))).map (h.trans g) := by
    ext a
    simp only [chosen, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro ha
      have has : a ∈ s := by
        simpa [s] using (chooses_iff_rank x i a).mp ha |>.1
      obtain ⟨b, rfl⟩ := hrange a has
      have hb := (hchosen b).mp ha
      exact ⟨⟨b.val, lt_min hb b.isLt⟩, rfl⟩
    · rintro ⟨b, rfl⟩
      exact (hchosen (h b)).mpr (lt_of_lt_of_le b.isLt (min_le_left _ _))
  rw [hchosenSet, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem clique_iff_closed_choices {M : Type*} [Dist M] {n k : ℕ}
    (x : Fin n → M) :
    HasCliqueComponent x k ↔
      ∃ S : Finset (Fin n), S.card = k + 1 ∧
        (∀ i ∈ S, ∀ j, chooses x k i j ↔ j ∈ S ∧ i ≠ j) ∧
        ∀ j ∉ S, ∀ i ∈ S, ¬ chooses x k j i := by
  classical
  constructor
  · rintro ⟨S, hcard, _, hclosed⟩
    have hn : k ≤ n - 1 := by
      have hsn : S.card ≤ n := by simpa using Finset.card_le_univ S
      omega
    refine ⟨S, hcard, ?_, fun j hj i hi hc => hclosed i hi j hj (Or.inr hc)⟩
    intro i hi j
    have hsubset : chosen x k i ⊆ S.erase i := by
      intro a ha
      have hc : chooses x k i a := by simpa [chosen] using ha
      refine Finset.mem_erase.mpr ⟨(chooses_iff_rank x i a).mp hc |>.1, ?_⟩
      by_contra hab
      exact hclosed i hi a hab (Or.inl hc)
    have heq := Finset.eq_of_subset_of_card_le hsubset (by
      rw [card_chosen, min_eq_left hn, Finset.card_erase_of_mem hi, hcard]
      omega)
    have hm := Finset.ext_iff.mp heq j
    simpa [chosen, Finset.mem_erase, and_comm, ne_comm] using hm
  · rintro ⟨S, hcard, hchoose, hout⟩
    refine ⟨S, hcard, ?_, ?_⟩
    · intro i hi j hj hij
      exact Or.inl ((hchoose i hi j).mpr ⟨hj, hij⟩)
    · intro i hi j hj hadj
      rcases hadj with h | h
      · exact hj ((hchoose i hi j).mp h).1
      · exact hout j hj i hi h

end NearestClique

namespace NearestClique
open Filter MeasureTheory Set
open scoped Topology ENNReal
open OMA.S_mo_488583

theorem unitSamples_eq_restrict (n : ℕ) :
    unitSamples n = (volume : Measure (Fin n → ℝ)).restrict
      (Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)) := by
  unfold unitSamples
  rw [volume_pi, Measure.restrict_pi_pi]

theorem unitSamples_univ (n : ℕ) :
    unitSamples n Set.univ = 1 := by
  rw [unitSamples_eq_restrict, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, volume_pi_pi]
  simp

theorem probability_le_one (n k : ℕ) : probability n k ≤ 1 := by
  have h := measure_mono (μ := unitSamples n)
    (Set.subset_univ {x | HasCliqueComponent x k})
  rw [unitSamples_univ] at h
  simpa [probability] using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) h

theorem blockProbability_pos (k : ℕ) : 0 < blockProbability k := by
  have h : 0 < 1 - Real.exp (-1) := by
    have h' : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  unfold blockProbability
  positivity

theorem blockProbability_le_one (k : ℕ) : blockProbability k ≤ 1 := by
  have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hbase : 0 ≤ 1 - Real.exp (-1) := by linarith
  have hb : 1 - Real.exp (-1) ≤ 1 := by linarith [Real.exp_pos (-1)]
  have he' : Real.exp (-(2 * (k : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  unfold blockProbability
  exact mul_le_one₀ (pow_le_one₀ hbase hb) (Real.exp_nonneg _) he'

theorem tendsto_nat_quotient {d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => n / d) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [eventually_ge_atTop (a * d)] with n hn
  exact (Nat.le_div_iff_mul_le hd).2 hn

theorem clique_limit_of_bound (k : ℕ)
    (hbound : ∀ n : ℕ,
      1 - (1 - blockProbability k) ^ (n / (3 * (k + 1))) ≤ probability n k) :
    Tendsto (fun n => probability n k) atTop (𝓝 1) := by
  have hp : 1 - blockProbability k < 1 := by linarith [blockProbability_pos k]
  have hn : 0 ≤ 1 - blockProbability k := by linarith [blockProbability_le_one k]
  have hzero := (tendsto_pow_atTop_nhds_zero_of_lt_one hn hp).comp
    (tendsto_nat_quotient (d := 3 * (k + 1)) (by positivity))
  have hlow : Tendsto (fun n : ℕ => 1 - (1 - blockProbability k) ^ (n / (3 * (k + 1))))
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using tendsto_const_nhds.sub hzero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    hbound (fun n => probability_le_one n k)

theorem measurable_filtered_card {Ω α : Type*} [MeasurableSpace Ω]
    (s : Finset α) (p : Ω → α → Prop) [∀ x i, Decidable (p x i)]
    (hp : ∀ i, MeasurableSet {x | p x i}) :
    Measurable (fun x => (s.filter (p x)).card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (measurable_const (a := 0) : Measurable (fun _ : Ω => (0 : ℕ)))
  | @insert i s hi ih =>
    have heq : (fun x => ((insert i s).filter (p x)).card) =
        fun x => if p x i then (s.filter (p x)).card + 1 else (s.filter (p x)).card := by
      funext x
      by_cases hx : p x i
      · simpa [Finset.filter_insert, hx] using
          Finset.card_insert_of_notMem (s := s.filter (p x))
            (by simp [hi] : i ∉ s.filter (p x))
      · simp [Finset.filter_insert, hx]
    rw [heq]
    exact Measurable.ite (hp i) (ih.add_const _) ih

theorem measurableSet_chooses {n : ℕ} (k : ℕ) (i j : Fin n) :
    MeasurableSet {x : Fin n → ℝ | chooses x k i j} := by
  classical
  by_cases h : i = j
  · subst j
    simp [chooses]
  have hs (l : Fin n) : MeasurableSet
      {x : Fin n → ℝ | l ≠ i ∧
        (dist (x i) (x l) < dist (x i) (x j) ∨
          dist (x i) (x l) = dist (x i) (x j) ∧ l < j)} := by
    have hleft : Continuous (fun x : Fin n → ℝ => dist (x i) (x l)) := by fun_prop
    have hright : Continuous (fun x : Fin n → ℝ => dist (x i) (x j)) := by fun_prop
    apply MeasurableSet.inter (MeasurableSet.const _)
    apply (measurableSet_lt hleft.measurable hright.measurable).union
    exact (measurableSet_eq_fun hleft.measurable hright.measurable).inter (MeasurableSet.const _)
  simpa only [chooses, Ne, h, not_false_eq_true, true_and] using
    measurableSet_lt (measurable_filtered_card Finset.univ (fun (x : Fin n → ℝ) l => l ≠ i ∧
      (dist (x i) (x l) < dist (x i) (x j) ∨
        dist (x i) (x l) = dist (x i) (x j) ∧ l < j)) hs) measurable_const

theorem measurableSet_hasCliqueComponent (n k : ℕ) :
    MeasurableSet {x : Fin n → ℝ | HasCliqueComponent x k} := by
  classical
  have hadj (i j : Fin n) : MeasurableSet {x : Fin n → ℝ | adjacent x k i j} :=
    (measurableSet_chooses k i j).union (measurableSet_chooses k j i)
  simp only [HasCliqueComponent, ofPred_exists, ofPred_and, ofPred_forall]
  refine MeasurableSet.iUnion fun S : Finset (Fin n) => ?_
  refine (MeasurableSet.const _).inter <| MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun i : Fin n => MeasurableSet.iInter fun hi : i ∈ S => ?_
    refine MeasurableSet.iInter fun j : Fin n => MeasurableSet.iInter fun hj : j ∈ S => ?_
    exact MeasurableSet.iInter fun _ : i ≠ j => hadj i j
  · refine MeasurableSet.iInter fun i : Fin n => MeasurableSet.iInter fun hi : i ∈ S => ?_
    refine MeasurableSet.iInter fun j : Fin n => MeasurableSet.iInter fun hj : j ∉ S => ?_
    exact (hadj i j).compl

end NearestClique

namespace NearestClique

open OMA.S_mo_488583

theorem not_chooses_of_closer {n k : ℕ} (x : Fin n → ℝ) (i j : Fin n)
    (S : Finset (Fin n)) (hcard : k ≤ S.card)
    (hclose : ∀ a ∈ S, a ≠ i ∧ dist (x i) (x a) < dist (x i) (x j)) :
    ¬ chooses x k i j := by
  classical
  intro hc
  unfold chooses at hc
  have hsub :
      S ⊆ Finset.univ.filter (fun l : Fin n => l ≠ i ∧
        (dist (x i) (x l) < dist (x i) (x j) ∨
        dist (x i) (x l) = dist (x i) (x j) ∧ l < j)) := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hclose a ha).1,
      Or.inl (hclose a ha).2⟩
  exact (not_lt_of_ge (hcard.trans (Finset.card_le_card hsub))) hc.2

theorem chooses_of_inside_closer {n k : ℕ} (x : Fin n → ℝ)
    (S : Finset (Fin n)) (hcard : S.card = k + 1)
    (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (hclose : ∀ a ∉ S, dist (x i) (x j) < dist (x i) (x a)) :
    chooses x k i j := by
  classical
  unfold chooses
  refine ⟨hne, ?_⟩
  have hsub :
      (Finset.univ.filter fun l : Fin n => l ≠ i ∧
        (dist (x i) (x l) < dist (x i) (x j) ∨
        dist (x i) (x l) = dist (x i) (x j) ∧ l < j)) ⊆ (S.erase i).erase j := by
    intro a ha
    obtain ⟨_, hai, hlt | ⟨heq, ha'⟩⟩ := Finset.mem_filter.mp ha
    · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨hai, ?_⟩⟩
      · intro hab
        subst a
        exact (lt_irrefl _) hlt
      · by_contra hab
        exact (asymm (hclose a hab)) hlt
    · refine Finset.mem_erase.mpr ⟨ha'.ne, Finset.mem_erase.mpr ⟨hai, ?_⟩⟩
      by_contra hab
      exact ((hclose a hab).ne' heq)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hj⟩),
    Finset.card_erase_of_mem hi, hcard] at hle
  have hk : 0 < k := by
    have := Finset.card_pos.mpr
      (show (S.erase i).Nonempty from ⟨j, Finset.mem_erase.mpr ⟨hne.symm, hj⟩⟩)
    rwa [Finset.card_erase_of_mem hi, hcard, Nat.add_sub_cancel] at this
  omega

theorem has_clique_of_guards {n k : ℕ} (x : Fin n → ℝ)
    (L S R : Finset (Fin n)) (hL : L.card = k + 1)
    (hS : S.card = k + 1) (hR : R.card = k + 1)
    (g aL bL aS bS aR bR : ℝ)
    (hleL : bL - aL ≤ g) (hleS : bS - aS ≤ g) (hleR : bR - aR ≤ g)
    (hgL : bL + g < aS) (hgR : bS + g < aR)
    (hLpos : ∀ j ∈ L, aL ≤ x j ∧ x j ≤ bL)
    (hSpos : ∀ j ∈ S, aS ≤ x j ∧ x j ≤ bS)
    (hRpos : ∀ j ∈ R, aR ≤ x j ∧ x j ≤ bR)
    (hout : ∀ j ∉ S, x j ≤ bL ∨ aR ≤ x j) :
    HasCliqueComponent x k := by
  classical
  have hbc : aS ≤ bS := by
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact (hSpos j hj).1.trans (hSpos j hj).2
  have hg : 0 ≤ g := by linarith
  have hsep (i j v : Fin n) (hi : i ∈ S) (hj : j ∈ S) (hv : v ∉ S) :
      dist (x i) (x j) < dist (x i) (x v) := by
    obtain ⟨hil, hir⟩ := hSpos i hi
    obtain ⟨hjl, hjr⟩ := hSpos j hj
    have close : dist (x i) (x j) ≤ g := by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
    refine close.trans_lt ?_
    rcases hout v hv with h | h
    · rw [Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ x i - x v)]
      linarith
    · rw [Real.dist_eq, abs_of_nonpos (by linarith : x i - x v ≤ 0)]
      linarith
  refine ⟨S, hS, ?_, ?_⟩
  · intro i hi j hj hij
    exact Or.inl (chooses_of_inside_closer x S hS i j hi hj hij
      (fun v hv => hsep i j v hi hj hv))
  · intro i hi j hj h
    rcases h with h | h
    · apply not_chooses_of_closer x i j (S.erase i) _ _ h
      · simp [Finset.card_erase_of_mem hi, hS]
      · intro v hv
        obtain ⟨hne, hvs⟩ := Finset.mem_erase.mp hv
        exact ⟨hne, hsep i v j hi hvs hj⟩
    · obtain ⟨hil, hir⟩ := hSpos i hi
      rcases hout j hj with hleft | hright
      · apply not_chooses_of_closer x j i (L.erase j) _ _ h
        · by_cases hjL : j ∈ L
          · simp [Finset.card_erase_of_mem hjL, hL]
          · simp [Finset.erase_eq_of_notMem hjL, hL]
        · intro v hv
          obtain ⟨hne, hvL⟩ := Finset.mem_erase.mp hv
          obtain ⟨hvl, hvr⟩ := hLpos v hvL
          refine ⟨hne, ?_⟩
          rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith : x j - x i ≤ 0), abs_lt]
          constructor <;> linarith
      · apply not_chooses_of_closer x j i (R.erase j) _ _ h
        · by_cases hjR : j ∈ R
          · simp [Finset.card_erase_of_mem hjR, hR]
          · simp [Finset.erase_eq_of_notMem hjR, hR]
        · intro v hv
          obtain ⟨hne, hvR⟩ := Finset.mem_erase.mp hv
          obtain ⟨hvl, hvr⟩ := hRpos v hvR
          refine ⟨hne, ?_⟩
          rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ x j - x i), abs_lt]
          constructor <;> linarith

end NearestClique

namespace NearestClique

open OMA.S_mo_488583

def gapPrefix {n : ℕ} (g : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.Iic i, g j

theorem prefix_sub_prefix {n : ℕ} (g : Fin n → ℝ) {i j : Fin n} (hij : i ≤ j) :
    gapPrefix g j - gapPrefix g i = ∑ v ∈ Finset.Ioc i j, g v := by
  have hsub : Finset.Iic i ⊆ Finset.Iic j := Finset.Iic_subset_Iic.mpr hij
  have hdiff : Finset.Iic j \ Finset.Iic i = Finset.Ioc i j := by
    ext v
    simp [and_comm, not_le]
  have hs := Finset.sum_sdiff (f := g) hsub
  rw [hdiff] at hs
  unfold gapPrefix
  linarith

theorem prefix_mono {n : ℕ} {g : Fin n → ℝ} (hg : ∀ i, 0 ≤ g i) :
    Monotone (gapPrefix g) := by
  intro i j hij
  have h := prefix_sub_prefix g hij
  have hs : 0 ≤ ∑ v ∈ Finset.Ioc i j, g v := Finset.sum_nonneg (fun v _ => hg v)
  linarith

theorem prefix_width {n : ℕ} {g : Fin n → ℝ} {i j : Fin n}
    (hij : i ≤ j) {r : ℝ} (h : ∀ v ∈ Finset.Ioc i j, g v ≤ r) :
    gapPrefix g j - gapPrefix g i ≤ ((j.val - i.val : ℕ) : ℝ) * r := by
  rw [prefix_sub_prefix g hij]
  simpa [Fin.card_Ioc, nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ r h

theorem prefix_next {n : ℕ} (g : Fin n → ℝ) {i j : Fin n} (h : i.val + 1 = j.val) :
    gapPrefix g j - gapPrefix g i = g j := by
  rw [prefix_sub_prefix g (Fin.le_iff_val_le_val.mpr (by omega))]
  have he : Finset.Ioc i j = {j} := by
    ext v
    simp only [Finset.mem_Ioc, Finset.mem_singleton, Fin.lt_def,
      Fin.le_iff_val_le_val, ← Fin.val_inj]
    omega
  simp [he]

theorem clique_of_prefix_block {n k : ℕ} (g : Fin n → ℝ) (e : Equiv.Perm (Fin n))
    (s : ℕ) (hs : s + 3 * (k + 1) ≤ n) (r : ℝ)
    (hg : ∀ i, 0 ≤ g i)
    (hsmall : ∀ i : Fin n, s < i.val → i.val < s + 3 * (k + 1) →
      i.val ≠ s + k + 1 → i.val ≠ s + 2 * (k + 1) → g i ≤ r)
    (hgapL : (k : ℝ) * r < g ⟨s + k + 1, by omega⟩)
    (hgapR : (k : ℝ) * r < g ⟨s + 2 * (k + 1), by omega⟩) :
    HasCliqueComponent (fun j => gapPrefix g (e j)) k := by
  classical
  let l₁ : Fin n := ⟨s, by omega⟩
  let l₂ : Fin n := ⟨s + k, by omega⟩
  let m₁ : Fin n := ⟨s + k + 1, by omega⟩
  let m₂ : Fin n := ⟨s + k + 1 + k, by omega⟩
  let r₁ : Fin n := ⟨s + 2 * (k + 1), by omega⟩
  let r₂ : Fin n := ⟨s + 2 * (k + 1) + k, by omega⟩
  let L := (Finset.Icc l₁ l₂).map e.symm.toEmbedding
  let S := (Finset.Icc m₁ m₂).map e.symm.toEmbedding
  let R := (Finset.Icc r₁ r₂).map e.symm.toEmbedding
  have mem_interval (a b j : Fin n) :
      j ∈ (Finset.Icc a b).map e.symm.toEmbedding ↔ a ≤ e j ∧ e j ≤ b := by
    rw [← Finset.mem_Icc]
    exact Finset.mem_map_equiv
  have hL : L.card = k + 1 := by simp [L, l₁, l₂, Fin.card_Icc] <;> omega
  have hS : S.card = k + 1 := by simp [S, m₁, m₂, Fin.card_Icc]; omega
  have hR : R.card = k + 1 := by simp [R, r₁, r₂, Fin.card_Icc]; omega
  have hmono := prefix_mono hg
  have width (a b : Fin n) (hab : a ≤ b) (hlen : b.val - a.val = k)
      (ha : s ≤ a.val) (hb : b.val < s + 3 * (k + 1))
      (hL' : ¬ (a.val < s + k + 1 ∧ s + k + 1 ≤ b.val))
      (hR' : ¬ (a.val < s + 2 * (k + 1) ∧ s + 2 * (k + 1) ≤ b.val)) :
      gapPrefix g b - gapPrefix g a ≤ (k : ℝ) * r := by
    rw [← hlen]
    apply prefix_width hab
    intro i hi
    obtain ⟨hai, hib⟩ := Finset.mem_Ioc.mp hi
    change a.val < i.val at hai
    change i.val ≤ b.val at hib
    exact hsmall i (by omega) (by omega) (by omega) (by omega)
  apply has_clique_of_guards _ L S R hL hS hR ((k : ℝ) * r)
    (gapPrefix g l₁) (gapPrefix g l₂) (gapPrefix g m₁) (gapPrefix g m₂)
    (gapPrefix g r₁) (gapPrefix g r₂)
  · apply width <;> simp [l₁, l₂, Fin.le_iff_val_le_val] <;> omega
  · apply width <;> simp [m₁, m₂, Fin.le_iff_val_le_val] <;> omega
  · apply width <;> simp [r₁, r₂, Fin.le_iff_val_le_val] <;> omega
  · have h := prefix_next g (i := l₂) (j := m₁) rfl
    change (k : ℝ) * r < g m₁ at hgapL
    linarith
  · have h := prefix_next g (i := m₂) (j := r₁) (by dsimp [m₂, r₁]; omega)
    change (k : ℝ) * r < g r₁ at hgapR
    linarith
  · intro j hj
    obtain ⟨ha, hb⟩ := (mem_interval l₁ l₂ j).mp hj
    exact ⟨hmono ha, hmono hb⟩
  · intro j hj
    obtain ⟨ha, hb⟩ := (mem_interval m₁ m₂ j).mp hj
    exact ⟨hmono ha, hmono hb⟩
  · intro j hj
    obtain ⟨ha, hb⟩ := (mem_interval r₁ r₂ j).mp hj
    exact ⟨hmono ha, hmono hb⟩
  · intro j hj
    have ho := mt (mem_interval m₁ m₂ j).mpr hj
    have hlr : e j ≤ l₂ ∨ r₁ ≤ e j := by
      simp only [Fin.le_iff_val_le_val, m₁, m₂, l₂, r₁] at *
      omega
    exact hlr.imp (fun h => hmono h) (fun h => hmono h)

end NearestClique

namespace NearestClique
open MeasureTheory Set
open scoped ENNReal Pointwise

def total {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, x i

theorem total_smul {n : ℕ} (r : ℝ) (x : Fin n → ℝ) :
    total (r • x) = r * total x := by
  simp [total, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]

theorem volume_cone_truncation {n : ℕ} (C : Set (Fin n → ℝ))
    (hscale : ∀ (r : ℝ), 0 < r → ∀ x, r • x ∈ C ↔ x ∈ C)
    {b : ℝ} (hb : 0 < b) :
    volume ({x | total x < b} ∩ C) =
      ENNReal.ofReal (b ^ n) * volume ({x | total x < 1} ∩ C) := by
  have hset : {x | total x < b} ∩ C = b • ({x | total x < 1} ∩ C) := by
    ext x
    constructor
    · rintro ⟨hx, hC⟩
      change total x < b at hx
      refine ⟨b⁻¹ • x, ⟨?_, (hscale b⁻¹ (inv_pos.mpr hb) x).mpr hC⟩, ?_⟩
      · change total (b⁻¹ • x) < 1
        rw [total_smul, ← div_eq_inv_mul]
        exact (div_lt_iff₀ hb).2 (by simpa using hx)
      · change b • (b⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
    · rintro ⟨y, ⟨hy, hC⟩, rfl⟩
      change total y < 1 at hy
      refine ⟨?_, (hscale b hb y).mpr hC⟩
      change total (b • y) < b
      rw [total_smul]
      simpa using mul_lt_mul_of_pos_left hy hb
  rw [hset, Measure.addHaar_smul_of_nonneg volume hb.le]
  simp

end NearestClique

namespace NearestClique
open MeasureTheory Set
open scoped ENNReal

theorem lintegral_exp_tail (a : ℝ) :
    (∫⁻ t in Ioi a, ENNReal.ofReal (Real.exp (-t))) = ENNReal.ofReal (Real.exp (-a)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_exp_neg_Ioi a) (Filter.Eventually.of_forall fun t => Real.exp_nonneg _)]
  exact congrArg ENNReal.ofReal (integral_exp_neg_Ioi a)

theorem lintegral_exp_gamma (n : ℕ) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t) * t ^ n)) = (n.factorial : ℝ≥0∞) := by
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ n) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_rpow
      (p := 1) (s := (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n]) zero_lt_one
    simpa [Real.rpow_natCast, Real.rpow_one, mul_comm] using h
  have hpos : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi 0)]
      (fun t => Real.exp (-t) * t ^ n) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.exp_nonneg _) (pow_nonneg (le_of_lt ht) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hpos]
  have h := Real.Gamma_eq_integral (s := (n : ℝ) + 1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at h
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  rw [← h]
  simp

theorem lintegral_exp_cone_factorial {n : ℕ} {C : Set (Fin n → ℝ)}
    (hscale : ∀ (r : ℝ), 0 < r → ∀ x, r • x ∈ C ↔ x ∈ C)
    (hC : ∀ x ∈ C, 0 ≤ total x) :
    (∫⁻ x in C, ENNReal.ofReal (Real.exp (-total x))) =
      (n.factorial : ℝ≥0∞) * volume ({x | total x < 1} ∩ C) := by
  let F : (Fin n → ℝ) → ℝ → ℝ≥0∞ := fun x t =>
    (Ioi (total x)).indicator (fun u => ENNReal.ofReal (Real.exp (-u))) t
  have htotal : Continuous (total : (Fin n → ℝ) → ℝ) := by
    unfold total
    fun_prop
  have hm : Measurable (Function.uncurry F) := by
    have hs : MeasurableSet {p : (Fin n → ℝ) × ℝ | total p.1 < p.2} :=
      measurableSet_lt (htotal.measurable.comp measurable_fst) measurable_snd
    have hfun : Function.uncurry F =
        {p : (Fin n → ℝ) × ℝ | total p.1 < p.2}.indicator
          (fun p => ENNReal.ofReal (Real.exp (-p.2))) := by
      funext p
      by_cases hp : total p.1 < p.2 <;> simp [F, Function.uncurry, Set.indicator, hp]
    rw [hfun]
    exact (by fun_prop : Measurable (fun p : (Fin n → ℝ) × ℝ =>
      ENNReal.ofReal (Real.exp (-p.2)))).indicator hs
  have hinner (x : Fin n → ℝ) : (∫⁻ t, F x t) = ENNReal.ofReal (Real.exp (-total x)) := by
    change (∫⁻ t, (Ioi (total x)).indicator (fun u => ENNReal.ofReal (Real.exp (-u))) t) = _
    rw [lintegral_indicator measurableSet_Ioi, lintegral_exp_tail]
  have houter (t : ℝ) : (∫⁻ x in C, F x t) =
      (Ioi (0 : ℝ)).indicator
        (fun v => ENNReal.ofReal (Real.exp (-v) * v ^ n) *
          volume ({x | total x < 1} ∩ C)) t := by
    have heq : (fun x => F x t) =
        {x | total x < t}.indicator (fun _ => ENNReal.ofReal (Real.exp (-t))) := by
      funext x
      by_cases h : total x < t <;> simp [F, Set.indicator, h]
    have ht : MeasurableSet {x : Fin n → ℝ | total x < t} :=
      measurableSet_lt htotal.measurable measurable_const
    rw [heq, lintegral_indicator ht, setLIntegral_const,
      Measure.restrict_apply ht]
    by_cases h : 0 < t
    · rw [Set.indicator_of_mem (show t ∈ Ioi 0 from h),
        volume_cone_truncation C hscale h, ENNReal.ofReal_mul (Real.exp_nonneg _), mul_assoc]
    · have hzero : {x | total x < t} ∩ C = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx, hxc⟩
        exact h ((hC x hxc).trans_lt hx)
      rw [Set.indicator_of_notMem (show t ∉ Ioi 0 from h), hzero, measure_empty, mul_zero]
  simp_rw [← hinner]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [houter]
  rw [lintegral_indicator measurableSet_Ioi, lintegral_mul_const _
    (by fun_prop : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-t) * t ^ n))),
    lintegral_exp_gamma]

end NearestClique

namespace NearestClique
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable def expSamples (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => expMeasure 1

noncomputable instance expSamples_isProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (expSamples n) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold expSamples
  infer_instance

theorem expMeasure_one_eq_density :
    expMeasure 1 = (volume : Measure ℝ).withDensity (exponentialPDF 1) := rfl

theorem null_expMeasure_singleton (x : ℝ) : expMeasure 1 {x} = 0 := by
  rw [expMeasure_one_eq_density, withDensity_apply _ (measurableSet_singleton x)]
  exact setLIntegral_measure_zero _ _ (measure_singleton x)

theorem expMeasure_Iio_of_nonneg {a : ℝ} (h : 0 ≤ a) :
    expMeasure 1 (Iio a) = ENNReal.ofReal (1 - Real.exp (-a)) := by
  have hzero := null_expMeasure_singleton a
  have hd : Disjoint (Iio a) ({a} : Set ℝ) := by
    rw [Set.disjoint_left]
    intro x hx hxa
    rw [mem_singleton_iff.mp hxa] at hx
    exact (lt_irrefl a) hx
  have hI : expMeasure 1 (Iio a) = expMeasure 1 (Iic a) := by
    rw [← Iio_union_right, measure_union hd (measurableSet_singleton a), hzero, add_zero]
  rw [hI, expMeasure_one_eq_density, withDensity_apply _ measurableSet_Iic,
    lintegral_exponentialPDF_eq_antiDeriv zero_lt_one, if_pos h, one_mul]

theorem expMeasure_Ioo_zero_one : expMeasure 1 (Ioo 0 1) =
    ENNReal.ofReal (1 - Real.exp (-1)) := by
  have hsubset : Ioo (0 : ℝ) 1 ⊆ Iio 1 := fun x hx => hx.2
  have hdiff : Iio (1 : ℝ) \ Ioo 0 1 = Iic 0 := by
    ext x
    simp only [mem_sdiff, mem_Iio, mem_Ioo, mem_Iic]
    constructor
    · rintro ⟨hx, h⟩
      exact le_of_not_gt (fun hpos => h ⟨hpos, hx⟩)
    · intro hx
      exact ⟨by linarith, fun h => (not_lt_of_ge hx) h.1⟩
  have hz : expMeasure 1 (Iic 0) = 0 := by
    rw [expMeasure_one_eq_density, withDensity_apply _ measurableSet_Iic,
 lintegral_exponentialPDF_eq_antiDeriv zero_lt_one]
    norm_num
  have hsum := measure_sdiff_add_inter (μ := expMeasure 1) (s := Iio (1 : ℝ))
    (t := Ioo 0 1) measurableSet_Ioo
  rw [hdiff, hz, zero_add, inter_eq_right.mpr hsubset] at hsum
  rw [hsum, expMeasure_Iio_of_nonneg zero_le_one]

theorem expMeasure_Ioi_of_nonneg {a : ℝ} (ha : 0 ≤ a) :
    expMeasure 1 (Ioi a) = ENNReal.ofReal (Real.exp (-a)) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hI : expMeasure 1 (Iic a) = ENNReal.ofReal (1 - Real.exp (-a)) := by
    rw [expMeasure_one_eq_density, withDensity_apply _ measurableSet_Iic,
      lintegral_exponentialPDF_eq_antiDeriv zero_lt_one, if_pos ha, one_mul]
  rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ, hI,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)))]
  congr 1
  ring

theorem lintegral_coordinate_product (n : ℕ) (μ : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he := measurePreserving_piFinSuccAbove μ (0 : Fin (n + 1))
    have hsplit : (fun x : Fin (n + 1) → ℝ => ∏ i, f i (x i)) =
        (fun p : ℝ × (Fin n → ℝ) => f 0 p.1 *
          ∏ i : Fin n, f ((0 : Fin (n + 1)).succAbove i) (p.2 i)) ∘ e := by
      funext x
      exact Fin.prod_univ_succAbove _ _
    rw [hsplit]
    change (∫⁻ x, f 0 (e x).1 * ∏ i : Fin n, f ((0 : Fin (n + 1)).succAbove i) ((e x).2 i)
      ∂Measure.pi μ) = _
    rw [← MeasurePreserving.lintegral_map_equiv (fun p : ℝ × (Fin n → ℝ) =>
      f 0 p.1 * ∏ i : Fin n, f ((0 : Fin (n + 1)).succAbove i) (p.2 i)) e he,
      lintegral_prod_mul
      (hf 0).aemeasurable ((by fun_prop) : Measurable (fun x : Fin n → ℝ =>
        ∏ i : Fin n, f ((0 : Fin (n + 1)).succAbove i) (x i))).aemeasurable]
    rw [ih (fun i : Fin n => μ ((0 : Fin (n + 1)).succAbove i))]
    · exact (Fin.prod_univ_succAbove (fun i => ∫⁻ x, f i x ∂μ i)
        (0 : Fin (n + 1))).symm
    · exact fun i => hf ((0 : Fin (n + 1)).succAbove i)

theorem expSamples_eq_density (n : ℕ) :
    expSamples n = (volume : Measure (Fin n → ℝ)).withDensity
      (fun x => ∏ i, exponentialPDF 1 (x i)) := by
  unfold expSamples
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hf :
      (Set.univ.pi s).indicator (fun x => ∏ i, exponentialPDF 1 (x i)) =
        fun x => ∏ i, (s i).indicator (exponentialPDF 1) (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      apply Finset.prod_congr rfl
      intro i hi
      exact (Set.indicator_of_mem (mem_univ_pi.mp hx i) _).symm
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨i, hi⟩ := not_forall.mp (mt mem_univ_pi.mpr hx)
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [hf, volume_pi, lintegral_coordinate_product _
    (fun _ => (volume : Measure ℝ)) (fun i => (s i).indicator (exponentialPDF 1))
    (fun i => (measurable_exponentialPDFReal 1).ennreal_ofReal.indicator (hs i))]
  apply Finset.prod_congr rfl
  intro i hi
  rw [lintegral_indicator (hs i), expMeasure_one_eq_density, withDensity_apply _ (hs i)]

theorem expSamples_block_map {m d n : ℕ} (j : Fin m → Fin d → Fin n)
    (hj : Function.Injective (fun i : (a : Fin m) × Fin d => j i.1 i.2)) :
    (expSamples n).map (fun x i v => x (j i v)) =
      Measure.pi (fun _ : Fin m => expSamples d) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let J : ((a : Fin m) × Fin d) → Fin n := fun i => j i.1 i.2
  have hi : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) => x i) (expSamples n) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hflat : (expSamples n).map (fun (x : Fin n → ℝ) i => x (J i)) =
      Measure.pi (fun _ : (a : Fin m) × Fin d => expMeasure 1) := by
    rw [(hi.precomp (g := J) hj).map_fun_eq_pi_map (fun i => (measurable_pi_apply (J i)).aemeasurable)]
    apply congrArg Measure.pi
    funext i
    exact (measurePreserving_eval (fun _ : Fin n => expMeasure 1) (J i)).map_eq
  let c := MeasurableEquiv.piCurry (fun (_ : Fin m) (_ : Fin d) => ℝ)
  have hc := Measure.infinitePi_map_piCurry (fun (_ : Fin m) (_ : Fin d) => expMeasure 1)
  simp only [Measure.infinitePi_eq_pi] at hc
  change (expSamples n).map (c ∘ fun x i => x (J i)) = _
  have hmeas : Measurable (fun (x : Fin n → ℝ) (i : (a : Fin m) × Fin d) => x (J i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (J i)
  rw [← Measure.map_map c.measurable hmeas, hflat, hc]
  rfl

end NearestClique

namespace NearestClique
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function
open OMA.S_mo_488583

noncomputable def prefixMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j ≤ i then 1 else 0

theorem prefixMatrix_det (n : ℕ) : (prefixMatrix n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [prefixMatrix]
  · intro i j hij
    change i < j at hij
    simp [prefixMatrix, not_le_of_gt hij]

theorem prefixMatrix_apply {n : ℕ} (g : Fin n → ℝ) :
    (prefixMatrix n).toLin' g = gapPrefix g := by
  funext i
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, prefixMatrix, gapPrefix]
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp

noncomputable def prefixEquiv (n : ℕ) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  ((prefixMatrix n).toLin'.equivOfDetNeZero (by
    rw [LinearMap.det_toLin', prefixMatrix_det]
    exact one_ne_zero)).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

theorem prefixEquiv_apply {n : ℕ} (g : Fin n → ℝ) : prefixEquiv n g = gapPrefix g :=
  prefixMatrix_apply g

theorem prefixEquiv_preserving (n : ℕ) : MeasurePreserving (prefixEquiv n) := by
  refine ⟨(prefixEquiv n).measurable, ?_⟩
  change Measure.map (prefixMatrix n).toLin' volume = volume
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [prefixMatrix_det]; exact one_ne_zero)]
  simp [prefixMatrix_det]

noncomputable def labeledPrefix {n : ℕ} (e : Equiv.Perm (Fin n)) :
    (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  (prefixEquiv n).trans (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e.symm)

theorem labeledPrefix_apply {n : ℕ} (e : Equiv.Perm (Fin n)) (g : Fin n → ℝ)
    (i : Fin n) : labeledPrefix e g i = gapPrefix g (e i) := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) e.symm
    (prefixEquiv n g) (e i)
  simpa only [labeledPrefix, MeasurableEquiv.trans_apply, e.symm_apply_apply,
    prefixEquiv_apply] using h

theorem labeledPrefix_preserving {n : ℕ} (e : Equiv.Perm (Fin n)) :
    MeasurePreserving (labeledPrefix e) :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) e.symm).comp
    (prefixEquiv_preserving n)

theorem gapPrefix_strictMono {n : ℕ} {g : Fin n → ℝ} (h : ∀ i, 0 < g i) :
    StrictMono (gapPrefix g) := by
  intro i j hij
  have hs : 0 < ∑ v ∈ Finset.Ioc i j, g v := Finset.sum_pos
    (fun v _ => h v) ⟨j, Finset.mem_Ioc.mpr ⟨hij, le_rfl⟩⟩
  rw [← prefix_sub_prefix g hij.le] at hs
  linarith

theorem labeledPrefix_disjoint {n : ℕ} {T : Set (Fin n → ℝ)}
    (hpos : ∀ g ∈ T, ∀ i, 0 < g i) :
    Pairwise (Disjoint on fun e : Equiv.Perm (Fin n) => (labeledPrefix e) '' T) := by
  intro e f hef
  apply Set.disjoint_left.mpr
  rintro x ⟨g, hg, rfl⟩ ⟨h, hh, heq⟩
  have horder : StrictMono (fun i => f (e.symm i)) := by
    intro i j hij
    apply (gapPrefix_strictMono (hpos h hh)).lt_iff_lt.mp
    have eq (a : Fin n) :
        gapPrefix h (f (e.symm a)) = gapPrefix g a := by
      have hp := congrFun heq (e.symm a)
      simpa only [labeledPrefix_apply, e.apply_symm_apply] using hp
    rw [eq, eq]
    exact gapPrefix_strictMono (hpos g hg) hij
  apply hef
  ext i
  have eq : f (e.symm (e i)) = e i := le_antisymm horder.apply_le horder.le_apply
  exact congrArg Fin.val (by simpa using eq.symm)

theorem volume_labeled_prefix_union {n : ℕ} {T : Set (Fin n → ℝ)}
    (hT : MeasurableSet T) (hpos : ∀ g ∈ T, ∀ i, 0 < g i) :
    volume (⋃ e : Equiv.Perm (Fin n), (labeledPrefix e) '' T) =
      (n.factorial : ℝ≥0∞) * volume T := by
  classical
  rw [measure_iUnion (labeledPrefix_disjoint hpos)
    (fun e => (labeledPrefix e).measurableSet_image.mpr hT)]
  have he (e : Equiv.Perm (Fin n)) : volume ((labeledPrefix e) '' T) = volume T := by
    conv_lhs => rw [← (labeledPrefix_preserving e).map_eq]
    rw [(labeledPrefix e).map_apply, Set.preimage_image_eq _ (labeledPrefix e).injective]
  simp [he, tsum_fintype, Fintype.card_perm]

theorem gapPrefix_mem_unit {n : ℕ} {g : Fin n → ℝ} (hg : ∀ i, 0 ≤ g i)
    (ht : total g < 1) (i : Fin n) : gapPrefix g i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg (fun j _ => hg j), ?_⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hg j)).trans ht.le

theorem expSamples_cone_eq {n : ℕ} {C : Set (Fin n → ℝ)} (hC : MeasurableSet C)
    (hscale : ∀ (r : ℝ), 0 < r → ∀ x, r • x ∈ C ↔ x ∈ C)
    (hpos : ∀ g ∈ C, ∀ i, 0 < g i) :
    expSamples n C = (n.factorial : ℝ≥0∞) * volume ({x | total x < 1} ∩ C) := by
  rw [expSamples_eq_density, withDensity_apply _ hC, ← lintegral_exp_cone_factorial hscale
    (fun g h => Finset.sum_nonneg fun i _ => (hpos g h i).le)]
  apply setLIntegral_congr_fun hC
  intro g hg
  calc
    _ = ∏ i, ENNReal.ofReal (Real.exp (-g i)) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [exponentialPDF_of_nonneg (r := 1) (hpos g hg i).le, one_mul, one_mul]
    _ = ENNReal.ofReal (∏ i, Real.exp (-g i)) := by
      rw [ENNReal.ofReal_prod_of_nonneg]
      exact fun i _ => Real.exp_nonneg _
    _ = _ := by simp only [← Real.exp_sum, Finset.sum_neg_distrib, total]

theorem transfer_clique_cone {n k : ℕ} {C : Set (Fin n → ℝ)} (hC : MeasurableSet C)
    (hscale : ∀ (r : ℝ), 0 < r → ∀ x, r • x ∈ C ↔ x ∈ C)
    (hpos : ∀ g ∈ C, ∀ i, 0 < g i)
    (hclique : ∀ g ∈ C, ∀ e : Equiv.Perm (Fin n),
      HasCliqueComponent (fun i => gapPrefix g (e i)) k) :
    expSamples n C ≤ unitSamples n {x | HasCliqueComponent x k} := by
  let T : Set (Fin n → ℝ) := {x | total x < 1} ∩ C
  have ht : MeasurableSet T := by
    exact (measurableSet_lt (by unfold total; fun_prop) measurable_const).inter hC
  rw [expSamples_cone_eq hC hscale hpos, ← volume_labeled_prefix_union ht
    (fun g hg => hpos g hg.2), unitSamples_eq_restrict, Measure.restrict_apply
    (measurableSet_hasCliqueComponent n k)]
  apply measure_mono
  intro x hx
  obtain ⟨e, g, ⟨hsum, hg⟩, rfl⟩ := Set.mem_iUnion.mp hx
  have hx (i : Fin n) : labeledPrefix e g i = gapPrefix g (e i) := labeledPrefix_apply e g i
  have hfun : labeledPrefix e g = fun i => gapPrefix g (e i) := funext hx
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact hclique g hg e
  · exact Set.mem_univ_pi.mpr fun i => by
      rw [hx]
      exact gapPrefix_mem_unit (fun j => (hpos g hg j).le) hsum (e i)

end NearestClique

namespace NearestClique
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Pointwise
open OMA.S_mo_488583

abbrev blockSize (k : ℕ) := 3 * (k + 1)

def blockIndex (n k : ℕ) (i : Fin (n / blockSize k))
    (j : Fin (blockSize k)) : Fin n :=
  Fin.castLE (Nat.div_mul_le_self n (blockSize k)) (finProdFinEquiv (i, j))

theorem blockIndex_val (n k : ℕ) (i : Fin (n / blockSize k))
    (j : Fin (blockSize k)) :
    (blockIndex n k i j).val = (blockSize k) * i.val + j.val := by
  change j.val + blockSize k * i.val = _
  exact Nat.add_comm _ _

theorem blockIndex_injective (n k : ℕ) :
    Function.Injective (fun p : (i : Fin (n / blockSize k)) × Fin (blockSize k) =>
      blockIndex n k p.1 p.2) := by
  intro a b h
  have hh := Fin.castLE_injective _ h
  have h' := finProdFinEquiv.injective hh
  exact Sigma.ext (congrArg Prod.fst h') (heq_of_eq (congrArg Prod.snd h'))

def blockInterval (k : ℕ) (r : ℝ) (v : Fin (blockSize k)) : Set ℝ :=
  if v.val = 0 then univ else
    if v.val = k + 1 ∨ v.val = 2 * (k + 1) then Ioi ((k : ℝ) * r) else Ioo 0 r

def blockBox (k : ℕ) (r : ℝ) : Set (Fin (blockSize k) → ℝ) :=
  univ.pi (blockInterval k r)

theorem isOpen_blockBox (k : ℕ) (r : ℝ) : IsOpen (blockBox k r) := by
  unfold blockBox
  apply isOpen_set_pi finite_univ
  intro i _
  unfold blockInterval
  split_ifs
  · exact isOpen_univ
  · exact isOpen_Ioi
  · exact isOpen_Ioo

theorem blockBox_smul {k : ℕ} {t : ℝ} (ht : 0 < t) (r : ℝ)
    (g : Fin (blockSize k) → ℝ) :
    t • g ∈ blockBox k (t * r) ↔ g ∈ blockBox k r := by
  simp only [blockBox, mem_univ_pi]
  apply forall_congr'
  intro i
  simp only [blockInterval, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · simp
  · simp only [mem_Ioi, mul_left_comm (k : ℝ) t r, mul_lt_mul_iff_right₀ ht]
  · simp only [mem_Ioo, mul_pos_iff_of_pos_left ht, mul_lt_mul_iff_right₀ ht]

def successAt (n k : ℕ) (r : ℝ) : Set (Fin n → ℝ) :=
  {g | ∃ i : Fin (n / blockSize k), (fun v => g (blockIndex n k i v)) ∈ blockBox k r}

theorem isOpen_successAt (n k : ℕ) (r : ℝ) : IsOpen (successAt n k r) := by
  unfold successAt
  rw [ofPred_exists]
  apply isOpen_iUnion
  intro i
  exact (isOpen_blockBox k r).preimage (by fun_prop)

def positiveGaps (n : ℕ) : Set (Fin n → ℝ) := univ.pi (fun _ => Ioi 0)

def successCone (n k : ℕ) : Set (Fin n → ℝ) :=
  positiveGaps n ∩ ⋃ r : ℝ, ⋃ (_ : 0 < r), successAt n k r

theorem isOpen_successCone (n k : ℕ) : IsOpen (successCone n k) := by
  unfold successCone positiveGaps
  exact (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi).inter
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_successAt n k _)

theorem successCone_scale (n k : ℕ) (t : ℝ) (ht : 0 < t) (g : Fin n → ℝ) :
    t • g ∈ successCone n k ↔ g ∈ successCone n k := by
  simp only [successCone, positiveGaps, mem_inter_iff, mem_univ_pi,
    Pi.smul_apply, smul_eq_mul, mem_Ioi, mul_pos_iff_of_pos_left ht, mem_iUnion,
    successAt, mem_ofPred_eq]
  constructor
  · rintro ⟨hg, r, hr, i, hi⟩
    have he : t * (r / t) = r := mul_div_cancel₀ r ht.ne'
    refine ⟨hg, r / t, div_pos hr ht, i, ?_⟩
    apply (blockBox_smul ht (r / t) (fun v => g (blockIndex n k i v))).mp
    rw [he]
    exact hi
  · rintro ⟨hg, r, hr, i, hi⟩
    exact ⟨hg, t * r, mul_pos ht hr, i, (blockBox_smul ht r _).mpr hi⟩

theorem successCone_clique {n k : ℕ} {g : Fin n → ℝ} (hg : g ∈ successCone n k)
    (e : Equiv.Perm (Fin n)) : HasCliqueComponent (fun i => gapPrefix g (e i)) k := by
  obtain ⟨hpos, hs⟩ := hg
  obtain ⟨r, hs⟩ := Set.mem_iUnion.mp hs
  obtain ⟨hr, hs⟩ := Set.mem_iUnion.mp hs
  obtain ⟨j, hj⟩ := hs
  let s := blockSize k * j.val
  have hend : s + 3 * (k + 1) ≤ n := by
    calc
      _ = (j.val + 1) * blockSize k := by dsimp [s]; ring
      _ ≤ (n / blockSize k) * blockSize k := Nat.mul_le_mul_right _ j.isLt
      _ ≤ n := Nat.div_mul_le_self _ _
  have hlookup (a : Fin n) (ha₁ : s ≤ a.val) (ha₂ : a.val < s + blockSize k) :
      g a ∈ blockInterval k r ⟨a.val - s, by omega⟩ := by
    let v : Fin (blockSize k) := ⟨a.val - s, by omega⟩
    have he : blockIndex n k j v = a := Fin.ext (by
      rw [blockIndex_val]
      change s + (a.val - s) = a.val
      omega)
    have hh := mem_univ_pi.mp hj v
    rw [he] at hh
    exact hh
  apply clique_of_prefix_block g e s hend r (fun i => (mem_univ_pi.mp hpos i).le)
  · intro i h1 h2 h3 h4
    have h := hlookup i h1.le h2
    have h0 : i.val - s ≠ 0 := by omega
    have h₁ : i.val - s ≠ k + 1 := by omega
    have h₂ : i.val - s ≠ 2 * (k + 1) := by omega
    exact (show g i ∈ Ioo 0 r by simpa [blockInterval, h0, h₁, h₂] using h).2.le
  · have hb : k + 1 < blockSize k := by unfold blockSize; omega
    let i : Fin n := ⟨s + k + 1, by omega⟩
    have h := hlookup i (by change s ≤ s + k + 1; omega)
      (by change s + k + 1 < s + blockSize k; omega)
    have hh : i.val - s = k + 1 := by dsimp [i]; omega
    simpa only [blockInterval, hh, if_neg (by omega : k + 1 ≠ 0),
      true_or, if_true, mem_Ioi, one_mul] using h
  · have hb : 2 * (k + 1) < blockSize k := by unfold blockSize; omega
    let i : Fin n := ⟨s + 2 * (k + 1), by omega⟩
    have h := hlookup i (by change s ≤ s + 2 * (k + 1); omega)
      (by change s + 2 * (k + 1) < s + blockSize k; omega)
    have hh : i.val - s = 2 * (k + 1) := by dsimp [i]; omega
    simpa only [blockInterval, hh, if_neg (by omega : 2 * (k + 1) ≠ 0),
      or_true, if_true, mem_Ioi, one_mul] using h

theorem blockBox_exp_probability (k : ℕ) :
    expSamples (blockSize k) (blockBox k 1) =
      ENNReal.ofReal (blockProbability k) := by
  classical
  let d := blockSize k
  let z : Fin d := ⟨0, by dsimp [d, blockSize]; omega⟩
  let a : Fin d := ⟨k + 1, by dsimp [d, blockSize]; omega⟩
  let b : Fin d := ⟨2 * (k + 1), by dsimp [d, blockSize]; omega⟩
  let S : Finset (Fin d) := ((Finset.univ.erase z).erase a).erase b
  let M (i : Fin d) := expMeasure 1 (blockInterval k 1 i)
  have hza : a ≠ z := by
    intro h
    have hh : k + 1 = 0 := congrArg Fin.val h
    omega
  have hzb : b ≠ z := by
    intro h
    have hh : 2 * (k + 1) = 0 := congrArg Fin.val h
    omega
  have hab : b ≠ a := by
    intro h
    have hh : 2 * (k + 1) = k + 1 := congrArg Fin.val h
    omega
  have ha : a ∈ Finset.univ.erase z := by simp [hza]
  have hb : b ∈ (Finset.univ.erase z).erase a := by simp [hab, hzb]
  have hS : S.card = 3 * k := by
    dsimp [S]
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha,
      Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
    dsimp [d, blockSize]
    omega
  have hM (i : Fin d) (hi : i ∈ S) : M i = ENNReal.ofReal (1 - Real.exp (-1)) := by
    have hz : i.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp
      (Finset.mem_erase.mp hi).2).2).1 (Fin.ext h)
    have hia : i.val ≠ k + 1 := fun h => (Finset.mem_erase.mp
      (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
    have hib : i.val ≠ 2 * (k + 1) := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
    have he : blockInterval k 1 i = Ioo 0 1 := by
      simp only [blockInterval, if_neg hz, hia, hib, or_self, if_false]
    rw [show M i = expMeasure 1 (blockInterval k 1 i) from rfl, he]
    exact expMeasure_Ioo_zero_one
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hz : M z = 1 := by simp [M, blockInterval, z]
  have hMa : M a = ENNReal.ofReal (Real.exp (-(k : ℝ))) := by
    simpa [M, blockInterval, a] using expMeasure_Ioi_of_nonneg (Nat.cast_nonneg (α := ℝ) k)
  have hMb : M b = ENNReal.ofReal (Real.exp (-(k : ℝ))) := by
    simpa [M, blockInterval, b] using expMeasure_Ioi_of_nonneg (Nat.cast_nonneg (α := ℝ) k)
  unfold expSamples blockBox
  rw [Measure.pi_pi]
  change (∏ i, M i) = _
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ z),
    ← Finset.prod_erase_mul _ _ ha, ← Finset.prod_erase_mul _ _ hb, hz, hMa, hMb, mul_one]
  change ((∏ i ∈ S, M i) * _ * _) = _
  rw [Finset.prod_congr rfl hM, Finset.prod_const, hS, mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  have hneg : -(k : ℝ) + -(k : ℝ) = -(2 * (k : ℝ)) := by ring
  rw [hneg, ← ENNReal.ofReal_pow (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))),
    ← ENNReal.ofReal_mul (by
      exact pow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))) _)]
  rfl

theorem expSamples_positiveGaps (n : ℕ) : expSamples n (positiveGaps n) = 1 := by
  unfold expSamples positiveGaps
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [Measure.pi_pi]
  simp [expMeasure_Ioi_of_nonneg (a := 0) le_rfl]

theorem expSamples_successAt (n k : ℕ) :
    expSamples n (successAt n k 1) =
      ENNReal.ofReal (1 - (1 - blockProbability k) ^ (n / blockSize k)) := by
  let q := n / blockSize k
  let B := blockBox k 1
  let F (x : Fin n → ℝ) (i : Fin q) (j : Fin (blockSize k)) := x (blockIndex n k i j)
  have hF : Measurable F := by unfold F; fun_prop
  have hset : (successAt n k 1)ᶜ = F ⁻¹' (univ.pi (fun _ => Bᶜ)) := by
    ext x
    simp [successAt, F, B, q]
  have hB : MeasurableSet B := (isOpen_blockBox k 1).measurableSet
  have h := expSamples_block_map (blockIndex n k) (blockIndex_injective n k)
  have hno : expSamples n (successAt n k 1)ᶜ = (expSamples (blockSize k) Bᶜ) ^ q := by
    rw [hset, ← Measure.map_apply hF (MeasurableSet.univ_pi fun _ => hB.compl)]
    unfold F
    rw [h, Measure.pi_pi]
    simp [q]
  rw [measure_compl (isOpen_successAt n k 1).measurableSet (measure_ne_top _ _), measure_univ] at hno
  have hyes : expSamples n (successAt n k 1) = 1 - (expSamples (blockSize k) Bᶜ) ^ q := by
    rw [← hno, ENNReal.sub_sub_cancel ENNReal.one_ne_top (prob_le_one (μ := expSamples n))]
  rw [hyes, measure_compl hB (measure_ne_top _ _), measure_univ]
  change 1 - (1 - expSamples (blockSize k) (blockBox k 1)) ^ q = _
  rw [blockBox_exp_probability, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (blockProbability_pos k).le,
    ← ENNReal.ofReal_pow (sub_nonneg.mpr (blockProbability_le_one k)),
    ← ENNReal.ofReal_sub _ (pow_nonneg (sub_nonneg.mpr (blockProbability_le_one k)) _)]

theorem finite_sample_bound (n k : ℕ) :
    1 - (1 - blockProbability k) ^ (n / (3 * (k + 1))) ≤ probability n k := by
  have hpos : ∀ᵐ g ∂expSamples n, g ∈ positiveGaps n := by
    rw [ae_iff]
    change expSamples n (positiveGaps n)ᶜ = 0
    have hm : MeasurableSet (positiveGaps n) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ioi
    rw [measure_compl hm (measure_ne_top _ _),
      measure_univ, expSamples_positiveGaps n, tsub_self]
  have hsub : expSamples n (successAt n k 1) ≤ expSamples n (successCone n k) := by
    apply measure_mono_ae
    filter_upwards [hpos] with g hg
    intro h
    exact ⟨hg, mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨one_pos, h⟩⟩⟩
  have hb := hsub.trans
    (transfer_clique_cone (isOpen_successCone n k).measurableSet
      (successCone_scale n k) (fun g hg => mem_univ_pi.mp hg.1)
      (fun _ hg e => successCone_clique hg e))
  rw [expSamples_successAt] at hb
  have htop : unitSamples n {x | HasCliqueComponent x k} ≠ ∞ := by
    apply ne_of_lt
    exact (measure_mono (Set.subset_univ _)).trans_lt (by rw [unitSamples_univ]; simp)
  have hreal := ENNReal.toReal_mono htop hb
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr
    (pow_le_one₀ (sub_nonneg.mpr (blockProbability_le_one k))
      (by linarith [blockProbability_pos k])))] at hreal
  exact hreal

end NearestClique

theorem OMA.solution : type_of% @OMA.S_mo_488583.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M _ n k x
    exact NearestClique.clique_iff_closed_choices x
  · intro n k _
    exact NearestClique.finite_sample_bound n k
  · intro k _
    exact NearestClique.clique_limit_of_bound k (fun n => NearestClique.finite_sample_bound n k)
