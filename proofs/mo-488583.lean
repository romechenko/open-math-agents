import OMAStatements.S_mo_488583

open Filter MeasureTheory
open scoped Topology Classical

namespace OMA.MO488583

open OMA.S_mo_488583

private def preference {M : Type*} [Dist M] {n : ℕ} (x : Fin n → M)
    (i j : Fin n) : ℝ ×ₗ Fin n :=
  toLex (dist (x i) (x j), j)

private noncomputable def predecessors {M : Type*} [Dist M] {n : ℕ} (x : Fin n → M)
    (i j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun l => l ≠ i ∧ preference x i l < preference x i j)

private theorem mem_predecessors {M : Type*} [Dist M] {n : ℕ} (x : Fin n → M)
    (i j l : Fin n) :
    l ∈ predecessors x i j ↔ l ≠ i ∧ preference x i l < preference x i j := by
  simp [predecessors]

private theorem chooses_iff_rank {M : Type*} [Dist M] {n : ℕ} (x : Fin n → M)
    (k : ℕ) (i j : Fin n) :
    chooses x k i j ↔ i ≠ j ∧ (predecessors x i j).card < k := by
  classical
  simp only [chooses, predecessors, preference, Prod.Lex.toLex_lt_toLex]

private theorem rank_le_erase {M : Type*} [Dist M] {n : ℕ} (x : Fin n → M)
    (S : Finset (Fin n)) {k : ℕ} (hS : S.card = k + 1) {i j : Fin n}
    (hi : i ∈ S) (hj : j ∈ S) (hji : j ≠ i)
    (hsub : predecessors x i j ⊆ S) :
    (predecessors x i j).card < k := by
  classical
  have hs : predecessors x i j ⊆ S.erase i := by
    intro l hl
    exact Finset.mem_erase.mpr ⟨((mem_predecessors x i j l).mp hl).1, hsub hl⟩
  have hss : predecessors x i j ⊂ S.erase i := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hs, ?_⟩
    intro he
    have hm : j ∈ predecessors x i j :=
      he ▸ Finset.mem_erase.mpr ⟨hji, hj⟩
    exact (lt_irrefl _) ((mem_predecessors x i j j).mp hm).2
  have hc := Finset.card_lt_card hss
  rwa [Finset.card_erase_of_mem hi, hS, Nat.add_sub_cancel] at hc

private theorem not_chosen_of_guard {M : Type*} [Dist M] {n : ℕ} (x : Fin n → M)
    (k : ℕ) (T : Finset (Fin n)) (hT : T.card = k + 1) (i j : Fin n)
    (hguard : ∀ l ∈ T, l ≠ i → preference x i l < preference x i j) :
    ¬ chooses x k i j := by
  classical
  intro hc
  have hle : (T.erase i).card ≤ (predecessors x i j).card := by
    apply Finset.card_le_card
    intro l hl
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hl
    exact (mem_predecessors x i j l).mpr ⟨hne, hguard l hmem hne⟩
  have hmin : k ≤ (T.erase i).card := by
    by_cases hm : i ∈ T
    · simp [Finset.card_erase_of_mem hm, hT]
    · simp [Finset.erase_eq_of_notMem hm, hT]
  exact (not_lt_of_ge (hmin.trans hle)) ((chooses_iff_rank x k i j).mp hc).2

private theorem choices_in_block {M : Type*} [Dist M] {n : ℕ} (x : Fin n → M)
    (S : Finset (Fin n)) {k : ℕ} (hS : S.card = k + 1) (i : Fin n) (hi : i ∈ S)
    (hin : ∀ j, chooses x k i j → j ∈ S) :
    ∀ j, chooses x k i j ↔ j ∈ S ∧ i ≠ j := by
  classical
  intro j
  constructor
  · intro hc
    exact ⟨hin j hc, ((chooses_iff_rank x k i j).mp hc).1⟩
  · rintro ⟨hj, hij⟩
    by_contra hnot
    have hrank : ¬ (predecessors x i j).card < k := fun h =>
      hnot ((chooses_iff_rank x k i j).mpr ⟨hij, h⟩)
    have hout : ∃ l, l ∈ predecessors x i j ∧ l ∉ S := by
      by_contra hno
      push Not at hno
      exact hrank (rank_le_erase x S hS hi hj hij.symm hno)
    obtain ⟨l, hl, hls⟩ := hout
    let outside := (Finset.univ.filter (· ∉ S)).image (preference x i)
    have hlOut : preference x i l ∈ outside :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hls⟩)
    let least := outside.min' ⟨_, hlOut⟩
    have hleast : least ∈ outside := Finset.min'_mem _ _
    obtain ⟨v, hv, hkey⟩ := Finset.mem_image.mp hleast
    have hvs : v ∉ S := (Finset.mem_filter.mp hv).2
    have hvi : v ≠ i := fun h => hvs (h.symm ▸ hi)
    have hvl : preference x i v ≤ preference x i l := by
      rw [hkey]
      exact Finset.min'_le _ _ hlOut
    have hvj : preference x i v < preference x i j :=
      hvl.trans_lt ((mem_predecessors x i j l).mp hl).2
    have hs : predecessors x i v ⊆ (S.erase i).erase j := by
      intro z hz
      have hz' := (mem_predecessors x i v z).mp hz
      have hzs : z ∈ S := by
        by_contra hn
        have hzOut : preference x i z ∈ outside :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
        have hle : least ≤ preference x i z := Finset.min'_le _ _ hzOut
        exact (not_lt_of_ge (hkey.trans_le hle)) hz'.2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨hz'.1, hzs⟩⟩
      intro h
      subst z
      exact (lt_asymm hvj hz'.2)
    have hc := Finset.card_le_card hs
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩),
      Finset.card_erase_of_mem hi, hS, Nat.add_sub_cancel] at hc
    have hk : 0 < k := by
      have hm : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
      have hn := Finset.card_pos.mpr ⟨j, hm⟩
      simpa [Finset.card_erase_of_mem hi, hS] using hn
    exact hvs (hin v ((chooses_iff_rank x k i v).mpr ⟨hvi.symm, by omega⟩))

theorem clique_iff {M : Type*} [Dist M] {n k : ℕ} (x : Fin n → M) :
    HasCliqueComponent x k ↔
      ∃ S : Finset (Fin n), S.card = k + 1 ∧
        (∀ i ∈ S, ∀ j, chooses x k i j ↔ j ∈ S ∧ i ≠ j) ∧
        ∀ j ∉ S, ∀ i ∈ S, ¬ chooses x k j i := by
  constructor
  · rintro ⟨S, hS, _, hboundary⟩
    refine ⟨S, hS, ?_, fun j hj i hi hc => hboundary i hi j hj (Or.inr hc)⟩
    intro i hi
    apply choices_in_block x S hS i hi
    intro j hc
    by_contra hj
    exact hboundary i hi j hj (Or.inl hc)
  · rintro ⟨S, hS, hchoose, hout⟩
    exact ⟨S, hS, fun i hi j hj hij => Or.inl ((hchoose i hi j).mpr ⟨hj, hij⟩),
      fun i hi j hj h => h.elim (fun h' => hj ((hchoose i hi j).mp h').1) (hout j hj i hi)⟩

/-- The guard points protect the central clique even from samples beyond the three blocks. -/
theorem guarded_clique {n k : ℕ} (x : Fin n → ℝ)
    (L C R : Finset (Fin n)) (hL : L.card = k + 1) (hC : C.card = k + 1)
    (hR : R.card = k + 1) (a b c d e f : ℝ)
    (left : ∀ i ∈ L, x i ∈ Set.Icc a b)
    (center : ∀ i ∈ C, x i ∈ Set.Icc c d)
    (right : ∀ i ∈ R, x i ∈ Set.Icc e f)
    (noGap : ∀ i ∉ C, x i ≤ b ∨ e ≤ x i)
    (leftWidth : b - a < c - b) (rightWidth : f - e < e - d)
    (centerLeft : d - c < c - b) (centerRight : d - c < e - d)
    (hle : b < c) (hre : d < e) :
    HasCliqueComponent x k := by
  classical
  apply (clique_iff x).mpr
  have closer {i u v : Fin n} (h : dist (x i) (x u) < dist (x i) (x v)) :
      preference x i u < preference x i v :=
    Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)
  have center_near (i : Fin n) (hi : i ∈ C) (j : Fin n) (hj : j ∈ C)
      (z : Fin n) (hz : z ∉ C) :
      preference x i j < preference x i z := by
    have hxi := center i hi
    have hxj := center j hj
    apply closer
    rw [Real.dist_eq, Real.dist_eq]
    have hdj : |x i - x j| ≤ d - c := abs_le.mpr ⟨by linarith [hxi.1, hxj.2],
      by linarith [hxi.2, hxj.1]⟩
    rcases noGap z hz with hz' | hz'
    · rw [abs_of_nonneg (by linarith [hxi.1] : 0 ≤ x i - x z)]
      linarith [hxi.1]
    · rw [abs_of_nonpos (by linarith [hxi.2] : x i - x z ≤ 0)]
      linarith [hxi.2]
  refine ⟨C, hC, ?_, ?_⟩
  · intro i hi j
    constructor
    · intro hc
      refine ⟨?_, ((chooses_iff_rank x k i j).mp hc).1⟩
      by_contra hj
      exact not_chosen_of_guard x k C hC i j (fun z hz _ => center_near i hi z hz j hj) hc
    · rintro ⟨hj, hij⟩
      refine (chooses_iff_rank x k i j).mpr ⟨hij, rank_le_erase x C hC hi hj hij.symm ?_⟩
      intro z hz
      by_contra hzc
      exact lt_asymm (center_near i hi j hj z hzc) ((mem_predecessors x i j z).mp hz).2
  · intro j hj i hi
    have hxi := center i hi
    rcases noGap j hj with hxj | hxj
    · apply not_chosen_of_guard x k L hL j i
      intro z hz _
      have hxz := left z hz
      apply closer
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith [hxi.1] : x j - x i ≤ 0)]
      apply abs_lt.mpr
      constructor <;> linarith [hxi.1, hxz.1, hxz.2]
    · apply not_chosen_of_guard x k R hR j i
      intro z hz _
      have hxz := right z hz
      apply closer
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith [hxi.2] : 0 ≤ x j - x i)]
      apply abs_lt.mpr
      constructor <;> linarith [hxi.2, hxz.1, hxz.2]

end OMA.MO488583

namespace OMA.MO488583

open OMA.S_mo_488583

private def segment {n : ℕ} (start count : ℕ) (h : start + count ≤ n) : Finset (Fin n) :=
  Finset.univ.map
    ⟨fun i : Fin count => ⟨start + i.val, by omega⟩, by
      intro i j hij
      apply Fin.ext
      have he := congrArg Fin.val hij
      dsimp only at he
      omega⟩

private theorem segment_card {n : ℕ} (start count : ℕ) (h : start + count ≤ n) :
    (segment start count h).card = count := by
  simp [segment]

private theorem mem_segment {n : ℕ} (start count : ℕ) (h : start + count ≤ n) (i : Fin n) :
    i ∈ segment start count h ↔ start ≤ i.val ∧ i.val < start + count := by
  unfold segment
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j, _, hj⟩
    have he := congrArg Fin.val hj
    change start + j.val = i.val at he
    omega
  · rintro ⟨hl, hu⟩
    refine ⟨⟨i.val - start, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
    change start + (i.val - start) = i.val
    omega

private def sampleAt {n : ℕ} (x : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then x ⟨i, h⟩ else 0

private theorem sample_span (x : ℕ → ℝ) (a k : ℕ) (s : ℝ)
    (small : ∀ j < k, x (a + j + 1) - x (a + j) ≤ s) :
    x (a + k) - x a ≤ (k : ℝ) * s := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := ih (fun j hj => small j (Nat.lt_succ_of_lt hj))
    have hs := small k (Nat.lt_succ_self k)
    rw [← Nat.add_assoc]
    push_cast
    linarith

theorem sorted_three_blocks {n k start : ℕ} (x : Fin n → ℝ)
    (hmono : Monotone x) (hroom : start + 3 * (k + 1) ≤ n) (s : ℝ) (hs : 0 ≤ s)
    (small : ∀ g < 3, ∀ j < k,
      sampleAt x (start + g * (k + 1) + j + 1) -
        sampleAt x (start + g * (k + 1) + j) ≤ s)
    (large : ∀ g < 2,
      (k : ℝ) * s < sampleAt x (start + (g + 1) * (k + 1)) -
        sampleAt x (start + g * (k + 1) + k)) :
    HasCliqueComponent x k := by
  let a := start
  let b := start + (k + 1)
  let c := start + 2 * (k + 1)
  have ha : a + (k + 1) ≤ n := by dsimp [a]; omega
  have hb : b + (k + 1) ≤ n := by dsimp [b]; omega
  have hc : c + (k + 1) ≤ n := by dsimp [c]; omega
  have hpos (p q : ℕ) (hp : p < n) (hq : q < n) (h : p ≤ q) :
      sampleAt x p ≤ sampleAt x q := by
    simpa only [sampleAt, dif_pos hp, dif_pos hq] using hmono (show (⟨p, hp⟩ : Fin n) ≤ ⟨q, hq⟩ from h)
  have hin (p : ℕ) (hp : p + (k + 1) ≤ n) (i : Fin n) (hi : i ∈ segment p (k + 1) hp) :
      x i ∈ Set.Icc (sampleAt x p) (sampleAt x (p + k)) := by
    have hh := (mem_segment p (k + 1) hp i).mp hi
    have he : sampleAt x i.val = x i := by simp [sampleAt, i.isLt]
    rw [← he]
    exact ⟨hpos _ _ (by omega) i.isLt hh.1, hpos _ _ i.isLt (by omega) (by omega)⟩
  have wa : sampleAt x (a + k) - sampleAt x a ≤ (k : ℝ) * s :=
    sample_span (sampleAt x) a k s (fun j hj => by simpa [a] using small 0 (by decide) j hj)
  have wb : sampleAt x (b + k) - sampleAt x b ≤ (k : ℝ) * s :=
    sample_span (sampleAt x) b k s (fun j hj => by simpa [b] using small 1 (by decide) j hj)
  have wc : sampleAt x (c + k) - sampleAt x c ≤ (k : ℝ) * s :=
    sample_span (sampleAt x) c k s (fun j hj => by simpa [c] using small 2 (by decide) j hj)
  have gab : (k : ℝ) * s < sampleAt x b - sampleAt x (a + k) := by
    simpa [a, b] using large 0 (by decide)
  have gbc : (k : ℝ) * s < sampleAt x c - sampleAt x (b + k) := by
    simpa [b, c] using large 1 (by decide)
  have hnn : 0 ≤ (k : ℝ) * s := mul_nonneg (by positivity) hs
  apply guarded_clique x (segment a (k + 1) ha) (segment b (k + 1) hb) (segment c (k + 1) hc)
    (segment_card a _ ha) (segment_card b _ hb) (segment_card c _ hc)
    (sampleAt x a) (sampleAt x (a + k)) (sampleAt x b) (sampleAt x (b + k))
    (sampleAt x c) (sampleAt x (c + k)) (hin a ha) (hin b hb) (hin c hc)
  · intro i hi
    have hout : ¬ (b ≤ i.val ∧ i.val < b + (k + 1)) :=
      fun hh => hi ((mem_segment b (k + 1) hb i).mpr hh)
    have he : sampleAt x i.val = x i := by simp [sampleAt, i.isLt]
    rw [← he]
    simp only [not_and_or, not_le, not_lt] at hout
    rcases hout with hleft | hright
    · exact Or.inl (hpos _ _ i.isLt (by omega) (by dsimp [a, b] at *; omega))
    · exact Or.inr (hpos _ _ (by omega) i.isLt (by dsimp [b, c] at *; omega))
  · exact wa.trans_lt gab
  · exact wc.trans_lt gbc
  · exact wb.trans_lt gab
  · exact wb.trans_lt gbc
  · linarith
  · linarith

end OMA.MO488583

namespace OMA.MO488583

open OMA.S_mo_488583

private theorem affine_dist (a b u v : ℝ) (ha : 0 ≤ a) :
    dist (a * u + b) (a * v + b) = a * dist u v := by
  rw [Real.dist_eq, Real.dist_eq, show a * u + b - (a * v + b) = a * (u - v) by ring,
    abs_mul, abs_of_nonneg ha]

theorem choices_affine {n k : ℕ} (x : Fin n → ℝ) (a b : ℝ) (ha : 0 < a) (i j : Fin n) :
    chooses (fun z => a * x z + b) k i j ↔ chooses x k i j := by
  classical
  have hf : (Finset.univ.filter fun l : Fin n =>
      l ≠ i ∧ (dist (a * x i + b) (a * x l + b) < dist (a * x i + b) (a * x j + b) ∨
        (dist (a * x i + b) (a * x l + b) = dist (a * x i + b) (a * x j + b) ∧ l < j))) =
      Finset.univ.filter fun l : Fin n =>
        l ≠ i ∧ (dist (x i) (x l) < dist (x i) (x j) ∨
          (dist (x i) (x l) = dist (x i) (x j) ∧ l < j)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, affine_dist _ _ _ _ ha.le,
      mul_lt_mul_iff_right₀ ha, mul_right_inj' ha.ne']
  simpa only [chooses, hf]

theorem clique_affine {n k : ℕ} (x : Fin n → ℝ) (a b : ℝ) (ha : 0 < a) :
    HasCliqueComponent (fun z => a * x z + b) k ↔ HasCliqueComponent x k := by
  simp only [HasCliqueComponent, adjacent, choices_affine x a b ha]

end OMA.MO488583

open scoped BigOperators

namespace OMA.MO488583

open OMA.S_mo_488583

private def gapAt {n : ℕ} (gap : Fin (n + 1) → ℝ) (j : ℕ) : ℝ :=
  if hj : j < n + 1 then gap ⟨j, hj⟩ else 0

def cumulative {n : ℕ} (gap : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.range (i.val + 1), gapAt gap j

private theorem cumulative_monotone {n : ℕ} (gap : Fin (n + 1) → ℝ)
    (hn : ∀ j, 0 ≤ gap j) : Monotone (cumulative gap) := by
  intro i j hij
  unfold cumulative
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
  intro z _ _
  unfold gapAt
  split_ifs with hz
  · exact hn _
  · exact le_rfl

private theorem cumulative_step {n : ℕ} (gap : Fin (n + 1) → ℝ) {p : ℕ}
    (hp : p + 1 < n) :
    sampleAt (cumulative gap) (p + 1) - sampleAt (cumulative gap) p = gapAt gap (p + 1) := by
  have hp' : p < n := by omega
  simp only [sampleAt, dif_pos hp, dif_pos hp', cumulative, Finset.sum_range_succ]
  ring

theorem clique_of_cumulative_block {n k start : ℕ} (gap : Fin (n + 1) → ℝ)
    (hn : ∀ j, 0 ≤ gap j) (hroom : start + 3 * (k + 1) ≤ n) (s : ℝ) (hs : 0 ≤ s)
    (small : ∀ g < 3, ∀ j < k, gapAt gap (start + g * (k + 1) + j + 1) ≤ s)
    (large : ∀ g < 2, (k : ℝ) * s < gapAt gap (start + (g + 1) * (k + 1))) :
    HasCliqueComponent (cumulative gap) k := by
  apply sorted_three_blocks _ (cumulative_monotone gap hn) hroom s hs
  · intro g hg j hj
    have hp : start + g * (k + 1) + j + 1 < n := by
      have hm := Nat.mul_le_mul_right (k + 1) (show g ≤ 2 by omega)
      omega
    rw [cumulative_step gap hp]
    exact small g hg j hj
  · intro g hg
    have hp : start + g * (k + 1) + k + 1 < n := by
      have hm := Nat.mul_le_mul_right (k + 1) (show g ≤ 1 by omega)
      omega
    rw [show start + (g + 1) * (k + 1) = start + g * (k + 1) + k + 1 by ring]
    rw [cumulative_step gap hp]
    rw [← show start + (g + 1) * (k + 1) = start + g * (k + 1) + k + 1 by ring]
    exact large g hg

noncomputable def normalizedCumulative {n : ℕ} (gap : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  (∑ j, gap j)⁻¹ * cumulative gap i

theorem normalize_preserves_clique {n k : ℕ} (gap : Fin (n + 1) → ℝ)
    (hg : 0 < ∑ j, gap j) :
    HasCliqueComponent (normalizedCumulative gap) k ↔ HasCliqueComponent (cumulative gap) k := by
  change HasCliqueComponent (fun z => (∑ j, gap j)⁻¹ * cumulative gap z) k ↔ _
  simpa only [add_zero] using
    (clique_affine (k := k) (cumulative gap) (∑ j, gap j)⁻¹ 0 (inv_pos.mpr hg))

end OMA.MO488583

open Filter MeasureTheory
open scoped Topology

namespace OMA.MO488583

open OMA.S_mo_488583

theorem probability_le_one (n k : ℕ) : probability n k ≤ 1 := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply, Real.volume_Icc]⟩
  have : IsProbabilityMeasure (unitSamples n) := by
    unfold unitSamples
    infer_instance
  have h : unitSamples n {x | HasCliqueComponent x k} ≤ 1 := by
    simpa only [measure_univ] using
      (measure_mono (μ := unitSamples n) (Set.subset_univ {x | HasCliqueComponent x k}))
  simpa [probability] using ENNReal.toReal_mono ENNReal.one_ne_top h

theorem limit_of_bound
    (bound : ∀ n k : ℕ, 0 < k →
      1 - (1 - blockProbability k) ^ (n / (3 * (k + 1))) ≤ probability n k) :
    ∀ k : ℕ, 0 < k → Tendsto (fun n => probability n k) atTop (𝓝 1) := by
  intro k hk
  have hbase : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hbase' : 1 - Real.exp (-1) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  have hb : 0 < blockProbability k := by
    unfold blockProbability
    exact mul_pos (pow_pos hbase _) (Real.exp_pos _)
  have hb' : blockProbability k ≤ 1 := by
    unfold blockProbability
    refine mul_le_one₀ (pow_le_one₀ hbase.le hbase') (Real.exp_pos _).le ?_
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr hb') (sub_lt_self 1 hb)
  have hd : Tendsto (fun n : ℕ => n / (3 * (k + 1))) atTop atTop :=
    Nat.tendsto_div_const_atTop (by positivity)
  have hl : Tendsto (fun n : ℕ => 1 - (1 - blockProbability k) ^ (n / (3 * (k + 1))))
      atTop (𝓝 1) := by
    simpa only [Function.comp_apply, sub_zero] using tendsto_const_nhds.sub (hpow.comp hd)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n => bound n k hk) (fun n => probability_le_one n k)

end OMA.MO488583

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace OMA.MO488583

open OMA.S_mo_488583

private abbrev Block (k : ℕ) := (Fin (3 * k) ⊕ Fin 2) → ℝ

private noncomputable def blockLaw (k : ℕ) : Measure (Block k) :=
  Measure.pi (fun _ => expMeasure 1)

private def successful (k : ℕ) : Set (Block k) :=
  Set.pi Set.univ (Sum.elim (fun _ : Fin (3 * k) => Set.Iic (1 : ℝ))
    (fun _ : Fin 2 => Set.Ioi (k : ℝ)))

private theorem block_isProbability (k : ℕ) : IsProbabilityMeasure (blockLaw k) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold blockLaw
  infer_instance

private theorem measurable_successful (k : ℕ) : MeasurableSet (successful k) := by
  unfold successful
  apply MeasurableSet.pi (Set.to_countable _)
  rintro (i | i) _ <;> simp only [Sum.elim_inl, Sum.elim_inr]
  · exact measurableSet_Iic
  · exact measurableSet_Ioi

private theorem exponential_Iic (y : ℝ) (hy : 0 ≤ y) :
    ((expMeasure 1) (Set.Iic y)).toReal = 1 - Real.exp (-y) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have h := cdf_expMeasure_eq (r := 1) zero_lt_one y
  rwa [cdf_eq_real, measureReal_def, if_pos hy, one_mul] at h

private theorem prob_compl {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) (hs : MeasurableSet s) :
    (μ sᶜ).toReal = 1 - (μ s).toReal := by
  have hle : μ s ≤ 1 := by
    simpa only [measure_univ] using measure_mono (μ := μ) (Set.subset_univ s)
  rw [measure_compl hs (measure_ne_top μ s), measure_univ, ENNReal.toReal_sub_of_le hle]
  · rfl
  · exact ENNReal.one_ne_top

theorem single_block_probability (k : ℕ) :
    ((blockLaw k) (successful k)).toReal = blockProbability k := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have htail : ((expMeasure 1) (Set.Ioi (k : ℝ))).toReal = Real.exp (-(k : ℝ)) := by
    rw [← Set.compl_Iic, prob_compl _ _ measurableSet_Iic, exponential_Iic _ (by positivity)]
    ring
  unfold blockLaw successful blockProbability
  rw [Measure.pi_pi, ENNReal.toReal_prod, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, exponential_Iic 1 zero_le_one, htail,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.exp_nat_mul]
  push_cast
  congr 2
  ring

theorem some_block_probability (m k : ℕ) :
    ((Measure.pi (ι := Fin m) (fun _ => blockLaw k))
      (Set.pi Set.univ (fun _ : Fin m => (successful k)ᶜ))ᶜ).toReal =
    1 - (1 - blockProbability k) ^ m := by
  have : IsProbabilityMeasure (blockLaw k) := block_isProbability k
  have hs : MeasurableSet (Set.pi Set.univ (fun _ : Fin m => (successful k)ᶜ)) :=
    MeasurableSet.pi (Set.to_countable _) (fun _ _ => (measurable_successful k).compl)
  rw [prob_compl _ _ hs, Measure.pi_pi, ENNReal.toReal_prod]
  simp [prob_compl _ _ (measurable_successful k), single_block_probability]

end OMA.MO488583

open MeasureTheory
open scoped Classical

namespace OMA.MO488583

open OMA.S_mo_488583

private theorem measurable_preference {n : ℕ} (i j l : Fin n) :
    Measurable fun x : Fin n → ℝ => l ∈ predecessors x i j := by
  have hd (p : Fin n) : Measurable fun x : Fin n → ℝ => dist (x i) (x p) :=
    (measurable_pi_apply i).dist (measurable_pi_apply p)
  simp only [mem_predecessors, preference, Prod.Lex.toLex_lt_toLex]
  exact measurable_const.and (((hd l).lt (hd j)).or (((hd l).eq (hd j)).and measurable_const))

theorem measurable_chooses {n : ℕ} (k : ℕ) (i j : Fin n) :
    Measurable fun x : Fin n → ℝ => chooses x k i j := by
  have he (x : Fin n → ℝ) : chooses x k i j ↔
      i ≠ j ∧ ∃ T : Finset (Fin n), T.card < k ∧ ∀ l, l ∈ predecessors x i j → l ∈ T := by
    rw [chooses_iff_rank x k i j]
    apply and_congr_right
    intro _
    constructor
    · intro h
      exact ⟨_, h, fun _ hl => hl⟩
    · rintro ⟨T, hT, hsub⟩
      exact (Finset.card_le_card hsub).trans_lt hT
  simp_rw [he]
  refine measurable_const.and (Measurable.exists (fun T : Finset (Fin n) => ?_))
  exact measurable_const.and (Measurable.forall fun l =>
    (measurable_preference i j l).imp measurable_const)

theorem measurable_clique {n : ℕ} (k : ℕ) :
    MeasurableSet {x : Fin n → ℝ | HasCliqueComponent x k} := by
  have ha (i j : Fin n) : Measurable fun x : Fin n → ℝ => adjacent x k i j :=
    (measurable_chooses k i j).or (measurable_chooses k j i)
  apply Measurable.setOf
  unfold HasCliqueComponent
  refine Measurable.exists (fun S : Finset (Fin n) => measurable_const.and ?_)
  apply Measurable.and
  · exact Measurable.forall fun i => measurable_const.imp (Measurable.forall fun j =>
      measurable_const.imp (measurable_const.imp (ha i j)))
  · exact Measurable.forall fun i => measurable_const.imp (Measurable.forall fun j =>
      measurable_const.imp (ha i j).not)

end OMA.MO488583

open MeasureTheory
open scoped Classical

namespace OMA.MO488583

private theorem measurePreserving_coordinate_embedding {ι κ X : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (e : ι ↪ κ) :
    MeasurePreserving (fun (x : κ → X) (i : ι) => x (e i))
      (Measure.pi (fun _ : κ => μ)) (Measure.pi (fun _ : ι => μ)) := by
  let p : κ → Prop := (· ∈ Set.range e)
  let : Fintype (Subtype p) := Subtype.fintype p
  let f : ι ≃ Subtype p := Equiv.ofInjective e e.injective
  have hsplit := measurePreserving_piEquivPiSubtypeProd (fun _ : κ => μ) p
  have hfst : MeasurePreserving Prod.fst
      ((Measure.pi (fun _ : Subtype p => μ)).prod (Measure.pi (fun _ : {j // ¬p j} => μ)))
      (Measure.pi (fun _ : Subtype p => μ)) := measurePreserving_fst
  have hindex := measurePreserving_piCongrLeft (fun _ : ι => μ) f.symm
  have he : ((MeasurableEquiv.piCongrLeft (fun _ : ι => X) f.symm : (Subtype p → X) → (ι → X)) ∘
      Prod.fst ∘ MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => X) p) =
      fun (x : κ → X) (i : ι) => x (e i) := by
    funext x i
    change MeasurableEquiv.piCongrLeft (fun _ : ι => X) f.symm
      (fun j : Subtype p => x j.val) i = x (e i)
    have hval : (f i).val = e i := rfl
    simpa only [Equiv.symm_apply_apply, hval] using
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => X) f.symm (fun j : Subtype p => x j.val) (f i)
  rw [← he]
  exact hindex.comp (hfst.comp hsplit)

private def withinBlock (k : ℕ) : (Fin (3 * k) ⊕ Fin 2) ↪ Fin (3 * (k + 1)) where
  toFun := Sum.elim
    (fun j =>
      let p := (finProdFinEquiv (m := 3) (n := k)).symm j
      finProdFinEquiv (p.1, p.2.castSucc))
    (fun j => finProdFinEquiv (Fin.castLE (by decide : 2 ≤ 3) j, Fin.last k))
  inj' := by
    intro u v h
    rcases u with u | u <;> rcases v with v | v
    · apply congrArg Sum.inl
      apply (finProdFinEquiv (m := 3) (n := k)).symm.injective
      have hp := (finProdFinEquiv (m := 3) (n := k + 1)).injective h
      apply Prod.ext
      · exact congrArg (fun p : Fin 3 × Fin (k + 1) => p.1) hp
      · exact Fin.ext (congrArg (fun p : Fin 3 × Fin (k + 1) => p.2.val) hp)
    · have he := congrArg Prod.snd (finProdFinEquiv.injective h)
      exact (Fin.castSucc_ne_last _ he).elim
    · have he := congrArg Prod.snd (finProdFinEquiv.injective h)
      exact (Fin.castSucc_ne_last _ he.symm).elim
    · apply congrArg Sum.inr
      apply Fin.ext
      exact congrArg (fun p : Fin 3 × Fin (k + 1) => p.1.val) (finProdFinEquiv.injective h)

private def blockGapIndex (n k : ℕ) :
    (Fin (n / (3 * (k + 1))) × (Fin (3 * k) ⊕ Fin 2)) ↪ Fin (n + 1) :=
  (Function.Embedding.prodMap (Function.Embedding.refl _) (withinBlock k)).trans
    (finProdFinEquiv.toEmbedding.trans
      ((Fin.castLEEmb (Nat.div_mul_le_self n (3 * (k + 1)))).trans (Fin.succEmb n)))

theorem measurePreserving_blockGapIndex (n k : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (x : Fin (n + 1) → ℝ) i => x (blockGapIndex n k i))
      (Measure.pi (fun _ => μ)) (Measure.pi (fun _ => μ)) :=
  measurePreserving_coordinate_embedding μ (blockGapIndex n k)

end OMA.MO488583

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace OMA.MO488583

open OMA.S_mo_488583

private abbrev Window (k : ℕ) := Fin (3 * k) ⊕ Fin 2

private def windowRange (k : ℕ) (j : Window k) : Set ℝ :=
  Sum.elim (fun _ => Set.Iic 1) (fun _ => Set.Ioi (k : ℝ)) j

private def flatBlock (m k : ℕ) (b : Fin m) : Set (Fin m × Window k → ℝ) :=
  {x | (fun j => x (b, j)) ∈ successful k}

theorem flat_block_probability (m k : ℕ) :
    ((Measure.pi (fun _ : Fin m × Window k => expMeasure 1))
      {x | ∃ b : Fin m, x ∈ flatBlock m k b}).toReal =
    1 - (1 - blockProbability k) ^ m := by
  let μ := Measure.pi (fun _ : Fin m × Window k => expMeasure 1)
  let p := blockLaw k (successful k)
  let B := flatBlock m k
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hB (b : Fin m) : MeasurableSet (B b) :=
    (measurable_successful k).preimage (measurable_pi_lambda _ (fun j => measurable_pi_apply (b, j)))
  have hprod (S : Finset (Fin m)) : μ (⋂ b ∈ S, B b) = ∏ _ ∈ S, p := by
    let R (i : Fin m × Window k) : Set ℝ := if i.1 ∈ S then windowRange k i.2 else Set.univ
    have he : (⋂ b ∈ S, B b) = Set.univ.pi R := by
      ext x
      simp only [Set.mem_iInter, Set.mem_pi, Set.mem_univ, true_implies]
      change (∀ b ∈ S, ∀ j ∈ (Set.univ : Set (Window k)), x (b, j) ∈ windowRange k j) ↔ _
      simp only [Set.mem_univ, true_implies]
      constructor
      · rintro h ⟨b, j⟩
        by_cases hb : b ∈ S
        · simpa [R, hb] using h b hb j
        · simp [R, hb]
      · intro h b hb j
        simpa [R, hb] using h (b, j)
    rw [he]
    change (Measure.pi (fun _ : Fin m × Window k => expMeasure 1)) (Set.univ.pi R) = _
    rw [Measure.pi_pi, Fintype.prod_prod_type]
    calc
      _ = ∏ b : Fin m, if b ∈ S then p else 1 := by
        refine Finset.prod_congr rfl fun b _ => ?_
        by_cases hb : b ∈ S
        · simp [R, hb, p, blockLaw, successful, windowRange, Measure.pi_pi]
        · simp [R, hb]
      _ = ∏ _ ∈ S, p := by rw [← Finset.prod_filter]; simp
  have hsingle (b : Fin m) : μ (B b) = p := by
    simpa using hprod {b}
  have hind : iIndepSet B μ := (iIndepSet_iff_meas_biInter hB).mpr (fun S => by
    rw [hprod]
    exact Finset.prod_congr rfl fun b _ => (hsingle b).symm)
  have hcompl : μ (⋂ b ∈ (Finset.univ : Finset (Fin m)), (B b)ᶜ) =
      ∏ b : Fin m, μ ((B b)ᶜ) :=
    (iIndepSet_iff B μ).mp hind Finset.univ (fun b _ =>
      (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (B b))).compl)
  let C := ⋂ b ∈ (Finset.univ : Finset (Fin m)), (B b)ᶜ
  have hC : MeasurableSet C :=
    MeasurableSet.biInter (Set.to_countable _) (fun b _ => (hB b).compl)
  have he : {x | ∃ b : Fin m, x ∈ flatBlock m k b} = Cᶜ := by
    ext x
    simp [C, B]
  rw [he, prob_compl μ C hC, hcompl, ENNReal.toReal_prod]
  simp [prob_compl μ _ (hB _), hsingle, p, single_block_probability]

end OMA.MO488583

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators

namespace OMA.MO488583

open OMA.S_mo_488583

private theorem gapIndex_small {n k : ℕ} (b : Fin (n / (3 * (k + 1))))
    (g : Fin 3) (j : Fin k) :
    (blockGapIndex n k (b, Sum.inl (finProdFinEquiv (g, j)))).val =
      b.val * (3 * (k + 1)) + g.val * (k + 1) + j.val + 1 := by
  let u := (finProdFinEquiv (m := 3) (n := k)).symm (finProdFinEquiv (g, j))
  change (finProdFinEquiv (b, finProdFinEquiv (u.1, u.2.castSucc))).val + 1 = _
  have hu : u = (g, j) := Equiv.symm_apply_apply _ _
  rw [hu]
  simp [finProdFinEquiv] <;> ring

private theorem gapIndex_large {n k : ℕ} (b : Fin (n / (3 * (k + 1)))) (g : Fin 2) :
    (blockGapIndex n k (b, Sum.inr g)).val =
      b.val * (3 * (k + 1)) + (g.val + 1) * (k + 1) := by
  change (finProdFinEquiv (b, finProdFinEquiv (Fin.castLE (by decide : 2 ≤ 3) g, Fin.last k))).val + 1 = _
  simp [finProdFinEquiv] <;> ring

private theorem ae_exponential_pos : ∀ᵐ z ∂expMeasure 1, 0 < z := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  apply ae_iff.mpr
  have h : ((expMeasure 1) (Set.Iic (0 : ℝ))).toReal = 0 := by
    rw [exponential_Iic _ le_rfl]
    simp
  have hz : (expMeasure 1) (Set.Iic (0 : ℝ)) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right (measure_ne_top _ _)
  simp only [not_lt]
  exact hz

theorem bound_for_exponential_gaps (n k : ℕ) :
    1 - (1 - blockProbability k) ^ (n / (3 * (k + 1))) ≤
      ((Measure.pi (fun _ : Fin (n + 1) => expMeasure 1))
        {gap | HasCliqueComponent (normalizedCumulative gap) k}).toReal := by
  let m := n / (3 * (k + 1))
  let μ := Measure.pi (fun _ : Fin (n + 1) => expMeasure 1)
  let ν := Measure.pi (fun _ : Fin m × Window k => expMeasure 1)
  let G : Set (Fin m × Window k → ℝ) := {x | ∃ b : Fin m, x ∈ flatBlock m k b}
  let coord (x : Fin (n + 1) → ℝ) (i : Fin m × Window k) := x (blockGapIndex n k i)
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hmap : MeasurePreserving coord μ ν := measurePreserving_blockGapIndex n k _
  have hG : MeasurableSet G := by
    apply Measurable.setOf
    apply Measurable.exists
    intro b
    exact ((measurable_successful k).preimage
      (measurable_pi_lambda _ (fun j => measurable_pi_apply (b, j)))).mem
  have hpre : μ (coord ⁻¹' G) = ν G := by
    rw [← hmap.map_eq, Measure.map_apply hmap.measurable hG]
  have hp : ∀ᵐ gap ∂μ, ∀ i : Fin (n + 1), 0 < gap i := by
    apply ae_all_iff.mpr
    intro i
    have hi : MeasurePreserving (Function.eval i) μ (expMeasure 1) :=
      measurePreserving_eval _ _
    have hpos := ae_exponential_pos
    rw [← hi.map_eq] at hpos
    exact (ae_map_iff hi.measurable.aemeasurable measurableSet_Ioi).mp hpos
  have hsub : (coord ⁻¹' G) ≤ᵐ[μ] {gap | HasCliqueComponent (normalizedCumulative gap) k} := by
    filter_upwards [hp] with gap hgap hsuccess
    obtain ⟨b, hb⟩ := hsuccess
    let start := b.val * (3 * (k + 1))
    have hroom : start + 3 * (k + 1) ≤ n := by
      dsimp [start]
      calc
        _ = (b.val + 1) * (3 * (k + 1)) := by ring
        _ ≤ m * (3 * (k + 1)) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt b.isLt)
        _ ≤ n := Nat.div_mul_le_self _ _
    have htotal : 0 < ∑ i, gap i := Finset.sum_pos (fun i _ => hgap i) ⟨0, Finset.mem_univ _⟩
    apply (normalize_preserves_clique gap htotal).mpr
    apply clique_of_cumulative_block gap (fun i => (hgap i).le) hroom 1 zero_le_one
    · intro g hg j hj
      let i : Window k := Sum.inl (finProdFinEquiv (⟨g, hg⟩, ⟨j, hj⟩))
      have hv := hb i (Set.mem_univ i)
      have hidx : (blockGapIndex n k (b, i)).val = start + g * (k + 1) + j + 1 :=
        gapIndex_small b ⟨g, hg⟩ ⟨j, hj⟩
      rw [← hidx]
      simpa [gapAt, (blockGapIndex n k (b, i)).isLt, i, coord] using hv
    · intro g hg
      let i : Window k := Sum.inr ⟨g, hg⟩
      have hv := hb i (Set.mem_univ i)
      have hidx : (blockGapIndex n k (b, i)).val = start + (g + 1) * (k + 1) :=
        gapIndex_large b ⟨g, hg⟩
      rw [← hidx]
      simpa [gapAt, (blockGapIndex n k (b, i)).isLt, i, coord] using hv
  rw [← flat_block_probability m k, ← hpre]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)

end OMA.MO488583

open scoped Classical

namespace OMA.MO488583

open OMA.S_mo_488583

def NoDistanceTies {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ i j l, j ≠ i → l ≠ i → j ≠ l → dist (x i) (x j) ≠ dist (x i) (x l)

private theorem choices_relabel {n k : ℕ} (x : Fin n → ℝ) (h : NoDistanceTies x)
    (e : Equiv.Perm (Fin n)) (i j : Fin n) :
    chooses (x ∘ e) k i j ↔ chooses x k (e i) (e j) := by
  by_cases hij : i = j
  · subst j
    simp [chooses]
  have hmem (l : Fin n) : l ∈ predecessors (x ∘ e) i j ↔
      e l ∈ predecessors x (e i) (e j) := by
    by_cases hli : l = i
    · subst l
      simp [mem_predecessors]
    by_cases hlj : l = j
    · subst l
      simp [mem_predecessors]
    have hn := h (e i) (e l) (e j) (e.injective.ne hli) (e.injective.ne (Ne.symm hij))
      (e.injective.ne hlj)
    simp [mem_predecessors, preference, Prod.Lex.toLex_lt_toLex, hli, hn]
  have he : (predecessors (x ∘ e) i j).map e.toEmbedding =
      predecessors x (e i) (e j) := by
    ext v
    rw [Finset.mem_map_equiv, hmem, Equiv.apply_symm_apply]
  rw [chooses_iff_rank, chooses_iff_rank, ← he, Finset.card_map]
  simp

private theorem component_transport {n k : ℕ} (x y : Fin n → ℝ) (e : Equiv.Perm (Fin n))
    (he : ∀ i j, chooses x k i j ↔ chooses y k (e i) (e j)) :
    HasCliqueComponent x k → HasCliqueComponent y k := by
  rintro ⟨S, hS, hclique, hboundary⟩
  have ha (i j : Fin n) : adjacent x k i j ↔ adjacent y k (e i) (e j) :=
    or_congr (he i j) (he j i)
  refine ⟨S.map e.toEmbedding, by simpa only [Finset.card_map], ?_, ?_⟩
  · intro i hi j hj hij
    rw [Finset.mem_map_equiv] at hi hj
    have hc := hclique (e.symm i) hi (e.symm j) hj (e.symm.injective.ne hij)
    simpa only [Equiv.apply_symm_apply] using (ha (e.symm i) (e.symm j)).mp hc
  · intro i hi j hj hc
    rw [Finset.mem_map_equiv] at hi hj
    apply hboundary (e.symm i) hi (e.symm j) hj
    apply (ha (e.symm i) (e.symm j)).mpr
    simpa only [Equiv.apply_symm_apply] using hc

theorem clique_relabel {n k : ℕ} (x : Fin n → ℝ) (h : NoDistanceTies x)
    (e : Equiv.Perm (Fin n)) :
    HasCliqueComponent (x ∘ e) k ↔ HasCliqueComponent x k := by
  refine ⟨component_transport _ _ e (choices_relabel x h e), component_transport _ _ e.symm ?_⟩
  intro i j
  simpa only [Equiv.apply_symm_apply] using
    (choices_relabel (k := k) x h e (e.symm i) (e.symm j)).symm

end OMA.MO488583

open Filter MeasureTheory
open scoped Classical

namespace OMA.MO488583

open OMA.S_mo_488583

private noncomputable abbrev unitLaw : Measure ℝ := volume.restrict (Set.Icc 0 1)

private theorem ae_avoid_coordinate_graph {n : ℕ} (μ : Measure ℝ)
    [IsFiniteMeasure μ] [NullSingletonClass μ] (l : Fin (n + 1))
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin (n + 1) => μ), x l ≠ f (fun j => x (l.succAbove j)) := by
  let ν : Measure (Fin n → ℝ) := Measure.pi (fun _ => μ)
  have hm := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) l
  have hs : MeasurableSet {z : ℝ × (Fin n → ℝ) | z.1 ≠ f z.2} :=
    (measurable_fst.eq (hf.comp measurable_snd)).not.setOf
  have ha : ∀ᵐ z ∂μ.prod ν, z.1 ≠ f z.2 := by
    apply (Measure.ae_prod_iff_ae_ae hs).mpr
    apply (Measure.ae_ae_comm hs).mpr
    exact ae_of_all _ fun y => μ.ae_ne (f y)
  exact hm.quasiMeasurePreserving.ae ha

theorem ae_uniform_injective (n : ℕ) :
    ∀ᵐ x ∂unitSamples n, Function.Injective x := by
  cases n with
  | zero => exact ae_of_all _ fun x => Function.injective_of_subsingleton x
  | succ n =>
    have h (i l : Fin (n + 1)) (hil : i ≠ l) :
        ∀ᵐ x ∂unitSamples (n + 1), x l ≠ x i := by
      obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hil
      exact ae_avoid_coordinate_graph unitLaw l (fun y => y i') (measurable_pi_apply i')
    have hh (i l : Fin (n + 1)) : ∀ᵐ x ∂unitSamples (n + 1), i ≠ l → x l ≠ x i := by
      by_cases he : i = l
      · exact ae_of_all _ fun _ hn => (hn he).elim
      · exact (h i l he).mono fun _ hx _ => hx
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hh i)] with x hx i l he
    by_contra hne
    exact hx i l hne he.symm

theorem ae_uniform_no_distance_ties (n : ℕ) :
    ∀ᵐ x ∂unitSamples n, NoDistanceTies x := by
  cases n with
  | zero => exact ae_of_all _ fun _ i => Fin.elim0 i
  | succ n =>
    have h (i j l : Fin (n + 1)) (hil : i ≠ l) (hjl : j ≠ l) :
        ∀ᵐ x ∂unitSamples (n + 1), dist (x i) (x j) ≠ dist (x i) (x l) := by
      obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hil
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjl
      have h₁ := ae_avoid_coordinate_graph unitLaw l (fun y => y j') (measurable_pi_apply j')
      have h₂ := ae_avoid_coordinate_graph unitLaw l (fun y => 2 * y i' - y j') (by fun_prop)
      filter_upwards [h₁, h₂] with x h₁ h₂ he
      rw [Real.dist_eq, Real.dist_eq] at he
      have hsq := (sq_eq_sq_iff_abs_eq_abs _ _).mpr he
      have hz : (x l - x (l.succAbove j')) * (x l - (2 * x (l.succAbove i') - x (l.succAbove j'))) = 0 := by
        nlinarith only [hsq]
      rcases mul_eq_zero.mp hz with ha | hb
      · exact h₁ (sub_eq_zero.mp ha)
      · exact h₂ (sub_eq_zero.mp hb)
    have hh (i j l : Fin (n + 1)) : ∀ᵐ x ∂unitSamples (n + 1),
        j ≠ i → l ≠ i → j ≠ l → dist (x i) (x j) ≠ dist (x i) (x l) := by
      by_cases he : i = l
      · exact ae_of_all _ fun _ _ hn _ => (hn he.symm).elim
      by_cases hd : j = l
      · exact ae_of_all _ fun _ _ _ hn => (hn hd).elim
      exact (h i j l he hd).mono fun _ hx _ _ _ => hx
    exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (hh i j)

end OMA.MO488583

open Filter MeasureTheory
open scoped BigOperators ENNReal Classical

namespace OMA.MO488583

open OMA.S_mo_488583

def increasing (n : ℕ) : Set (Fin n → ℝ) := {x | StrictMono x}

theorem measurableSet_increasing (n : ℕ) : MeasurableSet (increasing n) := by
  apply Measurable.setOf
  refine Measurable.forall (fun i => Measurable.forall (fun j => ?_))
  exact measurable_const.imp ((measurable_pi_apply i).lt (measurable_pi_apply j))

theorem exists_increasing_relabel {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) :
    ∃ e : Equiv.Perm (Fin n), StrictMono (x ∘ e) := by
  let vals := (Finset.univ : Finset (Fin n)).image x
  have hcard : vals.card = n := by
    simp [vals, Finset.card_image_of_injective _ hx]
  let f : Fin n ≃ vals := Equiv.ofBijective
    (fun i => ⟨x i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) (by
      constructor
      · intro i j h
        exact hx (congrArg Subtype.val h)
      · intro v
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp v.property
        exact ⟨i, Subtype.ext hi⟩)
  let ord := vals.orderIsoOfFin hcard
  let e := ord.toEquiv.trans f.symm
  have hval (i : Fin n) : x (e i) = (ord i).val :=
    congrArg Subtype.val (f.apply_symm_apply (ord i))
  refine ⟨e, ?_⟩
  intro i j hij
  simp only [Function.comp_apply, hval]
  exact ord.strictMono hij

private theorem unique_increasing_relabel {n : ℕ} (x : Fin n → ℝ) (e f : Equiv.Perm (Fin n))
    (he : StrictMono (x ∘ e)) (hf : StrictMono (x ∘ f)) : e = f := by
  have hm : StrictMono (f.symm ∘ e) := by
    intro i j hij
    apply hf.lt_iff_lt.mp
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using he hij
  have hid := hm.eq_id
  apply Equiv.ext
  intro i
  have hv := congrFun hid i
  exact (f.symm_apply_eq).mp hv

private theorem unit_preserving_relabel {n : ℕ} (e : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Fin n → ℝ => x ∘ e) (unitSamples n) (unitSamples n) := by
  have hm := measurePreserving_piCongrLeft (fun _ : Fin n => unitLaw) e.symm
  have he : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e.symm : (Fin n → ℝ) → (Fin n → ℝ)) =
      fun x => x ∘ e := by
    funext x i
    simpa only [Equiv.symm_apply_apply, Function.comp_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) e.symm x (e i)
  rw [he] at hm
  exact hm

theorem uniform_measure_factorial_chamber (n : ℕ) (s : Set (Fin n → ℝ)) (hs : MeasurableSet s)
    (hinv : ∀ x, NoDistanceTies x → ∀ e : Equiv.Perm (Fin n), x ∘ e ∈ s ↔ x ∈ s) :
    unitSamples n s = (n.factorial : ℝ≥0∞) * unitSamples n (s ∩ increasing n) := by
  let A (e : Equiv.Perm (Fin n)) := (fun x : Fin n → ℝ => x ∘ e) ⁻¹' (s ∩ increasing n)
  have hA (e : Equiv.Perm (Fin n)) : MeasurableSet (A e) :=
    (hs.inter (measurableSet_increasing n)).preimage (unit_preserving_relabel e).measurable
  have hcover : s =ᵐ[unitSamples n] ⋃ e, A e := by
    filter_upwards [ae_uniform_injective n, ae_uniform_no_distance_ties n] with x hx ht
    apply propext
    change x ∈ s ↔ x ∈ ⋃ e, A e
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_inter_iff, increasing, Set.mem_ofPred_eq, A]
    constructor
    · intro hxS
      obtain ⟨e, he⟩ := exists_increasing_relabel x hx
      exact ⟨e, (hinv x ht e).mpr hxS, he⟩
    · rintro ⟨e, hS, _⟩
      exact (hinv x ht e).mp hS
  have hdis : Pairwise (fun e f => Disjoint (A e) (A f)) := by
    intro e f hef
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hef (unique_increasing_relabel x e f hx.2 hy.2)
  have hm (e : Equiv.Perm (Fin n)) : unitSamples n (A e) =
      unitSamples n (s ∩ increasing n) := by
    calc
      unitSamples n (A e) =
          (unitSamples n).map (fun x => x ∘ e) (s ∩ increasing n) :=
        (Measure.map_apply (unit_preserving_relabel e).measurable
          (hs.inter (measurableSet_increasing n))).symm
      _ = _ := by rw [(unit_preserving_relabel e).map_eq]
  rw [measure_congr hcover, measure_iUnion hdis hA, tsum_fintype]
  simp [hm, Fintype.card_perm, nsmul_eq_mul]

theorem uniform_chamber_weight (n : ℕ) :
    (n.factorial : ℝ≥0∞) * unitSamples n (increasing n) = 1 := by
  have hu : IsProbabilityMeasure unitLaw :=
    ⟨by simp [unitLaw, Measure.restrict_apply, Real.volume_Icc]⟩
  have hp : IsProbabilityMeasure (unitSamples n) := by
    unfold unitSamples
    infer_instance
  simpa using (uniform_measure_factorial_chamber n Set.univ MeasurableSet.univ
    (fun _ _ _ => Iff.rfl)).symm

end OMA.MO488583

open scoped BigOperators Matrix

namespace OMA.MO488583

def remainingMass {N : ℕ} (a : Fin N → ℝ) : ℝ := 1 - ∑ i, a i

def shrinkMatrix {N : ℕ} (a : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  remainingMass a • 1 + Matrix.vecMulVec a (fun _ => 1)

def shrink {N : ℕ} (a : Fin N → ℝ) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
  Matrix.toLin' (shrinkMatrix a)

theorem shrink_apply {N : ℕ} (a x : Fin N → ℝ) (i : Fin N) :
    shrink a x i = remainingMass a * x i + a i * ∑ j, x j := by
  rw [shrink, Matrix.toLin'_apply, shrinkMatrix, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  simp [Matrix.vecMulVec_mulVec, dotProduct]

theorem shrink_sum {N : ℕ} (a x : Fin N → ℝ) :
    ∑ i, shrink a x i = ∑ i, x i := by
  simp only [shrink_apply, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  unfold remainingMass
  ring

theorem shrink_injective {N : ℕ} (a : Fin N → ℝ) (ha : 0 < remainingMass a) :
    Function.Injective (shrink a) := by
  intro x y h
  have hsum : ∑ j, x j = ∑ j, y j := by
    simpa only [shrink_sum] using congrArg (fun z : Fin N → ℝ => ∑ j, z j) h
  funext i
  have he := congrFun h i
  simp only [shrink_apply, hsum] at he
  exact mul_left_cancel₀ ha.ne' (add_right_cancel he)

theorem shrink_det {n : ℕ} (a : Fin (n + 1) → ℝ) (ha : 0 < remainingMass a) :
    (shrinkMatrix a).det = remainingMass a ^ n := by
  let c := remainingMass a
  let u := fun i => a i / c
  let v : Fin (n + 1) → ℝ := fun _ => 1
  have hc0 : c ≠ 0 := ha.ne'
  have hm : shrinkMatrix a =
      c • (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v) := by
    ext i j
    simp only [shrinkMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Fintype.sum_unique, smul_eq_mul, u, v, mul_one]
    change c * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j + a i =
      c * ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j + a i / c)
    field_simp [hc0]
  have hdot : v ⬝ᵥ u = (∑ i, a i) / c := by
    simp [dotProduct, u, v, Finset.sum_div]
  have hc : c + (∑ i, a i) = 1 := by dsimp [c, remainingMass]; ring
  have hh : 1 + (∑ i, a i) / c = c⁻¹ := by
    field_simp [hc0]
    linarith
  rw [hm, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow, hdot, hh,
    Fintype.card_fin, pow_succ]
  change c ^ n * c * c⁻¹ = c ^ n
  rw [mul_assoc, mul_inv_cancel₀ hc0, mul_one]

def positiveOrthant (N : ℕ) : Set (Fin N → ℝ) := {x | ∀ i, 0 < x i}

def survivalRegion {N : ℕ} (a : Fin N → ℝ) : Set (Fin N → ℝ) :=
  {x | 0 < ∑ i, x i ∧ ∀ i, a i * (∑ j, x j) < x i}

theorem shrink_positiveOrthant {n : ℕ} (a : Fin (n + 1) → ℝ)
    (ha : 0 < remainingMass a) :
    shrink a '' positiveOrthant (n + 1) = survivalRegion a := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ∀ i, 0 < x i at hx
    refine ⟨?_, ?_⟩
    · rw [shrink_sum]
      exact Finset.sum_pos (fun i _ => hx i) ⟨0, Finset.mem_univ _⟩
    · intro i
      rw [shrink_sum, shrink_apply]
      linarith [mul_pos ha (hx i)]
  · intro hy
    let x : Fin (n + 1) → ℝ := fun i =>
      (y i - a i * ∑ j, y j) / remainingMass a
    have hsum : ∑ i, x i = ∑ i, y i := by
      dsimp [x]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul]
      apply (div_eq_iff ha.ne').mpr
      unfold remainingMass
      ring
    refine ⟨x, fun i => div_pos (sub_pos.mpr (hy.2 i)) ha, ?_⟩
    funext i
    rw [shrink_apply, hsum]
    dsimp [x]
    field_simp [ha.ne']
    ring

theorem survivalRegion_positive {n : ℕ} (a : Fin (n + 1) → ℝ) (ha : ∀ i, 0 ≤ a i) :
    survivalRegion a ⊆ positiveOrthant (n + 1) := by
  intro x hx i
  exact (mul_nonneg (ha i) hx.1.le).trans_lt (hx.2 i)

end OMA.MO488583

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace OMA.MO488583

private theorem lintegral_fin_prod {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → ℝ, ∏ i, f i (x i) ∂(Measure.pi μ) =
      ∏ i, ∫⁻ z, f i z ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
    have he := hmp.lintegral_comp_emb e.measurableEmbedding (fun x => ∏ i, f i (x i))
    have hleft : (fun z : ℝ × (Fin n → ℝ) => ∏ i, f i (e z i)) =
        fun z => f 0 z.1 * ∏ i : Fin n, f i.succ (z.2 i) := by
      funext z
      simp [e, Fin.prod_univ_succ]
    rw [← he, hleft, Fin.prod_univ_succ]
    simp only [Fin.zero_succAbove]
    have hprod : Measurable (fun x : Fin n → ℝ => ∏ i, f i.succ (x i)) :=
      Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    rw [lintegral_prod_mul (f := f 0) (g := fun x : Fin n → ℝ => ∏ i, f i.succ (x i))
      (hf 0).aemeasurable hprod.aemeasurable, ih]
    exact fun i => hf i.succ

noncomputable def exponentialVectorDensity {n : ℕ} (x : Fin n → ℝ) : ℝ≥0∞ :=
  ∏ i, exponentialPDF 1 (x i)

theorem exponentialVectorLaw (n : ℕ) :
    Measure.pi (fun _ : Fin n => expMeasure 1) =
      (volume : Measure (Fin n → ℝ)).withDensity exponentialVectorDensity := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have he : (Set.univ.pi s).indicator exponentialVectorDensity =
      fun x : Fin n → ℝ => ∏ i, (s i).indicator (exponentialPDF 1) (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ =>
        (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]
      have hh : ∃ i, x i ∉ s i := by
        by_contra! hh
        exact hx (fun i _ => hh i)
      obtain ⟨i, hi⟩ := hh
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [he]
  change (∫⁻ x : Fin n → ℝ, ∏ i, (s i).indicator (exponentialPDF 1) (x i)
    ∂Measure.pi (fun _ => volume)) = _
  rw [lintegral_fin_prod]
  · apply Finset.prod_congr rfl
    intro i _
    rw [lintegral_indicator (hs i)]
    unfold expMeasure gammaMeasure
    exact (withDensity_apply _ (hs i)).symm
  · intro i
    exact ((measurable_exponentialPDFReal 1).ennreal_ofReal).indicator (hs i)

theorem exponentialVectorDensity_on_nonnegative {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    exponentialVectorDensity x = ENNReal.ofReal (Real.exp (-(∑ i, x i))) := by
  unfold exponentialVectorDensity
  simp_rw [exponentialPDF_of_nonneg (hx _), one_mul]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
    Finset.sum_neg_distrib]

end OMA.MO488583

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace OMA.MO488583

theorem measurableSet_positiveOrthant (N : ℕ) : MeasurableSet (positiveOrthant N) := by
  apply Measurable.setOf
  exact Measurable.forall fun i => measurable_const.lt (measurable_pi_apply i)

theorem measurableSet_survivalRegion {N : ℕ} (a : Fin N → ℝ) :
    MeasurableSet (survivalRegion a) := by
  have hm : Measurable fun x : Fin N → ℝ => ∑ i, x i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  apply Measurable.setOf
  exact (measurable_const.lt hm).and (Measurable.forall fun i =>
    (measurable_const.mul hm).lt (measurable_pi_apply i))

private theorem exponential_measure_pos : expMeasure 1 (Set.Ioi (0 : ℝ)) = 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hz := cdf_expMeasure_eq (r := 1) zero_lt_one 0
  rw [cdf_eq_real, measureReal_def] at hz
  have hr : (expMeasure 1 (Set.Iic (0 : ℝ))).toReal = 0 := by simpa using hz
  have hm := ((ENNReal.toReal_eq_zero_iff _).mp hr).resolve_right (measure_ne_top _ _)
  rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _),
    measure_univ, hm, tsub_zero]

private theorem exponential_orthant (N : ℕ) :
    (Measure.pi (fun _ : Fin N => expMeasure 1)) (positiveOrthant N) = 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have he : positiveOrthant N = Set.univ.pi (fun _ : Fin N => Set.Ioi (0 : ℝ)) := by
    ext x
    simp [positiveOrthant]
  rw [he, Measure.pi_pi]
  simp [exponential_measure_pos]

theorem exponential_survival_formula {n : ℕ} (a : Fin (n + 1) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hc : 0 < remainingMass a) :
    (Measure.pi (fun _ : Fin (n + 1) => expMeasure 1)) (survivalRegion a) =
      ENNReal.ofReal (remainingMass a ^ n) := by
  let μ : Measure (Fin (n + 1) → ℝ) := volume
  let A := shrink a
  have hderiv : ∀ x ∈ positiveOrthant (n + 1),
      HasFDerivWithinAt A A.toContinuousLinearMap (positiveOrthant (n + 1)) x :=
    fun _ _ => A.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt
  have hd : A.toContinuousLinearMap.det = remainingMass a ^ n := by
    change LinearMap.det (Matrix.toLin' (shrinkMatrix a)) = _
    rw [LinearMap.det_toLin', shrink_det a hc]
  have hp : ∀ x ∈ positiveOrthant (n + 1), ∀ i, 0 ≤ shrink a x i := by
    intro x hx
    have him : shrink a x ∈ survivalRegion a := by
      rw [← shrink_positiveOrthant a hc]
      exact ⟨x, hx, rfl⟩
    intro i
    exact (survivalRegion_positive a ha him i).le
  have hmass : ∫⁻ x in positiveOrthant (n + 1), exponentialVectorDensity x ∂μ = 1 := by
    rw [← withDensity_apply _ (measurableSet_positiveOrthant _),
      ← exponentialVectorLaw, exponential_orthant]
  rw [exponentialVectorLaw, withDensity_apply _ (measurableSet_survivalRegion a)]
  rw [← shrink_positiveOrthant a hc]
  change (∫⁻ x in A '' positiveOrthant (n + 1), exponentialVectorDensity x ∂μ) = _
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ (measurableSet_positiveOrthant _)
    hderiv (shrink_injective a hc).injOn, hd, abs_of_nonneg (pow_nonneg hc.le _)]
  calc
    _ = ∫⁻ x in positiveOrthant (n + 1),
        ENNReal.ofReal (remainingMass a ^ n) * exponentialVectorDensity x ∂μ := by
      apply setLIntegral_congr_fun (measurableSet_positiveOrthant _)
      intro x hx
      change ENNReal.ofReal (remainingMass a ^ n) * exponentialVectorDensity (shrink a x) =
        ENNReal.ofReal (remainingMass a ^ n) * exponentialVectorDensity x
      rw [exponentialVectorDensity_on_nonnegative _ (hp x hx),
        exponentialVectorDensity_on_nonnegative x (fun i => (hx i).le), shrink_sum]
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hmass, mul_one]

end OMA.MO488583

open Filter MeasureTheory
open scoped BigOperators ENNReal Pointwise Classical

namespace OMA.MO488583

private def boundary {n : ℕ} (x : Fin n → ℝ) (j : ℕ) : ℝ :=
  if hj : 0 < j ∧ j ≤ n then x ⟨j - 1, by omega⟩ else if j = 0 then 0 else 1

private theorem boundary_zero {n : ℕ} (x : Fin n → ℝ) : boundary x 0 = 0 := by
  simp [boundary]

private theorem boundary_end {n : ℕ} (x : Fin n → ℝ) : boundary x (n + 1) = 1 := by
  simp [boundary]

private theorem boundary_sample {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    boundary x (i.val + 1) = x i := by
  have hp : 0 < i.val + 1 ∧ i.val + 1 ≤ n := by omega
  simp [boundary, hp]

def uniformGaps {n : ℕ} (x : Fin n → ℝ) (i : Fin (n + 1)) : ℝ :=
  boundary x (i.val + 1) - boundary x i.val

def openChamber (n : ℕ) : Set (Fin n → ℝ) :=
  {x | StrictMono x ∧ ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1}

theorem uniformGaps_pos_iff {n : ℕ} (x : Fin n → ℝ) :
    (∀ i, 0 < uniformGaps x i) ↔ x ∈ openChamber n := by
  constructor
  · intro hx
    have hb : StrictMono (fun j : Fin (n + 2) => boundary x j.val) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      exact sub_pos.mp (hx i)
    refine ⟨?_, ?_⟩
    · intro i j hij
      have h := hb (show (⟨i.val + 1, by omega⟩ : Fin (n + 2)) <
        ⟨j.val + 1, by omega⟩ from by exact Nat.add_lt_add_right hij 1)
      simpa only [boundary_sample] using h
    · intro i
      have h₀ := hb (show (0 : Fin (n + 2)) < ⟨i.val + 1, by omega⟩ from by simp [Fin.lt_def])
      have h₁ := hb (show (⟨i.val + 1, by omega⟩ : Fin (n + 2)) < Fin.last (n + 1) from by
        exact Nat.add_lt_add_right i.isLt 1)
      exact ⟨by simpa only [Fin.val_zero, boundary_zero, boundary_sample] using h₀,
        by simpa only [Fin.val_last, boundary_end, boundary_sample] using h₁⟩
  · rintro ⟨hmono, hx⟩ i
    apply sub_pos.mpr
    by_cases hz : i.val = 0
    · rw [hz, boundary_zero]
      cases n with
      | zero => simp [boundary]
      | succ n => simpa only [← boundary_sample x (0 : Fin (n + 1)), Fin.val_zero] using (hx 0).1
    · have hprev : i.val - 1 < n := by omega
      let j : Fin n := ⟨i.val - 1, hprev⟩
      have hp : j.val + 1 = i.val := by dsimp [j]; omega
      rw [← hp, boundary_sample]
      by_cases hend : i.val = n
      · rw [hp, hend, boundary_end]
        exact (hx j).2
      · let k : Fin n := ⟨i.val, by omega⟩
        have he : j.val + 1 + 1 = k.val + 1 := by dsimp [k]; rw [hp]
        rw [he, boundary_sample]
        exact hmono (show j < k from by change i.val - 1 < i.val; omega)

private def partialMass {N : ℕ} (a : Fin N → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, if hj : j < N then a ⟨j, hj⟩ else 0

private theorem partialMass_succ {N : ℕ} (a : Fin N → ℝ) (i : Fin N) :
    partialMass a (i.val + 1) - partialMass a i.val = a i := by
  unfold partialMass
  rw [Finset.sum_range_succ, dif_pos i.isLt]
  ring

private theorem partialMass_end {N : ℕ} (a : Fin N → ℝ) :
    partialMass a N = ∑ i, a i := by
  unfold partialMass
  exact (Fin.sum_univ_eq_sum_range fun j => if hj : j < N then a ⟨j, hj⟩ else 0) N |>.symm.trans
    (Finset.sum_congr rfl fun i _ => dif_pos i.isLt)

def orderedAffine {n : ℕ} (a : Fin (n + 1) → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  remainingMass a * x i + partialMass a (i.val + 1)

private theorem boundary_affine {n : ℕ} (a : Fin (n + 1) → ℝ) (x : Fin n → ℝ)
    {j : ℕ} (hj : j ≤ n + 1) :
    boundary (orderedAffine a x) j = remainingMass a * boundary x j + partialMass a j := by
  by_cases hz : j = 0
  · subst j
    simp [boundary_zero, partialMass]
  · by_cases hle : j ≤ n
    · have h : 0 < j ∧ j ≤ n := ⟨Nat.pos_of_ne_zero hz, hle⟩
      simp only [boundary, dif_pos h, orderedAffine]
      congr 2
      omega
    · have he : j = n + 1 := by omega
      subst j
      simp only [boundary_end, partialMass_end, mul_one, remainingMass]
      ring

theorem uniformGaps_affine {n : ℕ} (a : Fin (n + 1) → ℝ) (x : Fin n → ℝ) (i : Fin (n + 1)) :
    uniformGaps (orderedAffine a x) i = remainingMass a * uniformGaps x i + a i := by
  simp only [uniformGaps, boundary_affine a x (show i.val + 1 ≤ n + 1 by omega),
    boundary_affine a x (show i.val ≤ n + 1 by omega)]
  have hp := partialMass_succ a i
  linarith only [hp]

def uniformThresholdRegion {n : ℕ} (a : Fin (n + 1) → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i, a i < uniformGaps x i}

theorem orderedAffine_image {n : ℕ} (a : Fin (n + 1) → ℝ) (hc : 0 < remainingMass a) :
    orderedAffine a '' openChamber n = uniformThresholdRegion a := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    rw [uniformGaps_affine]
    linarith only [mul_pos hc ((uniformGaps_pos_iff x).mpr hx i)]
  · intro hy
    let x : Fin n → ℝ := fun i => (y i - partialMass a (i.val + 1)) / remainingMass a
    have he : orderedAffine a x = y := by
      funext i
      unfold orderedAffine x
      field_simp [hc.ne'] <;> ring
    refine ⟨x, (uniformGaps_pos_iff x).mp ?_, he⟩
    intro i
    have hh := hy i
    rw [← he, uniformGaps_affine] at hh
    exact pos_of_mul_pos_right (by linarith only [hh] : 0 < remainingMass a * uniformGaps x i) hc.le

theorem orderedAffine_volume {n : ℕ} (a : Fin (n + 1) → ℝ) (hc : 0 < remainingMass a) :
    volume (uniformThresholdRegion a) =
      ENNReal.ofReal (remainingMass a ^ n) * volume (openChamber n) := by
  let b : Fin n → ℝ := fun i => partialMass a (i.val + 1)
  have he : orderedAffine a '' openChamber n = (· + b) '' (remainingMass a • openChamber n) := by
    rw [← Set.image_smul, ← Set.image_comp]
    rfl
  rw [← orderedAffine_image a hc, he, Set.image_add_right, measure_preimage_add_right,
    Measure.addHaar_smul_of_nonneg volume hc.le, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

end OMA.MO488583

open Set MeasureTheory
open scoped ENNReal

namespace OMA.MO488583

def upperBox {N : ℕ} (a : Fin N → ℝ) : Set (Fin N → ℝ) :=
  Set.univ.pi (fun i => Set.Ioi (a i))

private theorem spanning_Ioi_real : IsCountablySpanning (Set.range (Set.Ioi : ℝ → Set ℝ)) := by
  refine ⟨fun m => Set.Ioi (-(m : ℝ)), fun m => ⟨_, rfl⟩, ?_⟩
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ioi, Set.mem_univ, iff_true]
  obtain ⟨m, hm⟩ := exists_nat_gt (-x)
  exact ⟨m, by linarith⟩

theorem measure_eq_of_upperBoxes {N : ℕ} (μ ν : Measure (Fin N → ℝ)) [IsFiniteMeasure μ]
    (h : ∀ a : Fin N → ℝ, μ (upperBox a) = ν (upperBox a)) : μ = ν := by
  let G := Set.pi Set.univ '' Set.pi Set.univ
    (fun _ : Fin N => Set.range (Set.Ioi : ℝ → Set ℝ))
  have hg : MeasurableSpace.pi = MeasurableSpace.generateFrom G :=
    (generateFrom_eq_pi
      (fun _ => ((BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Ioi ℝ)).symm)
      (fun _ => spanning_Ioi_real)).symm
  have hp : IsPiSystem G := IsPiSystem.pi fun _ => isPiSystem_Ioi
  obtain ⟨B, hB, hU⟩ := IsCountablySpanning.pi (fun _ : Fin N => spanning_Ioi_real)
  apply Measure.ext_of_generateFrom_of_iUnion G B hg hp hU hB (fun _ => measure_ne_top _ _)
  rintro _ ⟨s, hs, rfl⟩
  have hsi (i : Fin N) : ∃ a : ℝ, Set.Ioi a = s i := hs i (Set.mem_univ i)
  choose a ha using hsi
  have he : s = fun i => Set.Ioi (a i) := funext fun i => (ha i).symm
  rw [he]
  exact h a

end OMA.MO488583

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace OMA.MO488583

open OMA.S_mo_488583

private theorem volume_restrict_openCube (n : ℕ) :
    (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi (fun _ => Set.Ioo 0 1)) =
      unitSamples n := by
  change (Measure.pi (fun _ : Fin n => volume : Fin n → Measure ℝ)).restrict
    (Set.univ.pi (fun _ => Set.Ioo 0 1)) = _
  rw [Measure.restrict_pi_pi]
  unfold unitSamples
  congr 1
  funext i
  exact Measure.restrict_congr_set Ioo_ae_eq_Icc

theorem openChamber_weight (n : ℕ) :
    (n.factorial : ℝ≥0∞) * volume (openChamber n) = 1 := by
  have he : unitSamples n (increasing n) = volume (openChamber n) := by
    rw [← volume_restrict_openCube, Measure.restrict_apply (measurableSet_increasing n)]
    congr 1
    ext x
    simp [increasing, openChamber]
  rw [← he, uniform_chamber_weight]

private theorem measurable_boundary {n : ℕ} (j : ℕ) :
    Measurable (fun x : Fin n → ℝ => boundary x j) := by
  unfold boundary
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const
  · exact measurable_const

theorem measurable_uniformGaps (n : ℕ) : Measurable (@uniformGaps n) := by
  apply measurable_pi_lambda
  intro i
  exact (measurable_boundary _).sub (measurable_boundary _)

private theorem partialMass_uniformGaps {n : ℕ} (x : Fin n → ℝ) {j : ℕ} (hj : j ≤ n + 1) :
    partialMass (uniformGaps x) j = boundary x j := by
  unfold partialMass
  have he : (∑ p ∈ Finset.range j, if hp : p < n + 1 then uniformGaps x ⟨p, hp⟩ else 0) =
      ∑ p ∈ Finset.range j, (boundary x (p + 1) - boundary x p) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := (Finset.mem_range.mp hp).trans_le hj
    simp [hp', uniformGaps]
  rw [he, Finset.sum_range_sub, boundary_zero, sub_zero]

theorem uniformGaps_sum {n : ℕ} (x : Fin n → ℝ) : ∑ i, uniformGaps x i = 1 := by
  rw [← partialMass_end, partialMass_uniformGaps x le_rfl, boundary_end]

noncomputable def rescaleGaps {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : ℝ := x i / ∑ j, x j

theorem measurable_rescaleGaps (N : ℕ) : Measurable (@rescaleGaps N) := by
  apply measurable_pi_lambda
  intro i
  exact (measurable_pi_apply i).div (Finset.measurable_sum _ (fun j _ => measurable_pi_apply j))

private theorem rescaleGaps_sum {N : ℕ} (x : Fin N → ℝ) (hx : (∑ i, x i) ≠ 0) :
    ∑ i, rescaleGaps x i = 1 := by
  simp [rescaleGaps, ← Finset.sum_div, hx]

noncomputable def chamberLaw (n : ℕ) : Measure (Fin n → ℝ) :=
  (n.factorial : ℝ≥0∞) • volume.restrict (openChamber n)

noncomputable def exponentialLaw (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi (fun _ => expMeasure 1)

private theorem chamberLaw_apply (n : ℕ) (s : Set (Fin n → ℝ)) (hs : MeasurableSet s) :
    chamberLaw n s = (n.factorial : ℝ≥0∞) * volume (s ∩ openChamber n) := by
  simp [chamberLaw, Measure.restrict_apply hs, smul_eq_mul]

theorem measurableSet_upperBox {N : ℕ} (a : Fin N → ℝ) : MeasurableSet (upperBox a) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioi)

theorem measurableSet_openChamber (n : ℕ) : MeasurableSet (openChamber n) := by
  have he : openChamber n = increasing n ∩ Set.univ.pi (fun _ => Set.Ioo 0 1) := by
    ext x
    simp [openChamber, increasing]
  rw [he]
  exact (measurableSet_increasing n).inter (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo))

private theorem measure_upperBox_max_zero {N : ℕ} (μ : Measure (Fin N → ℝ))
    (hpos : ∀ᵐ x ∂μ, ∀ i, 0 < x i) (a : Fin N → ℝ) :
    μ (upperBox a) = μ (upperBox (fun i => max 0 (a i))) := by
  apply measure_congr
  filter_upwards [hpos] with x hx
  apply propext
  change x ∈ upperBox a ↔ x ∈ upperBox (fun i => max 0 (a i))
  simp [upperBox, max_lt_iff, hx]

private theorem ae_exponential_positive (N : ℕ) :
    ∀ᵐ x ∂exponentialLaw N, ∀ i, 0 < x i := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  exact ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin N => expMeasure 1) i).quasiMeasurePreserving.ae ae_exponential_pos

private theorem ae_rescaled_positive_and_sum (n : ℕ) :
    ∀ᵐ x ∂(exponentialLaw (n + 1)).map rescaleGaps, (∀ i, 0 < x i) ∧ ∑ i, x i = 1 := by
  have hP : MeasurableSet {x : Fin (n + 1) → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i = 1} :=
    (measurableSet_positiveOrthant _).inter
      ((Finset.measurable_sum _ fun i _ => measurable_pi_apply i).eq_const 1).setOf
  apply (ae_map_iff (measurable_rescaleGaps _).aemeasurable hP).mpr
  filter_upwards [ae_exponential_positive (n + 1)] with x hx
  have hsum : 0 < ∑ i, x i := Finset.sum_pos (fun i _ => hx i) ⟨0, Finset.mem_univ _⟩
  exact ⟨fun i => div_pos (hx i) hsum, rescaleGaps_sum x hsum.ne'⟩

private theorem ae_chamberGaps_positive_and_sum (n : ℕ) :
    ∀ᵐ x ∂(chamberLaw n).map uniformGaps, (∀ i, 0 < x i) ∧ ∑ i, x i = 1 := by
  have hP : MeasurableSet {x : Fin (n + 1) → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i = 1} :=
    (measurableSet_positiveOrthant _).inter
      ((Finset.measurable_sum _ fun i _ => measurable_pi_apply i).eq_const 1).setOf
  apply (ae_map_iff (measurable_uniformGaps n).aemeasurable hP).mpr
  have hmem : ∀ᵐ x ∂chamberLaw n, x ∈ openChamber n := by
    apply ae_iff.mpr
    change chamberLaw n (openChamber n)ᶜ = 0
    rw [chamberLaw_apply _ _ (measurableSet_openChamber n).compl, Set.compl_inter_self,
      measure_empty, mul_zero]
  exact hmem.mono fun x hx => ⟨(uniformGaps_pos_iff x).mpr hx, uniformGaps_sum x⟩

private theorem upperBox_zero_of_mass {n : ℕ} (μ : Measure (Fin (n + 1) → ℝ))
    (hs : ∀ᵐ x ∂μ, ∑ i, x i = 1) (a : Fin (n + 1) → ℝ) (ha : remainingMass a ≤ 0) :
    μ (upperBox a) = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hs] with x hx hbox
  have hlt (i : Fin (n + 1)) : a i < x i := hbox i (Set.mem_univ i)
  have hh : ∑ i, a i < ∑ i, x i :=
    Finset.sum_lt_sum (fun i _ => (hlt i).le) ⟨0, Finset.mem_univ _, hlt 0⟩
  unfold remainingMass at ha
  linarith

private theorem upperBox_exponential {n : ℕ} (a : Fin (n + 1) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hc : 0 < remainingMass a) :
    (exponentialLaw (n + 1)).map rescaleGaps (upperBox a) =
      ENNReal.ofReal (remainingMass a ^ n) := by
  rw [Measure.map_apply (measurable_rescaleGaps _) (measurableSet_upperBox a)]
  have he : rescaleGaps ⁻¹' upperBox a =ᵐ[exponentialLaw (n + 1)] survivalRegion a := by
    filter_upwards [ae_exponential_positive (n + 1)] with x hx
    have hsum : 0 < ∑ i, x i := Finset.sum_pos (fun i _ => hx i) ⟨0, Finset.mem_univ _⟩
    apply propext
    change rescaleGaps x ∈ upperBox a ↔ x ∈ survivalRegion a
    simp [upperBox, survivalRegion, rescaleGaps, hsum, lt_div_iff₀ hsum]
  rw [measure_congr he]
  exact exponential_survival_formula a ha hc

private theorem upperBox_chamber {n : ℕ} (a : Fin (n + 1) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hc : 0 < remainingMass a) :
    (chamberLaw n).map uniformGaps (upperBox a) =
      ENNReal.ofReal (remainingMass a ^ n) := by
  rw [Measure.map_apply (measurable_uniformGaps _) (measurableSet_upperBox a),
    chamberLaw_apply _ _ ((measurableSet_upperBox a).preimage (measurable_uniformGaps _))]
  have he : uniformGaps ⁻¹' upperBox a ∩ openChamber n = uniformThresholdRegion a := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, upperBox, Set.mem_pi, Set.mem_univ,
      true_implies, Set.mem_Ioi]
    change ((∀ i, a i < uniformGaps x i) ∧ x ∈ openChamber n) ↔ _
    exact ⟨And.left, fun hx => ⟨hx, (uniformGaps_pos_iff x).mp (fun i => (ha i).trans_lt (hx i))⟩⟩
  rw [he, orderedAffine_volume a hc, mul_left_comm, openChamber_weight, mul_one]

theorem normalized_exponential_uniform_gap_law (n : ℕ) :
    (exponentialLaw (n + 1)).map rescaleGaps = (chamberLaw n).map uniformGaps := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (exponentialLaw (n + 1)) := by unfold exponentialLaw; infer_instance
  apply measure_eq_of_upperBoxes
  intro a
  have he := ae_rescaled_positive_and_sum n
  have hu := ae_chamberGaps_positive_and_sum n
  rw [measure_upperBox_max_zero _ (he.mono (fun _ h => h.1)) a,
    measure_upperBox_max_zero _ (hu.mono (fun _ h => h.1)) a]
  let A : Fin (n + 1) → ℝ := fun i => max 0 (a i)
  change (exponentialLaw (n + 1)).map rescaleGaps (upperBox A) =
    (chamberLaw n).map uniformGaps (upperBox A)
  by_cases hc : 0 < remainingMass A
  · exact (upperBox_exponential A (fun i => le_max_left _ _) hc).trans
      (upperBox_chamber A (fun i => le_max_left _ _) hc).symm
  · have hn := le_of_not_gt hc
    exact (upperBox_zero_of_mass _ (he.mono (fun _ h => h.2)) A hn).trans
      (upperBox_zero_of_mass _ (hu.mono (fun _ h => h.2)) A hn).symm

end OMA.MO488583

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace OMA.MO488583

open OMA.S_mo_488583

def restoreSamples {n : ℕ} (a : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  partialMass a (i.val + 1)

private theorem measurable_restoreSamples (n : ℕ) : Measurable (@restoreSamples n) := by
  apply measurable_pi_lambda
  intro i
  unfold restoreSamples partialMass
  apply Finset.measurable_sum
  intro j _
  split_ifs with hj
  · exact measurable_pi_apply _
  · exact measurable_const

private theorem restore_uniformGaps {n : ℕ} (x : Fin n → ℝ) :
    restoreSamples (uniformGaps x) = x := by
  funext i
  rw [restoreSamples, partialMass_uniformGaps x (by omega), boundary_sample]

private theorem restore_rescaleGaps {n : ℕ} (a : Fin (n + 1) → ℝ) :
    restoreSamples (rescaleGaps a) = normalizedCumulative a := by
  funext i
  unfold restoreSamples partialMass normalizedCumulative cumulative
  rw [mul_comm, ← div_eq_mul_inv, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  unfold gapAt
  split_ifs with hj
  · rfl
  · simp

theorem normalized_exponential_chamber_law (n : ℕ) :
    (exponentialLaw (n + 1)).map normalizedCumulative = chamberLaw n := by
  calc
    _ = ((exponentialLaw (n + 1)).map rescaleGaps).map restoreSamples := by
      rw [Measure.map_map (measurable_restoreSamples _) (measurable_rescaleGaps _)]
      congr 1
      funext a
      exact (restore_rescaleGaps a).symm
    _ = ((chamberLaw n).map uniformGaps).map restoreSamples := by
      rw [normalized_exponential_uniform_gap_law n]
    _ = _ := by
      rw [Measure.map_map (measurable_restoreSamples _) (measurable_uniformGaps _)]
      have he : restoreSamples ∘ (@uniformGaps n) = id := funext restore_uniformGaps
      rw [he, Measure.map_id]

private theorem uniform_probability_chamber (n k : ℕ) :
    probability n k = (chamberLaw n {x | HasCliqueComponent x k}).toReal := by
  let S : Set (Fin n → ℝ) := {x | HasCliqueComponent x k}
  have hS : MeasurableSet S := measurable_clique k
  have he : (S ∩ increasing n) ∩ Set.univ.pi (fun _ => Set.Ioo 0 1) =
      S ∩ openChamber n := by
    ext x
    simp [increasing, openChamber, and_assoc]
  change (unitSamples n S).toReal = (chamberLaw n S).toReal
  rw [uniform_measure_factorial_chamber n S hS (fun x hx e => clique_relabel x hx e),
    chamberLaw_apply _ _ hS, ← volume_restrict_openCube,
    Measure.restrict_apply (hS.inter (measurableSet_increasing n)), he]

theorem uniform_bound (n k : ℕ) :
    1 - (1 - blockProbability k) ^ (n / (3 * (k + 1))) ≤ probability n k := by
  rw [uniform_probability_chamber, ← normalized_exponential_chamber_law,
    Measure.map_apply _ (measurable_clique k)]
  · exact bound_for_exponential_gaps n k
  · have he : (@normalizedCumulative n) = restoreSamples ∘ rescaleGaps :=
      (funext restore_rescaleGaps).symm
    rw [he]
    exact (measurable_restoreSamples _).comp (measurable_rescaleGaps _)

end OMA.MO488583

theorem OMA.solution : type_of% @OMA.S_mo_488583.main := by
  refine ⟨fun M _ n k x => OMA.MO488583.clique_iff x, ?_, ?_⟩
  · exact fun n k _ => OMA.MO488583.uniform_bound n k
  · exact OMA.MO488583.limit_of_bound (fun n k _ => OMA.MO488583.uniform_bound n k)
