import OMAReductions.R_opg_sets_with_distinct_subset_sums_R1

-- Step opg-sets-with-distinct-subset-sums.R1.H1: hypothesis H1 of reduction opg-sets-with-distinct-subset-sums.R1
-- Credit: @cee4rd
-- H1 := ∀ (n : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 n → HasDistinctSubsetSums S →     (∀ x ∈ S, (S.filter (· < x)).sum id < x) →       (S.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + 1
--
-- A superincreasing set with k elements has sum at least 2^k - 1 (induction on k, removing the
-- largest element), so its largest element is at least 2^(k-1). That element is at most n.

namespace SuperIncreasing

/-- The elements below the maximum are the set with the maximum erased. -/
lemma filter_lt_max (S : Finset ℕ) (hne : S.Nonempty) :
    S.filter (· < S.max' hne) = S.erase (S.max' hne) := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hy, hlt⟩
    exact ⟨hlt.ne, hy⟩
  · rintro ⟨hne', hy⟩
    exact ⟨hy, lt_of_le_of_ne (S.le_max' y hy) hne'⟩

/-- Erasing the maximum keeps the set superincreasing. -/
lemma erase_max (S : Finset ℕ) (hne : S.Nonempty)
    (hS : ∀ x ∈ S, (S.filter (· < x)).sum id < x) :
    ∀ x ∈ S.erase (S.max' hne), ((S.erase (S.max' hne)).filter (· < x)).sum id < x := by
  intro x hx
  have hxS : x ∈ S := Finset.mem_of_mem_erase hx
  have hxM : x ≤ S.max' hne := S.le_max' x hxS
  have h : (S.erase (S.max' hne)).filter (· < x) = S.filter (· < x) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hy⟩, hlt⟩
      exact ⟨hy, hlt⟩
    · rintro ⟨hy, hlt⟩
      exact ⟨⟨fun h => by omega, hy⟩, hlt⟩
  rw [h]
  exact hS x hxS

/-- A superincreasing set with `k` elements has sum at least `2 ^ k - 1`. -/
lemma two_pow_le_sum : ∀ (k : ℕ) (S : Finset ℕ), S.card = k →
    (∀ x ∈ S, (S.filter (· < x)).sum id < x) → 2 ^ k ≤ S.sum id + 1 := by
  intro k
  induction k with
  | zero =>
    intro S _ _
    simp
  | succ k ih =>
    intro S hc hS
    have hne : S.Nonempty := by
      rw [← Finset.card_pos]
      omega
    have hMS : S.max' hne ∈ S := S.max'_mem hne
    have hcard : (S.erase (S.max' hne)).card = k := by
      rw [Finset.card_erase_of_mem hMS]
      omega
    have h1 := ih (S.erase (S.max' hne)) hcard (erase_max S hne hS)
    have h2 := hS (S.max' hne) hMS
    rw [filter_lt_max S hne] at h2
    have h3 : S.sum id = S.max' hne + (S.erase (S.max' hne)).sum id :=
      (Finset.add_sum_erase S id hMS).symm
    rw [h3, pow_succ]
    omega

end SuperIncreasing

theorem OMA.solution : OMA.R_opg_sets_with_distinct_subset_sums_R1.H1 := by
  intro n S hSn _ hS
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rcases S.eq_empty_or_nonempty with rfl | hne
  · have h0 : (0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    have h1 : (0 : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := div_nonneg h0 hlog2.le
    simp only [Finset.card_empty, Nat.cast_zero]
    linarith
  · have hMS : S.max' hne ∈ S := S.max'_mem hne
    have h2 := hS (S.max' hne) hMS
    rw [SuperIncreasing.filter_lt_max S hne] at h2
    have h1 := SuperIncreasing.two_pow_le_sum _ (S.erase (S.max' hne)) rfl
      (SuperIncreasing.erase_max S hne hS)
    have hMn : S.max' hne ≤ n := (Finset.mem_Icc.mp (hSn hMS)).2
    have hcard : (S.erase (S.max' hne)).card + 1 = S.card := Finset.card_erase_add_one hMS
    have hpow : 2 ^ (S.erase (S.max' hne)).card ≤ n := by omega
    have hr : ((2 : ℝ) ^ (S.erase (S.max' hne)).card) ≤ (n : ℝ) := by exact_mod_cast hpow
    have hl := Real.log_le_log (by positivity) hr
    rw [Real.log_pow] at hl
    have hdiv : ((S.erase (S.max' hne)).card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      exact hl
    rw [← hcard]
    push_cast
    linarith
