import OMAStatements.S_mo_357905
import Mathlib

-- Problem: A (discontinuous) Initial value problem with exactly two solutions
-- Upstream: formal-conjectures statements/mo-357905.lean:0 (declaration OMA.S_mo_357905.main)
-- Credit: @bepolabs (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Construction: f x y = 0 if y = 0, 3x^2 if x > 0 and y = x^3, and -1 otherwise, with x₀ = y₀ = 0.
-- A solution has y'(0) = 0, so by Darboux y' never takes the value -1 (else it would take -1/2,
-- which f never takes). Hence y x ∈ {0, x^3} (the latter only for x > 0); by connectedness of
-- (0, ∞), y is 0 or (x ↦ if 0 < x then x^3 else 0). Both are solutions.

namespace OMA.Sol_mo_357905

noncomputable def f (x y : ℝ) : ℝ :=
  if y = 0 then 0 else if 0 < x ∧ y = x ^ 3 then 3 * x ^ 2 else -1

noncomputable def y₂ (x : ℝ) : ℝ := if 0 < x then x ^ 3 else 0

lemma y₂_deriv (x : ℝ) : HasDerivAt y₂ (f x (y₂ x)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hy : y₂ x = 0 := by simp [y₂, not_lt.mpr hx.le]
    rw [hy, show f x 0 = 0 by simp [f]]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with z hz
    simp [y₂, not_lt.mpr (le_of_lt (Set.mem_Iio.mp hz))]
  · have hy : y₂ 0 = 0 := by simp [y₂]
    rw [hy, show f 0 0 = 0 by simp [f]]
    have h1 : HasDerivWithinAt y₂ 0 (Set.Iic 0) 0 := by
      apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      · intro z hz; simp [y₂, not_lt.mpr (show z ≤ 0 from hz)]
      · simp [y₂]
    have h2 : HasDerivWithinAt y₂ 0 (Set.Ici 0) 0 := by
      have this : HasDerivWithinAt (fun x : ℝ => x ^ 3) 0 (Set.Ici 0) 0 := by
        simpa using (hasDerivAt_pow 3 (0 : ℝ)).hasDerivWithinAt (s := Set.Ici 0)
      apply this.congr
      · intro z hz
        rcases (show (0:ℝ) ≤ z from hz).lt_or_eq with h | h
        · simp [y₂, h]
        · subst h; simp [y₂]
      · simp [y₂]
    have := h1.union h2
    rw [Set.Iic_union_Ici] at this
    exact this.hasDerivAt Filter.univ_mem
  · have hy : y₂ x = x ^ 3 := by simp [y₂, hx]
    have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx.ne'
    rw [hy, show f x (x ^ 3) = 3 * x ^ 2 by simp [f, hx3, hx]]
    have := hasDerivAt_pow 3 x
    refine (this.congr_of_eventuallyEq ?_).congr_deriv (by norm_num)
    · filter_upwards [Ioi_mem_nhds hx] with z hz
      simp [y₂, show (0:ℝ) < z from hz]

lemma classify (y : ℝ → ℝ) (h0 : y 0 = 0) (hd : ∀ x, HasDerivAt y (f x (y x)) x) :
    y = (fun _ => 0) ∨ y = y₂ := by
  -- Step 1: Darboux
  have hoc : (Set.univ.image fun x => f x (y x)).OrdConnected :=
    Set.ordConnected_univ.image_hasDerivWithinAt fun x _ => (hd x).hasDerivWithinAt
  have hval : ∀ x, f x (y x) = 0 ∨ f x (y x) = 3 * x ^ 2 ∨ f x (y x) = -1 := by
    intro x; unfold f; split_ifs <;> simp
  have hnot : ∀ x, f x (y x) ≠ -1 := by
    intro a ha
    have h0' : f 0 (y 0) = 0 := by simp [f, h0]
    have hmem : (-1/2 : ℝ) ∈ Set.Icc (f a (y a)) (f 0 (y 0)) := by
      rw [ha, h0']; constructor <;> norm_num
    obtain ⟨z, -, hz⟩ := hoc.out ⟨a, Set.mem_univ _, rfl⟩ ⟨0, Set.mem_univ _, rfl⟩ hmem
    simp only at hz
    rcases hval z with h | h | h <;> rw [h] at hz
    · norm_num at hz
    · nlinarith [sq_nonneg z]
    · norm_num at hz
  have hcase : ∀ x, y x = 0 ∨ (0 < x ∧ y x = x ^ 3) := by
    intro x
    by_contra hc
    push_neg at hc
    apply hnot x
    unfold f
    rw [if_neg hc.1, if_neg (fun h => hc.2 h.1 h.2)]
  have hneg : ∀ x, x ≤ 0 → y x = 0 := by
    intro x hx
    rcases hcase x with h | h
    · exact h
    · exact absurd h.1 (not_lt.mpr hx)
  have hcont : Continuous y := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  -- Step 2: connectedness of (0, ∞)
  have hpre : IsPreconnected (Set.Ioi (0 : ℝ)) := isPreconnected_Ioi
  rw [isPreconnected_iff_subset_of_disjoint_closed] at hpre
  rcases hpre {x | y x = 0} {x | y x = x ^ 3}
      (isClosed_eq hcont continuous_const) (isClosed_eq hcont (continuous_pow 3))
      (fun x hx => by
        rcases hcase x with h | h
        · exact Or.inl h
        · exact Or.inr h.2)
      (by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_setOf_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hx h1 h2
        rw [h1] at h2
        exact pow_ne_zero 3 hx.ne' h2.symm) with h | h
  · left
    funext x
    rcases le_or_gt x 0 with hx | hx
    · exact hneg x hx
    · exact h hx
  · right
    funext x
    rcases le_or_gt x 0 with hx | hx
    · simp [y₂, not_lt.mpr hx, hneg x hx]
    · rw [show y₂ x = x ^ 3 from if_pos hx]; exact h hx

end OMA.Sol_mo_357905

open OMA.Sol_mo_357905 in
theorem OMA.solution : type_of% @OMA.S_mo_357905.main := by
  refine ⟨f, 0, 0, ?_⟩
  have hset : {y : ℝ → ℝ | y 0 = 0 ∧ ∀ x : ℝ, HasDerivAt y (f x (y x)) x} =
      {fun _ => 0, y₂} := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h0, hd⟩
      exact classify y h0 hd
    · rintro (rfl | rfl)
      · refine ⟨rfl, fun x => ?_⟩
        simpa [f] using hasDerivAt_const x (0 : ℝ)
      · exact ⟨by simp [y₂], y₂_deriv⟩
  rw [hset, Set.ncard_pair]
  intro h
  have := congrFun h 1
  simp [y₂] at this
