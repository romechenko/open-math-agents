import OMAStatements.S_mo_403908


open scoped BigOperators

namespace OMA.MO403908
open OMA.S_mo_403908

private noncomputable def translatedSupport {G : Type} [Group G] (F : Finset G) (s : G) : Finset G := by
  classical
  exact F ∪ F.image (fun y => s * y)

private noncomputable def error {G : Type} [Group G] (F : Finset G)
    (s : G) (p : G → ℝ) : ℝ :=
  ∑ y ∈ translatedSupport F s, |p (s⁻¹ * y) - p y|

/-- Averaging over a finite subgroup collapses the exact statement's
family of weights to a single almost-invariant probability. -/
theorem average_finite_subgroup {G : Type} [Group G] (H : Subgroup G) [Finite H]
    {E F : Finset G} {ε : ℝ} (hE : ∀ s ∈ E, s ∈ H) (h : AdmitsWeights E F ε) :
    ∃ p : G → ℝ, (∀ y, 0 ≤ p y) ∧ (∀ y, y ∉ F → p y = 0) ∧
      (∑ y ∈ F, p y) = 1 ∧ ∀ s ∈ E, error F s p ≤ ε := by
  classical
  let : Fintype H := Fintype.ofFinite H
  let count : ℝ := Fintype.card H
  have hcount : 0 < count := by
    change (0 : ℝ) < (Fintype.card H : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card H)
  obtain ⟨η, hnonneg, hzero, hnorm, hη⟩ := h
  let p (y : G) := (∑ x : H, η (x : G) y) / count
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro y
    exact div_nonneg (Finset.sum_nonneg (fun x _ => hnonneg x y)) hcount.le
  · intro y hy
    simp only [p, hzero _ _ hy, Finset.sum_const_zero, zero_div]
  · simp only [p, ← Finset.sum_div]
    rw [Finset.sum_comm]
    simp only [hnorm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self hcount.ne'
  · intro s hs
    let e : H ≃ H := Equiv.mulLeft ⟨s, hE s hs⟩
    have slide (y : G) : ∑ x : H, η (s * (x : G)) y = ∑ x : H, η (x : G) y := by
      simpa only [e, Equiv.coe_mulLeft, Subgroup.coe_mul, Subgroup.coe_mk] using
        Equiv.sum_comp e (fun x : H => η (x : G) y)
    have pointwise (y : G) :
        |p (s⁻¹ * y) - p y| ≤ (∑ x : H, |η (x : G) (s⁻¹ * y) - η (s * (x : G)) y|) / count := by
      simp only [p]
      rw [← slide y, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hcount]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hcount.le
    unfold error
    calc
      _ ≤ ∑ y ∈ translatedSupport F s,
          (∑ x : H, |η (x : G) (s⁻¹ * y) - η (s * (x : G)) y|) / count :=
        Finset.sum_le_sum (fun y _ => pointwise y)
      _ = (∑ x : H, ∑ y ∈ translatedSupport F s,
            |η (x : G) (s⁻¹ * y) - η (s * (x : G)) y|) / count := by
        rw [← Finset.sum_div, Finset.sum_comm]
      _ ≤ (∑ _ : H, ε) / count :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum (fun x _ => by simpa only [translatedSupport] using hη s hs x)) hcount.le
      _ = ε := by simp [count, hcount.ne']


private noncomputable def neighbors {G : Type} [Group G] (E F : Finset G) (x : G) : Finset G := by
  classical
  exact E.filter (fun s => s * x ∈ F)

private noncomputable def laterNeighbors {G : Type} [Group G] (E F : Finset G)
    (rank : G → ℕ) (x : G) : Finset G := by
  classical
  exact E.filter (fun s => s * x ∈ F ∧ rank x < rank (s * x))

private theorem rank_of_leaves {G : Type} [Group G] (E F : Finset G)
    (hleaf : ∀ U : Finset G, U ⊆ F → U.Nonempty →
      ∃ z ∈ U, (neighbors E U z).card ≤ 1) :
    ∃ rank : G → ℕ, Set.InjOn rank (↑F : Set G) ∧
      ∀ x ∈ F, (laterNeighbors E F rank x).card ≤ 1 := by
  classical
  induction F using Finset.strongInductionOn
  rename_i F ih
  by_cases he : F.Nonempty
  · obtain ⟨z, hz, hzLeaf⟩ := hleaf F (fun _ h => h) he
    obtain ⟨previous, hpInj, hpBound⟩ := ih (F.erase z) (Finset.erase_ssubset hz)
      (fun U hU hU' => hleaf U (hU.trans (Finset.erase_subset ..)) hU')
    let rank (x : G) := if x = z then 0 else previous x + 1
    have hr₀ : rank z = 0 := by simp [rank]
    have hr₁ {x : G} (hx : x ≠ z) : rank x = previous x + 1 := by simp [rank, hx]
    refine ⟨rank, ?_, fun x hx => ?_⟩
    · intro x hx y hy hrs
      change x ∈ F at hx
      change y ∈ F at hy
      by_cases ex : x = z
      · by_contra en
        have ey : y ≠ z := fun he => en (ex.trans he.symm)
        rw [ex, hr₀, hr₁ ey] at hrs
        omega
      · have ey : y ≠ z := by
          intro eq
          rw [eq, hr₀, hr₁ ex] at hrs
          omega
        apply hpInj (Finset.mem_erase.mpr ⟨ex, hx⟩) (Finset.mem_erase.mpr ⟨ey, hy⟩)
        rw [hr₁ ex, hr₁ ey] at hrs
        omega
    · by_cases ex : x = z
      · subst x
        exact (Finset.card_le_card (fun _ hs => by
          simp only [laterNeighbors, Finset.mem_filter] at hs
          simp only [neighbors, Finset.mem_filter]
          exact ⟨hs.1, hs.2.1⟩)).trans hzLeaf
      · have hx' : x ∈ F.erase z := Finset.mem_erase.mpr ⟨ex, hx⟩
        apply le_trans (Finset.card_le_card ?_) (hpBound x hx')
        intro s hs
        simp only [laterNeighbors, Finset.mem_filter] at hs ⊢
        have hn : s * x ≠ z := by
          intro heq
          have hh := hs.2.2
          rw [heq, hr₀] at hh
          omega
        have hlt := hs.2.2
        rw [hr₁ ex, hr₁ hn] at hlt
        exact ⟨hs.1, Finset.mem_erase.mpr ⟨hn, hs.2.1⟩, by omega⟩
  · have hF : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    simp [hF]

private noncomputable def edgeSign {G : Type} [Group G] (F : Finset G)
    (rank : G → ℕ) (s x : G) : ℝ := by
  classical
  exact if x ∈ F then
    if s * x ∈ F ∧ rank x < rank (s * x) then -1 else 1
  else
    if s * x ∈ F then -1 else 0

private theorem edgeSign_flip {G : Type} [Group G] {F : Finset G} {rank : G → ℕ}
    (hRank : Set.InjOn rank (↑F : Set G)) {s : G} (hInv : s * s = 1) (hs : s ≠ 1)
    (x : G) : edgeSign F rank s (s * x) = - edgeSign F rank s x := by
  classical
  have swap : s * (s * x) = x := by rw [← mul_assoc, hInv, one_mul]
  by_cases hx : x ∈ F <;> by_cases hy : s * x ∈ F
  · have he : rank x ≠ rank (s * x) := by
      intro hr
      apply hs
      exact mul_right_cancel ((hRank hx hy hr).symm.trans (one_mul x).symm)
    by_cases hLt : rank x < rank (s * x)
    · have hr : ¬ rank (s * x) < rank x := by omega
      simp [edgeSign, swap, hx, hy, hLt, hr]
    · have hr : rank (s * x) < rank x := by omega
      simp [edgeSign, swap, hx, hy, hLt, hr]
  · simp [edgeSign, swap, hx, hy]
  · simp [edgeSign, swap, hx, hy]
  · simp [edgeSign, swap, hx, hy]

private theorem edgeSign_abs {G : Type} [Group G] (F : Finset G) (rank : G → ℕ) (s x : G) :
    |edgeSign F rank s x| ≤ 1 := by
  classical
  unfold edgeSign
  split <;> split <;> norm_num

private theorem signs_sum_at_least_one {G : Type} [Group G] {E F : Finset G}
    (hE : E.card = 3) {rank : G → ℕ} {x : G} (hx : x ∈ F)
    (hLater : (laterNeighbors E F rank x).card ≤ 1) :
    1 ≤ ∑ s ∈ E, edgeSign F rank s x := by
  classical
  let late (s : G) : Prop := s * x ∈ F ∧ rank x < rank (s * x)
  have he (s : G) : edgeSign F rank s x = 1 - if late s then 2 else 0 := by
    by_cases h : late s <;> norm_num [edgeSign, hx, late, h]
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const]
  simp only [nsmul_eq_mul, mul_one, hE, Nat.cast_ofNat]
  have hc : ((E.filter late).card : ℝ) ≤ 1 := by exact_mod_cast hLater
  linarith


private theorem edgeSign_discrepancy_bound {G : Type} [Group G] {F : Finset G} {rank : G → ℕ}
    (hRank : Set.InjOn rank (↑F : Set G)) {s : G} (hInv : s * s = 1) (hs : s ≠ 1)
    {p : G → ℝ} (hZero : ∀ y, y ∉ F → p y = 0) :
    2 * (∑ y ∈ F, p y * edgeSign F rank s y) ≤ error F s p := by
  classical
  let T := translatedSupport F s
  let sign (x : G) := edgeSign F rank s x
  have hSwap (x : G) : s * (s * x) = x := by rw [← mul_assoc, hInv, one_mul]
  have hFlip (x : G) : sign (s * x) = - sign x := edgeSign_flip hRank hInv hs x
  have hT (x : G) (hx : x ∈ T) : s * x ∈ T := by
    simp only [T, translatedSupport, Finset.mem_union, Finset.mem_image] at hx ⊢
    rcases hx with hxF | ⟨y, hy, hyx⟩
    · exact Or.inr ⟨x, hxF, rfl⟩
    · exact Or.inl (by rw [← hyx, hSwap]; exact hy)
  have hPerm : (∑ y ∈ T, p (s * y) * sign (s * y)) = ∑ y ∈ T, p y * sign y := by
    exact Finset.sum_bij' (fun x _ => s * x) (fun x _ => s * x)
      hT hT (fun x _ => hSwap x) (fun x _ => hSwap x) (fun _ _ => rfl)
  have hSumF : ∑ y ∈ F, p y * sign y = ∑ y ∈ T, p y * sign y := by
    apply Finset.sum_subset
    · intro y hy
      simp [T, translatedSupport, hy]
    · intro y _ hy
      rw [hZero y hy, zero_mul]
  have hCross : ∑ y ∈ T, p (s * y) * sign y = -(∑ y ∈ T, p y * sign y) := by
    calc
      _ = ∑ y ∈ T, -(p (s * y) * sign (s * y)) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [hFlip]
        ring
      _ = _ := by rw [Finset.sum_neg_distrib, hPerm]
  have hError : error F s p = ∑ y ∈ T, |p y - p (s * y)| := by
    unfold error
    rw [inv_eq_of_mul_eq_one_right hInv]
    exact Finset.sum_congr rfl (fun _ _ => abs_sub_comm _ _)
  change 2 * (∑ y ∈ F, p y * sign y) ≤ error F s p
  rw [hSumF, hError]
  calc
    _ = ∑ y ∈ T, (p y - p (s * y)) * sign y := by
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, hCross]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro y _
      calc
        _ ≤ |(p y - p (s * y)) * sign y| := le_abs_self _
        _ = |p y - p (s * y)| * |sign y| := abs_mul _ _
        _ ≤ |p y - p (s * y)| * 1 :=
          mul_le_mul_of_nonneg_left (edgeSign_abs _ _ _ _) (abs_nonneg _)
        _ = _ := mul_one _

/-- Three involutions with a leaf in every nonempty subset of the support
cannot preserve a probability on that support up to error one-half. -/
theorem no_weights_on_leaf_support {G : Type} [Group G] (H : Subgroup G) [Finite H]
    {E F : Finset G} (hE : E.card = 3) (hH : ∀ s ∈ E, s ∈ H)
    (hInv : ∀ s ∈ E, s * s = 1 ∧ s ≠ 1)
    (hleaf : ∀ U : Finset G, U ⊆ F → U.Nonempty →
      ∃ z ∈ U, (neighbors E U z).card ≤ 1) :
    ¬ AdmitsWeights E F (1 / 2) := by
  classical
  intro h
  obtain ⟨p, hNonneg, hZero, hMass, hErr⟩ := average_finite_subgroup H hH h
  obtain ⟨rank, hRank, hLater⟩ := rank_of_leaves E F hleaf
  let score (s : G) := ∑ y ∈ F, p y * edgeSign F rank s y
  have hLower : 1 ≤ ∑ s ∈ E, score s := by
    unfold score
    rw [Finset.sum_comm, ← hMass]
    apply Finset.sum_le_sum
    intro y hy
    rw [← Finset.mul_sum]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (signs_sum_at_least_one hE hy (hLater y hy)) (hNonneg y)
  have hUpper : 2 * (∑ s ∈ E, score s) ≤ (3 : ℝ) / 2 := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ s ∈ E, (1 / 2 : ℝ) := by
        apply Finset.sum_le_sum
        intro s hs
        exact (edgeSign_discrepancy_bound hRank (hInv s hs).1 (hInv s hs).2 hZero).trans (hErr s hs)
      _ = _ := by simp [hE]; norm_num
  linarith

/-- A family of finite subgroups with uniformly large neighborhoods that
look like a three-generator tree obstructs the exact uniformity predicate. -/
theorem not_uniformly_exact_of_tree_neighborhoods {G : Type} [Group G]
    (h : ∀ bound : ℕ, ∃ (H : Subgroup G) (E : Finset G),
      Finite H ∧ E.card = 3 ∧ (∀ s ∈ E, s ∈ H ∧ s * s = 1 ∧ s ≠ 1) ∧
      ∀ U : Finset G, U.card ≤ bound → U.Nonempty → ∃ z ∈ U, (neighbors E U z).card ≤ 1) :
    ¬ UniformlyExact G := by
  rintro ⟨bound, hb⟩
  obtain ⟨H, E, hHfinite, hEcard, hE, hLeaf⟩ := h (bound 3 (1 / 2))
  have : Finite H := hHfinite
  obtain ⟨F, hF, hWeight⟩ := hb E (1 / 2) (by norm_num)
  rw [hEcard] at hF
  exact no_weights_on_leaf_support H hEcard (fun s hs => (hE s hs).1)
    (fun s hs => (hE s hs).2)
    (fun U hU hu => hLeaf U ((Finset.card_le_card hU).trans hF) hu) hWeight


private def backwardWord {G : Type} (move : ℕ → G) (start : ℕ) : ℕ → List G
  | 0 => []
  | k + 1 => move (start + k) :: backwardWord move start k

/-- Absence of short nonempty reduced relations supplies the leaf property
needed by the finite-support obstruction. -/
theorem small_support_has_leaf {G : Type} [Group G] {E U : Finset G} {bound : ℕ}
    (hSize : U.card ≤ bound) (hNonempty : U.Nonempty)
    (hRelations : ∀ w : List G, w.length ≤ bound → w ≠ [] →
      w.IsChain (· ≠ ·) → (∀ s ∈ w, s ∈ E) → w.prod ≠ 1) :
    ∃ z ∈ U, (neighbors E U z).card ≤ 1 := by
  classical
  by_contra! hNone
  let State := {x : G // x ∈ U} × G
  have choose_move (u : State) : ∃ s : G, s ∈ E ∧ s * u.1.val ∈ U ∧ s ≠ u.2 := by
    by_contra! hn
    have hSub : neighbors E U u.1.val ⊆ {u.2} := by
      intro s hs
      simp only [neighbors, Finset.mem_filter] at hs
      exact Finset.mem_singleton.mpr (hn s hs.1 hs.2)
    have hBoth := Finset.card_le_card hSub
    rw [Finset.card_singleton] at hBoth
    exact (not_le_of_gt (hNone _ u.1.property)) hBoth
  let next (u : State) : State :=
    let s := Classical.choose (choose_move u)
    have hs := Classical.choose_spec (choose_move u)
    (⟨s * u.1.val, hs.2.1⟩, s)
  obtain ⟨root, hRoot⟩ := hNonempty
  let state (n : ℕ) : State := (next^[n]) (⟨root, hRoot⟩, 1)
  let point (n : ℕ) : G := (state n).1.val
  let move (n : ℕ) : G := (state (n + 1)).2
  have hNext (n : ℕ) : state (n + 1) = next (state n) := by
    exact Function.iterate_succ_apply' next n _
  have hMove (n : ℕ) : move n ∈ E ∧ point (n + 1) = move n * point n ∧ move n ≠ (state n).2 := by
    have hh := Classical.choose_spec (choose_move (state n))
    simp only [move, point, hNext n, next]
    exact ⟨hh.1, trivial, hh.2.2⟩
  have hDiff (n : ℕ) : move (n + 1) ≠ move n := (hMove (n + 1)).2.2
  have hRepeat : ∃ i j : Fin (U.card + 1), i ≠ j ∧ point i.val = point j.val := by
    by_contra! he
    have hInj : Function.Injective (fun i : Fin (U.card + 1) => (state i.val).1) := by
      intro i j hij
      by_contra hne
      exact he i j hne (congrArg Subtype.val hij)
    have hCard := Fintype.card_le_of_injective _ hInj
    simp at hCard
  have hIncreasing : ∃ i j : Fin (U.card + 1), i < j ∧ point i.val = point j.val := by
    obtain ⟨i, j, hn, he⟩ := hRepeat
    rcases lt_or_gt_of_ne hn with hl | hr
    · exact ⟨i, j, hl, he⟩
    · exact ⟨j, i, hr, he.symm⟩
  obtain ⟨i, j, hij, hj⟩ := hIncreasing
  let d := j.val - i.val
  have hPos : 0 < d := Nat.sub_pos_of_lt hij
  have hEnd : i.val + d = j.val := Nat.add_sub_of_le hij.le
  let w := backwardWord move i.val d
  have hLen (k : ℕ) : (backwardWord move i.val k).length = k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [backwardWord, ih]
  have hMem (k : ℕ) : ∀ s ∈ backwardWord move i.val k, s ∈ E := by
    induction k with
    | zero => simp [backwardWord]
    | succ k ih =>
      intro s hs
      rcases List.mem_cons.mp hs with rfl | ht
      · exact (hMove _).1
      · exact ih _ ht
  have hWChain (k : ℕ) : (backwardWord move i.val k).IsChain (· ≠ ·) := by
    induction k with
    | zero => exact List.IsChain.nil
    | succ k ih =>
      cases k with
      | zero => exact List.IsChain.singleton _
      | succ k =>
        apply List.isChain_cons_cons.mpr
        exact ⟨by simpa only [Nat.add_assoc] using hDiff (i.val + k), ih⟩
  have hProd (k : ℕ) : (backwardWord move i.val k).prod * point i.val = point (i.val + k) := by
    induction k with
    | zero => simp [backwardWord]
    | succ k ih =>
      simp only [backwardWord, List.prod_cons, mul_assoc, ih]
      simpa only [Nat.add_assoc] using (hMove (i.val + k)).2.1.symm
  have hOne : w.prod = 1 := by
    apply mul_right_cancel (b := point i.val)
    simpa only [one_mul, w, hEnd, ← hj] using hProd d
  apply hRelations w (by dsimp [w]; rw [hLen]; omega) ?_ (hWChain d) (hMem d) hOne
  intro he
  have hh : w.length = d := hLen d
  rw [he, List.length_nil] at hh
  omega


open scoped Matrix
open Polynomial


private def axisU (i : Fin 3) : Fin 2 → ZMod 2 :=
  ![![1, 0], ![0, 1], ![1, 1]] i

private def axisV (i : Fin 3) : Fin 2 → ZMod 2 :=
  ![![0, 1], ![1, 0], ![1, 1]] i

private def outer (i j : Fin 3) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  fun a b => axisU i a * axisV j b

private theorem pairing (i j : Fin 3) :
    (∑ a : Fin 2, axisV i a * axisU j a) = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> decide

private theorem outer_mul (i j k l : Fin 3) :
    outer i j * outer k l = if j = k then 0 else outer i l := by
  classical
  ext a b
  rw [Matrix.mul_apply]
  change (∑ m : Fin 2, (axisU i a * axisV j m) * (axisU k m * axisV l b)) =
    (if j = k then 0 else outer i l) a b
  have h :
    (∑ m : Fin 2, (axisU i a * axisV j m) * (axisU k m * axisV l b)) =
      axisU i a * (∑ m : Fin 2, axisV j m * axisU k m) * axisV l b := by
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [h, pairing]
  split_ifs <;> simp [outer]

private theorem outer_ne_zero (i j : Fin 3) : outer i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> decide

private noncomputable def pencil (i : Fin 3) : Matrix (Fin 2) (Fin 2) ((ZMod 2)[X]) :=
  fun a b => (1 : Matrix (Fin 2) (Fin 2) ((ZMod 2)[X])) a b +
    C (outer i i a b) * X

private def degreeBound {R : Type*} [Semiring R]
    (M : Matrix (Fin 2) (Fin 2) R[X]) (n : ℕ) : Prop :=
  ∀ a b, (M a b).natDegree ≤ n

private def coeffMatrix {R : Type*} [Semiring R]
    (M : Matrix (Fin 2) (Fin 2) R[X]) (n : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  fun a b => (M a b).coeff n

private theorem degreeBound_mul {R : Type*} [Semiring R]
    {M N : Matrix (Fin 2) (Fin 2) R[X]} {m n : ℕ}
    (hm : degreeBound M m) (hn : degreeBound N n) :
    degreeBound (M * N) (m + n) := by
  intro a b
  rw [Matrix.mul_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hm a i) (hn i b))

private theorem coeffMatrix_mul {R : Type*} [Semiring R]
    {M N : Matrix (Fin 2) (Fin 2) R[X]} {m n : ℕ}
    (hm : degreeBound M m) (hn : degreeBound N n) :
    coeffMatrix (M * N) (m + n) = coeffMatrix M m * coeffMatrix N n := by
  ext a b
  simp only [coeffMatrix, Matrix.mul_apply, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl (fun i _ => Polynomial.coeff_mul_add_eq_of_natDegree_le (hm a i) (hn i b))

private theorem pencil_degree (i : Fin 3) : degreeBound (pencil i) 1 := by
  intro a b
  unfold pencil
  apply (Polynomial.natDegree_add_le_of_le (m := 1) (n := 1))
  · by_cases h : a = b <;> simp [Matrix.one_apply, h]
  · exact Polynomial.natDegree_mul_le.trans (by simp)

private theorem pencil_top (i : Fin 3) : coeffMatrix (pencil i) 1 = outer i i := by
  ext a b
  simp only [coeffMatrix, pencil, Polynomial.coeff_add, Polynomial.coeff_C_mul_X]
  by_cases h : a = b <;> simp [Matrix.one_apply, Polynomial.coeff_one, h]

private noncomputable def pencilWord (w : List (Fin 3)) : Matrix (Fin 2) (Fin 2) ((ZMod 2)[X]) :=
  (w.map pencil).prod

private theorem pencilWord_top (i : Fin 3) (w : List (Fin 3))
    (h : (i :: w).IsChain (· ≠ ·)) :
    degreeBound (pencilWord (i :: w)) (w.length + 1) ∧
      coeffMatrix (pencilWord (i :: w)) (w.length + 1) = outer i ((i :: w).getLast (by simp)) := by
  induction w generalizing i with
  | nil => simpa [pencilWord] using And.intro (pencil_degree i) (pencil_top i)
  | cons j w ih =>
    obtain ⟨hij, htail⟩ := List.isChain_cons_cons.mp h
    obtain ⟨hD, hT⟩ := ih j htail
    have hD' := degreeBound_mul (pencil_degree i) hD
    have hT' := coeffMatrix_mul (pencil_degree i) hD
    rw [pencil_top, hT, outer_mul, if_neg hij] at hT'
    simpa [pencilWord, Nat.add_comm 1] using And.intro hD' hT'

private theorem pencilWord_ne_one (w : List (Fin 3)) (hNe : w ≠ []) (h : w.IsChain (· ≠ ·)) :
    pencilWord w ≠ 1 := by
  obtain ⟨i, t, rfl⟩ := List.exists_cons_of_ne_nil hNe
  intro he
  have hP := (pencilWord_top i t h).2
  rw [he] at hP
  have hZero : coeffMatrix (1 : Matrix (Fin 2) (Fin 2) ((ZMod 2)[X])) (t.length + 1) = 0 := by
    ext a b
    by_cases h : a = b <;> simp [coeffMatrix, Matrix.one_apply, Polynomial.coeff_one, h]
  rw [hZero] at hP
  exact outer_ne_zero i _ hP.symm

private theorem pencil_sq (i : Fin 3) : pencil i * pencil i = 1 := by
  have two_zero : (2 : (ZMod 2)[X]) = 0 := by
    rw [← Polynomial.C_ofNat, show (2 : ZMod 2) = 0 by decide, map_zero]
  have add_self_zero (p : (ZMod 2)[X]) : p + p = 0 := by
    rw [← two_mul, two_zero, zero_mul]
  apply Matrix.ext
  intro a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, pencil, outer, axisU, axisV,
      Matrix.one_apply, add_mul, mul_add, add_self_zero, add_assoc]
  all_goals
    rw [show X * X + (1 + (X + (X + X * X))) =
      1 + ((X + X) + (X * X + X * X)) by abel]
    simp [add_self_zero]

private noncomputable def generator {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (t : K) (i : Fin 3) : Matrix.GeneralLinearGroup (Fin 2) K :=
  let eval := (Polynomial.eval₂RingHom (algebraMap (ZMod 2) K) t).mapMatrix
  let M := eval (pencil i)
  ⟨M, M, by simpa only [map_mul, map_one] using congrArg eval (pencil_sq i),
         by simpa only [map_mul, map_one] using congrArg eval (pencil_sq i)⟩

private theorem generator_sq {K : Type*} [Field K] [Algebra (ZMod 2) K] (t : K) (i : Fin 3) :
    generator t i * generator t i = 1 := by
  exact Units.ext (generator t i).val_inv

private theorem evaluate_word {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (t : K) (w : List (Fin 3)) :
    ((w.map (generator t)).prod : Matrix (Fin 2) (Fin 2) K) =
      (Polynomial.eval₂RingHom (algebraMap (ZMod 2) K) t).mapMatrix (pencilWord w) := by
  induction w with
  | nil => simp [pencilWord]
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, Units.val_mul]
    let ev : Matrix (Fin 2) (Fin 2) ((ZMod 2)[X]) →+* Matrix (Fin 2) (Fin 2) K :=
      (Polynomial.eval₂RingHom (algebraMap (ZMod 2) K) t).mapMatrix
    change _ * _ = ev (pencil i * pencilWord w)
    rw [map_mul, ih]
    rfl

private theorem exists_specialization {K : Type*} [Field K] [Algebra (ZMod 2) K]
    [Infinite K] (N : ℕ) :
    ∃ t : K, ∀ w : List (Fin 3), w.length ≤ N → w ≠ [] → w.IsChain (· ≠ ·) →
      (w.map (generator t)).prod ≠ 1 := by
  classical
  let badWords : Set (List (Fin 3)) := {w | w.length ≤ N ∧ w ≠ [] ∧ w.IsChain (· ≠ ·)}
  let badPoints (w : List (Fin 3)) : Set K := {t | (w.map (generator t)).prod = 1}
  have hfinite : badWords.Finite := (List.finite_length_le _ N).subset (fun _ h => h.1)
  have hRoots (w : List (Fin 3)) (hw : w ∈ badWords) : (badPoints w).Finite := by
    have hne : pencilWord w ≠ 1 := pencilWord_ne_one w hw.2.1 hw.2.2
    obtain ⟨a, b, hab⟩ : ∃ a b, pencilWord w a b ≠ (1 : Matrix (Fin 2) (Fin 2) ((ZMod 2)[X])) a b := by
      by_contra! h
      exact hne (Matrix.ext h)
    let q : (ZMod 2)[X] := pencilWord w a b - (1 : Matrix (Fin 2) (Fin 2) ((ZMod 2)[X])) a b
    let p : K[X] := q.map (algebraMap (ZMod 2) K)
    have hp : p ≠ 0 := fun h => (sub_ne_zero.mpr hab)
      ((Polynomial.map_eq_zero_iff (algebraMap (ZMod 2) K).injective).mp h)
    apply (Polynomial.finite_setOfPred_isRoot hp).subset
    intro t ht
    change p.eval t = 0
    rw [Polynomial.eval_map]
    have hmat := evaluate_word t w
    change (w.map (generator t)).prod = 1 at ht
    rw [ht, Units.val_one] at hmat
    let ev := Polynomial.eval₂RingHom (algebraMap (ZMod 2) K) t
    have he : ev.mapMatrix (pencilWord w) = ev.mapMatrix (1 : Matrix (Fin 2) (Fin 2) ((ZMod 2)[X])) := by
      rw [hmat.symm, map_one]
    have hEntry := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M a b) he
    change ev (pencilWord w a b) = ev ((1 : Matrix (Fin 2) (Fin 2) ((ZMod 2)[X])) a b) at hEntry
    change ev q = 0
    rw [show q = _ - _ from rfl, map_sub, hEntry, sub_self]
  obtain ⟨t, ht⟩ := (hfinite.biUnion hRoots).exists_notMem
  refine ⟨t, ?_⟩
  intro w hw hne hchain he
  exact ht (Set.mem_iUnion₂.mpr ⟨w, ⟨hw, hne, hchain⟩, he⟩)

private abbrev K := AlgebraicClosure (ZMod 2)
private noncomputable abbrev Ambient := (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) K))

private theorem generator_map {L M : Type*} [Field L] [Field M]
    [Algebra (ZMod 2) L] [Algebra (ZMod 2) M] (f : L →ₐ[ZMod 2] M)
    (t : L) (i : Fin 3) :
    Matrix.GeneralLinearGroup.map f.toRingHom (generator t i) = generator (f t) i := by
  apply Units.ext
  apply Matrix.ext
  intro a b
  rw [Matrix.GeneralLinearGroup.map_apply]
  have hf : f.toRingHom.comp (algebraMap (ZMod 2) L) = algebraMap (ZMod 2) M :=
    RingHom.ext (fun x => f.commutes x)
  have he := Polynomial.hom_eval₂ (pencil i a b) (algebraMap (ZMod 2) L) f.toRingHom t
  rw [hf] at he
  exact he

private theorem finite_matrix_groups_avoid_relations (bound : ℕ) :
    ∃ (H : Subgroup Ambient) (E : Finset Ambient), Finite H ∧ E.card = 3 ∧
      (∀ s ∈ E, s ∈ H ∧ s * s = 1 ∧ s ≠ 1) ∧
      (∀ w : List Ambient, w.length ≤ bound → w ≠ [] → w.IsChain (· ≠ ·) →
        (∀ s ∈ w, s ∈ E) → w.prod ≠ 1) := by
  classical
  obtain ⟨t, ht⟩ := exists_specialization (K := K) (max bound 2)
  let L : IntermediateField (ZMod 2) K := IntermediateField.adjoin _ {t}
  have : FiniteDimensional (ZMod 2) L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral t)
  have : Finite L := Module.finite_of_finite (ZMod 2)
  let tL : L := ⟨t, IntermediateField.subset_adjoin _ _ (Set.mem_singleton t)⟩
  let toTop : Matrix.GeneralLinearGroup (Fin 2) K ≃* Ambient := Subgroup.topEquiv.symm
  let g : Fin 3 → Ambient := fun i => toTop (generator t i)
  let f : Matrix.GeneralLinearGroup (Fin 2) L →* Ambient :=
    toTop.toMonoidHom.comp (Matrix.GeneralLinearGroup.map L.val.toRingHom)
  let H := f.range
  have : Finite H := Finite.of_surjective f.rangeRestrict (by
    rintro ⟨z, x, hx⟩
    exact ⟨x, Subtype.ext hx⟩)
  have hmem (i : Fin 3) : g i ∈ H := by
    refine ⟨generator tL i, ?_⟩
    change toTop (Matrix.GeneralLinearGroup.map L.val.toRingHom (generator tL i)) =
      toTop (generator t i)
    rw [generator_map]
    rfl
  have hsquare (i : Fin 3) : g i * g i = 1 := by
    change toTop (generator t i) * toTop (generator t i) = 1
    rw [← map_mul, generator_sq, map_one]
  have hword (w : List (Fin 3)) (hw : w.length ≤ max bound 2)
      (hne : w ≠ []) (hc : w.IsChain (· ≠ ·)) : (w.map g).prod ≠ 1 := by
    intro he
    have hh : toTop (w.map (generator t)).prod = 1 := by
      change toTop.toMonoidHom (w.map (generator t)).prod = 1
      rw [MonoidHom.map_list_prod toTop.toMonoidHom, List.map_map]
      exact he
    exact ht w hw hne hc (toTop.injective (hh.trans (map_one toTop).symm))
  have hnontriv (i : Fin 3) : g i ≠ 1 := by
    simpa using hword [i] (by simp) (by simp) (List.IsChain.singleton _)
  have hg : Function.Injective g := by
    intro i j eq
    by_contra hne
    have hh := hword [i, j] (by simp) (by simp) (by simp [hne])
    apply hh
    simpa [← eq] using hsquare i
  let E := Finset.univ.image g
  refine ⟨H, E, inferInstance, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hg]
    simp
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
    exact ⟨hmem i, hsquare i, hnontriv i⟩
  · intro w hw hne hc hE
    have hLift : ∃ u : List (Fin 3), u.map g = w := by
      clear hw hne hc
      induction w with
      | nil => exact ⟨[], rfl⟩
      | cons s w ih =>
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hE s (by simp))
        obtain ⟨u, hu⟩ := ih (fun x hx => hE x (List.mem_cons_of_mem _ hx))
        exact ⟨i :: u, by simp [hi, hu]⟩
    obtain ⟨u, rfl⟩ := hLift
    refine hword u (by simpa using hw.trans (le_max_left bound 2)) (by simpa using hne) ?_
    exact List.isChain_of_isChain_map g (fun _ _ h => fun e => h (congrArg g e)) hc


/-- The algebraic closure of the two-element field contains finite matrix subgroups
with triples that avoid all reduced relations up to any prescribed length. -/
theorem not_uniformlyExact_linear_group : ¬ UniformlyExact Ambient := by
  apply not_uniformly_exact_of_tree_neighborhoods
  intro bound
  obtain ⟨H, E, hH, hcard, hE, hrel⟩ := finite_matrix_groups_avoid_relations bound
  exact ⟨H, E, hH, hcard, hE, fun U hU he => small_support_has_leaf hU he hrel⟩

end OMA.MO403908

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_403908.main) := by
  intro h
  exact OMA.MO403908.not_uniformlyExact_linear_group
    (h 2 (AlgebraicClosure (ZMod 2)) ⊤)
