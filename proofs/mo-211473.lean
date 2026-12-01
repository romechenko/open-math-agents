import OMAStatements.S_mo_211473

/-!
For a chosen sample schedule, partition words by their first balanced sampled prefix.
At each sample time the marginal balance probability is the corresponding sum of
first-hit probabilities times gap return probabilities.

The terminal consecutive schedule has smaller marginal probabilities and smaller
gaps. The last-return partition supplies nonnegative weights that sum each
column of the consecutive return kernel to one. Applying those weights proves
the comparison of total hit probabilities for every sample size.
-/

open OMA.S_mo_211473

namespace SampledBalances

abbrev Word (n : ℕ) := Fin (2 * n) → Bool

private def leftSlot {a n : ℕ} (h : a ≤ n) (i : Fin (2 * a)) : Fin (2 * n) :=
  ⟨i.val, by omega⟩

private def rightSlot {a n : ℕ} (h : a ≤ n) (i : Fin (2 * (n - a))) : Fin (2 * n) :=
  ⟨2 * a + i.val, by omega⟩

private def splitSlot {a n : ℕ} (h : a ≤ n) :
    Fin (2 * a) ⊕ Fin (2 * (n - a)) ≃ Fin (2 * n) where
  toFun := Sum.elim (leftSlot h) (rightSlot h)
  invFun i := if hi : i.val < 2 * a then .inl ⟨i.val, hi⟩
    else .inr ⟨i.val - 2 * a, by omega⟩
  left_inv := by
    rintro (i | i)
    · simp [leftSlot, i.isLt]
    · have hi : ¬2 * a + i.val < 2 * a := by omega
      simp [rightSlot, hi]
  right_inv := by
    intro i
    dsimp
    split
    · rfl
    · apply Fin.ext
      simp only [Sum.elim_inr, rightSlot]
      omega

private def leftWord {n a : ℕ} (h : a ≤ n) (w : Word n) : Word a :=
  fun i => w (leftSlot h i)

private def rightWord {n a : ℕ} (h : a ≤ n) (w : Word n) : Word (n-a) :=
  fun i => w (rightSlot h i)

private def splitWord {a n : ℕ} (h : a ≤ n) : Word n ≃ Word a × Word (n-a) :=
  ((splitSlot h).arrowCongr (Equiv.refl Bool)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ _)

private theorem splitWord_apply {a n : ℕ} (h : a ≤ n) (w : Word n) :
    splitWord h w = (leftWord h w, rightWord h w) := rfl

private noncomputable def ones {n : ℕ} (w : Word n) (s : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (2*n) => i.val < 2*s ∧ w i = true).card

private theorem ones_sum {n : ℕ} (w : Word n) (s : ℕ) :
    ones w s = ∑ i : Fin (2*n), if i.val < 2*s ∧ w i = true then 1 else 0 := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rfl

private theorem ones_split {a n : ℕ} (h : a ≤ n) (w : Word n) (s : ℕ) :
    ones w s = ones (leftWord h w) s + ones (rightWord h w) (s-a) := by
  classical
  simp only [ones_sum]
  rw [← Equiv.sum_comp (splitSlot h), Fintype.sum_sum_type]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  dsimp [splitSlot, rightSlot, rightWord]
  have he : (2 * a + j.val < 2 * s) = (j.val < 2 * (s - a)) := propext (by omega)
  simp only [he]
  split <;> rename_i hp <;> simp [hp]

private theorem ones_left {a n s : ℕ} (h : a ≤ n) (hs : s ≤ a) (w : Word n) :
    ones w s = ones (leftWord h w) s := by
  rw [ones_split h, Nat.sub_eq_zero_of_le hs]
  simp [ones]

private theorem balanced_left {a n s : ℕ} (h : a ≤ n) (hs : s ≤ a) (w : Word n) :
    BalancedAt w s ↔ BalancedAt (leftWord h w) s := by
  change ones w s = s ↔ ones (leftWord h w) s = s
  rw [ones_left h hs]

private theorem balanced_right {a n s : ℕ} (h : a ≤ n) (hs : a ≤ s) (w : Word n)
    (hw : BalancedAt w a) :
    BalancedAt w s ↔ BalancedAt (rightWord h w) (s-a) := by
  have hl : ones (leftWord h w) s = a := by
    have ha : ones (leftWord h w) a = a := (balanced_left h le_rfl w).mp hw
    calc
      _ = ones (leftWord h w) a := by
        unfold ones
        congr 1
        ext i
        have hi : i.val < 2 * s := by have := i.isLt; omega
        simp [hi]
      _ = a := ha
  change ones w s = s ↔ ones (rightWord h w) (s-a) = s-a
  rw [ones_split h, hl]
  omega

private noncomputable def count {n : ℕ} (P : Word n → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter P).card

private noncomputable def mass {n : ℕ} (P : Word n → Prop) : ℝ :=
  (count P : ℝ) / (4 : ℝ)^n

private theorem mass_nonneg {n : ℕ} (P : Word n → Prop) : 0 ≤ mass P := by
  unfold mass
  positivity

private theorem mass_congr {n : ℕ} {P Q : Word n → Prop} (h : ∀ w, P w ↔ Q w) :
    mass P = mass Q := by
  have e : P = Q := funext fun w => propext (h w)
  rw [e]

private theorem count_nat_card {n : ℕ} (P : Word n → Prop) :
    count P = Nat.card {w // P w} := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype P).symm

private theorem count_univ (n : ℕ) : count (fun _ : Word n => True) = 4^n := by
  classical
  simp [count, pow_mul]

private theorem mass_univ (n : ℕ) : mass (fun _ : Word n => True) = 1 := by
  rw [mass, count_univ]
  push_cast
  exact div_self (by positivity)

private theorem mass_split {a n : ℕ} (h : a ≤ n) (P : Word a → Prop)
    (Q : Word (n-a) → Prop) :
    mass (fun w => P (leftWord h w) ∧ Q (rightWord h w)) = mass P * mass Q := by
  classical
  let U := {w : Word n // P (leftWord h w) ∧ Q (rightWord h w)}
  let V := {uv : Word a × Word (n-a) // P uv.1 ∧ Q uv.2}
  have heq : U ≃ V :=
    (splitWord h).subtypeEquiv (fun w => by rw [splitWord_apply])
  have hc : count (fun w => P (leftWord h w) ∧ Q (rightWord h w)) = count P * count Q := by
    simp only [count_nat_card]
    exact (Nat.card_congr heq).trans ((Nat.card_congr (Equiv.subtypeProdEquivProd (p := P) (q := Q))).trans
      (Nat.card_prod _ _))
  unfold mass
  rw [hc, Nat.cast_mul, ← mul_div_mul_comm, ← pow_add, Nat.add_sub_of_le h]

private theorem mass_partition {n : ℕ} {ι : Type} (s : Finset ι) (P : ι → Word n → Prop)
    (h : ∀ i ∈ s, ∀ j ∈ s, ∀ w, P i w → P j w → i = j) :
    mass (fun w => ∃ i ∈ s, P i w) = ∑ i ∈ s, mass (P i) := by
  classical
  unfold mass
  rw [← Finset.sum_div]
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  unfold count
  calc
    _ = (s.biUnion (fun i => Finset.univ.filter (P i))).card := by
      apply congrArg Finset.card
      ext w
      simp
    _ = _ := by
      apply Finset.card_biUnion
      intro i hi j hj hij
      exact Finset.disjoint_left.mpr fun w hw hw' =>
        hij (h i hi j hj w (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hw').2)

end SampledBalances

namespace SampledBalances

private noncomputable def pReturn (n : ℕ) : ℝ :=
  mass (fun w : Word n => BalancedAt w n)

private theorem mass_balance {N a : ℕ} (h : a ≤ N) :
    mass (fun w : Word N => BalancedAt w a) = pReturn a := by
  calc
    _ = mass (fun w : Word N => BalancedAt (leftWord h w) a ∧
          (fun _ : Word (N-a) => True) (rightWord h w)) := by
      apply mass_congr
      intro w
      simpa using balanced_left h le_rfl w
    _ = _ := by
      rw [mass_split h (fun w => BalancedAt w a) (fun _ => True), mass_univ, mul_one, pReturn]

private def First {N k : ℕ} (times : Fin k → ℕ) (i : Fin k) (w : Word N) : Prop :=
  BalancedAt w (times i) ∧ ∀ j < i, ¬ BalancedAt w (times j)

private noncomputable def firstMass (N : ℕ) {k : ℕ} (times : Fin k → ℕ) (i : Fin k) : ℝ :=
  mass (fun w : Word N => First times i w)

private theorem first_unique {N k : ℕ} {times : Fin k → ℕ} {i j : Fin k} {w : Word N}
    (hi : First times i w) (hj : First times j w) : i = j := by
  rcases lt_trichotomy i j with hij | e | hji
  · exact (hj.2 i hij hi.1).elim
  · exact e
  · exact (hi.2 j hji hj.1).elim

private theorem first_exists {N k : ℕ} {times : Fin k → ℕ} {w : Word N}
    (h : ∃ i, BalancedAt w (times i)) : ∃ i, First times i w := by
  classical
  let s := Finset.univ.filter (fun i : Fin k => BalancedAt w (times i))
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  refine ⟨s.min' hs, (Finset.mem_filter.mp (s.min'_mem hs)).2, fun j hj hb => ?_⟩
  exact (not_le_of_gt hj) (s.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩))

private theorem hit_sum (N : ℕ) {k : ℕ} (times : Fin k → ℕ) :
    mass (fun w : Word N => ∃ i, BalancedAt w (times i)) = ∑ i, firstMass N times i := by
  calc
    _ = mass (fun w : Word N => ∃ i ∈ (Finset.univ : Finset (Fin k)), First times i w) := by
      apply mass_congr
      intro w
      simpa only [Finset.mem_univ, true_and] using
        (show (∃ i, BalancedAt w (times i)) ↔ ∃ i, First times i w from
          ⟨first_exists, fun ⟨i, hi⟩ => ⟨i, hi.1⟩⟩)
    _ = _ := mass_partition _ _ (fun _ _ _ _ _ => first_unique)

private theorem first_left {N k : ℕ} (times : Fin k → ℕ) (ht : Monotone times)
    (i : Fin k) (h : times i ≤ N) (w : Word N) :
    First times i w ↔ First times i (leftWord h w) := by
  unfold First
  rw [balanced_left h le_rfl]
  constructor <;> intro hi <;> refine ⟨hi.1, fun j hj hb => hi.2 j hj ?_⟩
  · exact (balanced_left h (ht hj.le) w).mpr hb
  · exact (balanced_left h (ht hj.le) w).mp hb

private theorem first_cut {N k : ℕ} (times : Fin k → ℕ) (ht : Monotone times)
    (i j : Fin k) (hji : j ≤ i) (hi : times i ≤ N) :
    mass (fun w : Word N => First times j w ∧ BalancedAt w (times i)) =
      firstMass N times j * pReturn (times i - times j) := by
  have hj := (ht hji).trans hi
  have hFirst : firstMass N times j = firstMass (times j) times j := by
    calc
      _ = mass (fun w : Word N => First times j (leftWord hj w) ∧
              (fun _ : Word (N-times j) => True) (rightWord hj w)) := by
        apply mass_congr
        intro w
        simpa using first_left times ht j hj w
      _ = _ := by
        rw [mass_split hj (fun w => First times j w) (fun _ => True), mass_univ, mul_one, firstMass]
  rw [hFirst]
  let hgap : times i - times j ≤ N - times j := by omega
  have hdiff := ht hji
  calc
    _ = mass (fun w : Word N => First times j (leftWord hj w) ∧
          BalancedAt (rightWord hj w) (times i - times j)) := by
      apply mass_congr
      intro w
      constructor
      · intro h
        exact ⟨(first_left times ht j hj w).mp h.1, (balanced_right hj hdiff w h.1.1).mp h.2⟩
      · intro h
        have hf := (first_left times ht j hj w).mpr h.1
        exact ⟨hf, (balanced_right hj hdiff w hf.1).mpr h.2⟩
    _ = _ := by
      rw [mass_split hj (fun w => First times j w) (fun w => BalancedAt w (times i - times j)),
        mass_balance hgap, firstMass]

private theorem balance_sum {N k : ℕ} (times : Fin k → ℕ) (ht : Monotone times)
    (hb : ∀ i, times i ≤ N) (i : Fin k) :
    pReturn (times i) = ∑ j : Fin k, if j ≤ i then
      firstMass N times j * pReturn (times i - times j) else 0 := by
  classical
  let s := Finset.univ.filter (fun j : Fin k => j ≤ i)
  calc
    _ = mass (fun w : Word N => BalancedAt w (times i)) := (mass_balance (hb i)).symm
    _ = mass (fun w : Word N => ∃ j ∈ s, First times j w ∧ BalancedAt w (times i)) := by
      apply mass_congr
      intro w
      constructor
      · intro hw
        obtain ⟨j, hj⟩ := first_exists (show ∃ j, BalancedAt w (times j) from ⟨i, hw⟩)
        have hji : j ≤ i := le_of_not_gt fun hg => hj.2 i hg hw
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, hj, hw⟩
      · rintro ⟨_, _, _, hw⟩
        exact hw
    _ = ∑ j ∈ s, mass (fun w : Word N => First times j w ∧ BalancedAt w (times i)) :=
      mass_partition _ _ (fun _ _ _ _ _ h h' => first_unique h.1 h'.1)
    _ = ∑ j ∈ s, firstMass N times j * pReturn (times i - times j) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact first_cut times ht i j (Finset.mem_filter.mp hj).2 (hb i)
    _ = _ := Finset.sum_filter _ _

private def NoReturn {n : ℕ} (w : Word n) : Prop :=
  ∀ r : ℕ, 0 < r → r ≤ n → ¬ BalancedAt w r

private noncomputable def qAvoid (n : ℕ) : ℝ :=
  mass (fun w : Word n => NoReturn w)

private def Last {n : ℕ} (i : ℕ) (w : Word n) : Prop :=
  BalancedAt w i ∧ ∀ r : ℕ, i < r → r ≤ n → ¬ BalancedAt w r

private theorem last_cut {n i : ℕ} (hi : i ≤ n) :
    mass (fun w : Word n => Last i w) = pReturn i * qAvoid (n-i) := by
  calc
    _ = mass (fun w : Word n => BalancedAt (leftWord hi w) i ∧
          NoReturn (rightWord hi w)) := by
      apply mass_congr
      intro w
      constructor
      · intro h
        refine ⟨(balanced_left hi le_rfl w).mp h.1, fun r hr hn hb => ?_⟩
        have e : i+r-i = r := by omega
        apply h.2 (i+r) (by omega) (by omega)
        apply (balanced_right hi (show i ≤ i+r by omega) w h.1).mpr
        simpa only [e] using hb
      · intro h
        have hp := (balanced_left hi le_rfl w).mpr h.1
        exact ⟨hp, fun r hr hn hb => h.2 (r-i) (by omega) (by omega)
          ((balanced_right hi hr.le w hp).mp hb)⟩
    _ = _ := mass_split hi (fun w => BalancedAt w i) (fun w => NoReturn w)

private theorem avoidance_weights (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), pReturn i * qAvoid (n-i) = 1 := by
  classical
  have hex (w : Word n) : ∃ i ∈ Finset.range (n+1), Last i w := by
    let s := (Finset.range (n+1)).filter fun i => BalancedAt w i
    have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      by simp [BalancedAt]⟩⟩
    have ht := Finset.mem_filter.mp (s.max'_mem hs)
    refine ⟨s.max' hs, ht.1, ht.2, fun r hr hn hb => ?_⟩
    exact (not_le_of_gt hr) (s.le_max' _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hb⟩))
  calc
    _ = ∑ i ∈ Finset.range (n+1), mass (fun w : Word n => Last i w) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (last_cut (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).symm
    _ = mass (fun w : Word n => ∃ i ∈ Finset.range (n+1), Last i w) := by
      symm
      apply mass_partition
      intro i hi j hj w h h'
      rcases lt_trichotomy i j with hij | e | hji
      · exact (h.2 j hij (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) h'.1).elim
      · exact e
      · exact (h'.2 i hji (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) h.1).elim
    _ = mass (fun _ : Word n => True) := mass_congr fun w => ⟨fun _ => trivial, fun _ => hex w⟩
    _ = _ := mass_univ n

end SampledBalances

namespace SampledBalances

private theorem pReturn_formula (n : ℕ) : pReturn n = (Nat.centralBinom n : ℝ) / (4 : ℝ)^n := by
  classical
  have hb (i : Fin (2 * n)) : i.val < 2 * n := i.isLt
  let s : Finset (Finset (Fin (2*n))) := Finset.univ.powersetCard n
  let e : {w : Word n // BalancedAt w n} ≃ (↥s) := {
    toFun := fun w => ⟨Finset.univ.filter (fun i => w.val i = true), by
      simp only [s, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      simpa only [BalancedAt, hb, true_and] using w.property⟩
    invFun := fun t => ⟨fun i => decide (i ∈ t.val), by
      have hc := (Finset.mem_powersetCard.mp t.property).2
      have hs : (Finset.univ.filter fun i : Fin (2*n) =>
          i.val < 2*n ∧ decide (i ∈ t.val) = true) = t.val := by
        ext i
        simp
      unfold BalancedAt
      simpa only [hs] using hc⟩
    left_inv := by
      intro w
      apply Subtype.ext
      funext i
      cases hi : w.val i <;> simp [hi]
    right_inv := by
      intro t
      apply Subtype.ext
      ext i
      simp }
  have hc : count (fun w : Word n => BalancedAt w n) = Nat.centralBinom n := by
    rw [count_nat_card, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
    simp [s, Finset.card_powersetCard, Nat.centralBinom]
  rw [pReturn, mass, hc]

private theorem pReturn_antitone : Antitone pReturn := by
  apply antitone_nat_of_succ_le
  intro n
  simp only [pReturn_formula]
  have hc : Nat.centralBinom (n+1) ≤ 4 * Nat.centralBinom n := by
    apply Nat.le_of_mul_le_mul_left (c := n+1) _ (by omega)
    rw [Nat.succ_mul_centralBinom_succ, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hr : (Nat.centralBinom (n+1) : ℝ) ≤ 4 * (Nat.centralBinom n : ℝ) := by exact_mod_cast hc
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [pow_succ]
  calc
    _ ≤ (4 * (Nat.centralBinom n : ℝ)) * 4^n := mul_le_mul_of_nonneg_right hr (by positivity)
    _ = _ := by ring

private noncomputable def kernel {k : ℕ} (i j : Fin k) : ℝ :=
  if j ≤ i then pReturn (i.val-j.val) else 0

private noncomputable def weight {k : ℕ} (i : Fin k) : ℝ :=
  qAvoid (k-1-i.val)

private theorem weights_column {k : ℕ} (j : Fin k) :
    ∑ i : Fin k, weight i * kernel i j = 1 := by
  classical
  have he (i : Fin k) : weight i * kernel i j =
      if j.val ≤ i.val then pReturn (i.val-j.val) * qAvoid (k-1-i.val) else 0 := by
    simp only [weight, kernel]
    split <;> rename_i h
    · rw [if_pos (show j.val ≤ i.val from h), mul_comm]
    · rw [if_neg (show ¬j.val ≤ i.val from h), mul_zero]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    if j.val ≤ i then pReturn (i-j.val) * qAvoid (k-1-i) else 0)]
  rw [← Finset.sum_filter]
  have hs : (Finset.range k).filter (fun i => j.val ≤ i) = Finset.Ico j.val k := by
    ext i
    simp [and_comm]
  rw [hs, Finset.sum_Ico_eq_sum_range]
  rw [show k-j.val = k-1-j.val+1 by omega]
  rw [← avoidance_weights (k-1-j.val)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show j.val+i-j.val = i by omega,
      show k-1-(j.val+i) = k-1-j.val-i by omega]

private theorem weighted_sum {k : ℕ} (f : Fin k → ℝ) :
    ∑ i : Fin k, weight i * (∑ j : Fin k, f j * kernel i j) = ∑ j : Fin k, f j := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ∑ i : Fin k, f j * (weight i * kernel i j) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [← Finset.mul_sum, weights_column, mul_one]

private theorem gap_le {k : ℕ} {s : Fin k → ℕ} (hs : StrictMono s) {a b : ℕ}
    (ha : a < k) (hab : a ≤ b) (hb : b < k) :
    s ⟨a, ha⟩ + (b-a) ≤ s ⟨b, hb⟩ := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hb' : b < k := by omega
    have h₀ := ih hb'
    have h₁ := hs (show (⟨b, hb'⟩ : Fin k) < ⟨b+1, hb⟩ from Nat.lt_succ_self b)
    omega

private def dense (N k : ℕ) (i : Fin k) : ℕ := N + 1 - k + i.val

private theorem dense_strict (N k : ℕ) : StrictMono (dense N k) := by
  intro i j hij
  exact Nat.add_lt_add_left hij _

private theorem dense_le {N k : ℕ} (hk : k ≤ N) (i : Fin k) : dense N k i ≤ N := by
  unfold dense
  have := i.isLt
  omega

private theorem compare_schedules {N k : ℕ} (hk : k ≤ N) (s : Fin k → ℕ)
    (hs : StrictMono s) (hb : ∀ i, s i ≤ N) :
    mass (fun w : Word N => ∃ i : Fin k, BalancedAt w (dense N k i)) ≤
      mass (fun w : Word N => ∃ i : Fin k, BalancedAt w (s i)) := by
  classical
  rw [hit_sum, hit_sum, ← weighted_sum (firstMass N (dense N k)),
    ← weighted_sum (firstMass N s)]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg _)
  have hDense :
      (∑ j : Fin k, firstMass N (dense N k) j * kernel i j) = pReturn (dense N k i) := by
    rw [balance_sum (dense N k) (dense_strict N k).monotone (dense_le hk) i]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j ≤ i
    · simp only [kernel, if_pos h, dense, Nat.add_sub_add_left]
    · simp only [kernel, if_neg h, mul_zero]
  rw [hDense]
  have hi : s i ≤ dense N k i := by
    have hil : i.val < k := i.isLt
    have hlast : k-1 < k := by omega
    have h : s i + (k-1-i.val) ≤ s ⟨k-1, hlast⟩ :=
      gap_le hs hil (show i.val ≤ k-1 by omega) hlast
    have hN := hb ⟨k-1, hlast⟩
    unfold dense
    omega
  calc
    _ ≤ pReturn (s i) := pReturn_antitone hi
    _ = ∑ j : Fin k, if j ≤ i then firstMass N s j * pReturn (s i-s j) else 0 :=
      balance_sum s hs.monotone hb i
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : j ≤ i
      · simp only [if_pos hj, kernel]
        apply mul_le_mul_of_nonneg_left _ (mass_nonneg _)
        apply pReturn_antitone
        have h : s j + (i.val-j.val) ≤ s i := gap_le hs j.isLt hj i.isLt
        omega
      · simp [hj, kernel]

private theorem schedule_range {N k : ℕ} (hk : k ≤ N) (w : Word N) :
    (∃ i : Fin k, BalancedAt w (dense N k i)) ↔
      ∃ s ∈ terminalTimes N k, BalancedAt w s := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨dense N k i, Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, dense_le hk i⟩, hi⟩
  · rintro ⟨s, hs, hb⟩
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hs
    have hi : s - (N + 1 - k) < k := by omega
    refine ⟨⟨s - (N + 1 - k), hi⟩, ?_⟩
    simpa only [dense, Nat.add_sub_of_le hl] using hb

theorem terminal_minimum (N k : ℕ) (hk : k ≤ N) (times : Finset ℕ)
    (ht : times ⊆ Finset.Icc 1 N) (hc : times.card = k) :
    hitCount N (terminalTimes N k) ≤ hitCount N times := by
  let e := times.orderIsoOfFin hc
  let s (i : Fin k) : ℕ := (e i).val
  have hsm : StrictMono s := fun _ _ h => e.strictMono h
  have hb (i : Fin k) : s i ≤ N := (Finset.mem_Icc.mp (ht (e i).property)).2
  have he (w : Word N) : (∃ i : Fin k, BalancedAt w (s i)) ↔
      ∃ j ∈ times, BalancedAt w j := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨s i, (e i).property, hi⟩
    · rintro ⟨j, hj, hw⟩
      refine ⟨e.symm ⟨j, hj⟩, ?_⟩
      simpa only [s, e.apply_symm_apply] using hw
  have inequality := compare_schedules hk s hsm hb
  rw [mass_congr (schedule_range hk), mass_congr he] at inequality
  have hm (T : Finset ℕ) : mass (fun w : Word N => ∃ s ∈ T, BalancedAt w s) =
      (hitCount N T : ℝ) / 4^N := by
    classical
    unfold mass count hitCount
    congr 1
    norm_cast
    apply congrArg Finset.card
    ext w
    simp
  rw [hm, hm] at inequality
  have hcast : (hitCount N (terminalTimes N k) : ℝ) ≤ (hitCount N times : ℝ) := by
    apply (div_le_div_iff_of_pos_right (show 0 < (4:ℝ)^N by positivity)).mp
    exact inequality
  exact_mod_cast hcast

end SampledBalances

theorem OMA.solution : type_of% @OMA.S_mo_211473.main := by
  intro t ht
  refine ⟨⌈t^2⌉₊, fun N hN => ?_⟩
  have hsq : t^2 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hs (h : Real.sqrt (N : ℝ) < t) : False := by
    have he := Real.sq_sqrt (show 0 ≤ (N : ℝ) by positivity)
    have hsp := Real.sqrt_nonneg (N : ℝ)
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < t + Real.sqrt (N : ℝ) by linarith)]
  have hk : ⌊t * Real.sqrt (N : ℝ)⌋₊ ≤ N := by
    apply Nat.floor_le_of_le
    calc
      t * Real.sqrt (N : ℝ) ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
        mul_le_mul_of_nonneg_right (le_of_not_gt hs) (Real.sqrt_nonneg _)
      _ = (N : ℝ) := Real.mul_self_sqrt (by positivity)
  exact ⟨hk, SampledBalances.terminal_minimum N _ hk⟩

