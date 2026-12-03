import OMAStatements.S_oeis_a368916

open scoped BigOperators
open OMA.S_oeis_a368916 (primeAt)

namespace PrimorialDigits

noncomputable abbrev baseProduct := OMA.S_oeis_a368916.primorial

noncomputable def digit (i n : ℕ) : ℕ := (n / baseProduct i) % primeAt i

theorem prime_at (i : ℕ) : (primeAt i).Prime := Nat.prime_nth_prime i

theorem prime_at_injective : Function.Injective primeAt :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective

theorem digit_lt (i n : ℕ) : digit i n < primeAt i :=
  Nat.mod_lt _ (prime_at i).pos

theorem primorial_pos (i : ℕ) : 0 < baseProduct i := by
  unfold baseProduct OMA.S_oeis_a368916.primorial
  exact Finset.prod_pos (fun j _ => (prime_at j).pos)

theorem primorial_succ (i : ℕ) :
    baseProduct (i+1) = baseProduct i * primeAt i :=
  Finset.prod_range_succ primeAt i

theorem primorial_dvd {i j : ℕ} (h : i ≤ j) : baseProduct i ∣ baseProduct j :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono h)

private theorem digit_periodic (i n k : ℕ) :
    digit i (n + baseProduct (i+1) * k) = digit i n := by
  unfold digit
  rw [primorial_succ, mul_assoc, Nat.add_mul_div_left _ _ (primorial_pos i)]
  exact Nat.add_mul_mod_self_left _ _ _

/-- The numbers in the same column of a primorial block differ at one digit. -/
theorem digit_of_block {j r t : ℕ} (hr : r < baseProduct j) (ht : t < primeAt j) (x : ℕ) :
    digit j (r + baseProduct j * (primeAt j * x + t)) = t := by
  unfold digit
  rw [Nat.add_mul_div_left _ _ (primorial_pos j), Nat.div_eq_of_lt hr, zero_add,
    Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt ht]

theorem digit_lower_of_block {i j : ℕ} (h : i < j) (r t x : ℕ) :
    digit i (r + baseProduct j * (primeAt j * x + t)) = digit i r := by
  obtain ⟨k, hk⟩ := primorial_dvd (Nat.succ_le_of_lt h)
  rw [hk, mul_assoc, digit_periodic]

theorem digit_upper_of_block {i j r t : ℕ} (h : j < i)
    (hr : r < baseProduct j) (ht : t < primeAt j) (x : ℕ) :
    digit i (r + baseProduct j * (primeAt j * x + t)) =
      digit i (baseProduct (j+1) * x) := by
  have ht' : t+1 ≤ primeAt j := by omega
  have below : r + baseProduct j * t < baseProduct (j+1) := by
    rw [primorial_succ]
    calc
      _ < baseProduct j + baseProduct j * t := Nat.add_lt_add_right hr _
      _ = baseProduct j * (t+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ht'
  have eq : r + baseProduct j * (primeAt j * x + t) =
      (r + baseProduct j * t) + baseProduct (j+1) * x := by
    rw [primorial_succ]
    ring
  obtain ⟨k, hk⟩ := primorial_dvd (Nat.succ_le_of_lt h)
  change (r + baseProduct j * (primeAt j * x + t)) / baseProduct i % primeAt i =
    (baseProduct (j+1) * x) / baseProduct i % primeAt i
  rw [eq, hk, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (primorial_pos _), Nat.div_eq_of_lt below, zero_add,
    Nat.mul_div_cancel_left _ (primorial_pos _)]

theorem block_representation (j n : ℕ) :
    n = n % baseProduct j +
      baseProduct j * (primeAt j * (n / baseProduct (j+1)) + digit j n) := by
  unfold digit
  have pair : primeAt j * (n / baseProduct j / primeAt j) + n / baseProduct j % primeAt j =
      n / baseProduct j := by
    rw [add_comm, Nat.mod_add_div]
  rw [primorial_succ, ← Nat.div_div_eq_div_mul, pair, Nat.mod_add_div]

/-- A digit above the available primorial positions vanishes. -/
theorem digit_of_lt_primorial {i n : ℕ} (h : n < baseProduct i) : digit i n = 0 := by
  simp [digit, Nat.div_eq_of_lt h]

theorem two_pow_le_primorial (i : ℕ) : 2^i ≤ baseProduct i := by
  induction i with
  | zero => simp [OMA.S_oeis_a368916.primorial]
  | succ i ih =>
    rw [primorial_succ, pow_succ]
    exact Nat.mul_le_mul ih (prime_at i).two_le

theorem primorial_strictMono : StrictMono baseProduct := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [primorial_succ]
  simpa only [Nat.mul_one] using
    Nat.mul_lt_mul_of_pos_left (prime_at i).one_lt (primorial_pos i)

theorem exists_window {N : ℕ} (hN : baseProduct 2 ≤ N) :
    ∃ j, baseProduct (j+2) ≤ N ∧ N < baseProduct (j+3) := by
  have hex : ∃ k, N < baseProduct k :=
    ⟨N+1, (Nat.lt_succ_self N).trans_le (primorial_strictMono.id_le _)⟩
  let k := Nat.find hex
  have hmax : N < baseProduct k := Nat.find_spec hex
  have hk : 3 ≤ k := by
    by_contra! h
    exact (not_lt_of_ge ((primorial_strictMono.monotone (show k ≤ 2 by omega)).trans hN)) hmax
  refine ⟨k-3, ?_, ?_⟩
  · have hlt : k-3+2 < Nat.find hex := by change k-3+2 < k; omega
    exact Nat.le_of_not_gt (Nat.find_min hex hlt)
  · rwa [show k-3+3 = k by omega]

theorem complete_column_lt {j X r x t : ℕ} (hr : r < baseProduct j)
    (hx : x < X) (ht : t < primeAt j) :
    r + baseProduct j * (primeAt j*x + t) < baseProduct (j+1)*X := by
  have hxt : primeAt j*x + t + 1 ≤ primeAt j*X := by
    calc
      _ ≤ primeAt j*x + primeAt j :=
        Nat.add_le_add_left (Nat.succ_le_of_lt ht) _
      _ = primeAt j*(x+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hx)
  rw [primorial_succ, mul_assoc]
  calc
    _ < baseProduct j + baseProduct j*(primeAt j*x+t) := Nat.add_lt_add_right hr _
    _ = baseProduct j*(primeAt j*x+t+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hxt

theorem digit_eq_zero_of_log2_lt {i n : ℕ} (h : n.log2 < i) : digit i n = 0 := by
  apply digit_of_lt_primorial
  by_contra! hn
  have hi := (two_pow_le_primorial i).trans hn
  have hn0 : n ≠ 0 := (Nat.pow_pos (by decide : 0 < 2)).trans_le hi |>.ne'
  exact (Nat.not_le_of_lt h) ((Nat.le_log2 hn0).mpr hi)

theorem primeBaseExp_eq_product {k n : ℕ} (h : n < baseProduct k) :
    OMA.S_oeis_a368916.primeBaseExp n =
      ∏ i ∈ Finset.range k, primeAt i ^ digit i n := by
  change (∏ i ∈ Finset.range (n.log2+1), primeAt i ^ digit i n) = _
  rcases le_total (n.log2+1) k with hk | hk
  · apply Finset.prod_subset (Finset.range_mono hk)
    intro i _ hi
    rw [digit_eq_zero_of_log2_lt (by simpa using hi), pow_zero]
  · symm
    apply Finset.prod_subset (Finset.range_mono hk)
    intro i _ hi
    have hik : k ≤ i := Nat.le_of_not_gt (fun lt => hi (Finset.mem_range.mpr lt))
    obtain ⟨t, ht⟩ := primorial_dvd hik
    have hle := Nat.le_of_dvd (primorial_pos i) (show baseProduct k ∣ baseProduct i from ⟨t, ht⟩)
    rw [digit_of_lt_primorial (h.trans_le hle), pow_zero]

theorem mod_primorial_succ (k n : ℕ) :
    n % baseProduct (k+1) = n % baseProduct k + baseProduct k * digit k n := by
  have hb := block_representation k n
  have he : n = (n % baseProduct k + baseProduct k * digit k n) +
      baseProduct (k+1) * (n / baseProduct (k+1)) := by
    nth_rewrite 1 [hb]
    nth_rewrite 2 [primorial_succ]
    ring
  have hlt : n % baseProduct k + baseProduct k * digit k n < baseProduct (k+1) := by
    rw [primorial_succ]
    calc
      _ < baseProduct k + baseProduct k * digit k n :=
        Nat.add_lt_add_right (Nat.mod_lt _ (primorial_pos k)) _
      _ = baseProduct k * (digit k n + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (digit_lt k n))
  nth_rewrite 1 [he]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem exists_positive_digit {k n : ℕ} (hn : 0 < n) (hk : n < baseProduct k) :
    ∃ i ∈ Finset.range k, 0 < digit i n := by
  by_contra! h
  have all : ∀ j ≤ k, n % baseProduct j = 0 := by
    intro j
    induction j with
    | zero => simp [OMA.S_oeis_a368916.primorial, Nat.mod_one]
    | succ j ih =>
      intro hj
      rw [mod_primorial_succ, ih (by omega)]
      have hd := h j (Finset.mem_range.mpr (by omega))
      simp [Nat.eq_zero_of_le_zero hd]
  have eq := all k le_rfl
  rw [Nat.mod_eq_of_lt hk] at eq
  exact hn.ne' eq

theorem card_block_pred (a b : ℕ) (ha : 0 < a)
    (L R T : ℕ → Prop) [DecidablePred L] [DecidablePred R] [DecidablePred T]
    (split : ∀ r < a, ∀ t < b, T (r+a*t) ↔ L r ∧ R t) :
    ((Finset.range (a*b)).filter T).card =
      ((Finset.range a).filter L).card * ((Finset.range b).filter R).card := by
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun x _ => x.1+a*x.2) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hr,ht⟩ := Finset.mem_product.mp hx
    obtain ⟨hr,hL⟩ := Finset.mem_filter.mp hr
    obtain ⟨ht,hR⟩ := Finset.mem_filter.mp ht
    have hr' := Finset.mem_range.mp hr
    have ht' := Finset.mem_range.mp ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, (split _ hr' _ ht').mpr ⟨hL,hR⟩⟩
    calc
      _ < a+a*x.2 := Nat.add_lt_add_right hr' _
      _ = a*(x.2+1) := by ring
      _ ≤ a*b := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt ht')
  · intro x hx y hy eq
    have hx' := Finset.mem_range.mp ((Finset.mem_filter.mp (Finset.mem_product.mp hx).1).1)
    have hy' := Finset.mem_range.mp ((Finset.mem_filter.mp (Finset.mem_product.mp hy).1).1)
    apply Prod.ext
    · have hm := congrArg (· % a) eq
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] using hm
    · have hd := congrArg (· / a) eq
      simpa [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hx', Nat.div_eq_of_lt hy'] using hd
  · intro n hn
    obtain ⟨hn,hnT⟩ := Finset.mem_filter.mp hn
    have hr := Nat.mod_lt n ha
    have ht := (Nat.div_lt_iff_lt_mul ha).mpr (by simpa [mul_comm] using Finset.mem_range.mp hn)
    have eq := Nat.mod_add_div n a
    have hT : T (n%a+a*(n/a)) := by rwa [eq]
    have ⟨hL,hR⟩ := (split _ hr _ ht).mp hT
    exact ⟨(n%a,n/a), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr,hL⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,hR⟩⟩, eq⟩

theorem card_block_fibers (a b : ℕ) (ha : 0 < a)
    (T : ℕ → Prop) [DecidablePred T] :
    ((Finset.range (a*b)).filter T).card =
      ∑ r ∈ Finset.range a, ((Finset.range b).filter fun t => T (r+a*t)).card := by
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun x _ => x.1+a*x.2) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hr,ht⟩ := Finset.mem_sigma.mp hx
    obtain ⟨ht,hT⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,hT⟩
    calc
      _ < a+a*x.2 := Nat.add_lt_add_right (Finset.mem_range.mp hr) _
      _ = a*(x.2+1) := by ring
      _ ≤ a*b := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (Finset.mem_range.mp ht))
  · intro x hx y hy eq
    have hx' := Finset.mem_range.mp (Finset.mem_sigma.mp hx).1
    have hy' := Finset.mem_range.mp (Finset.mem_sigma.mp hy).1
    have hr : x.1 = y.1 := by
      have hm := congrArg (· % a) eq
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] using hm
    have ht : x.2 = y.2 := by
      have hd := congrArg (· / a) eq
      simpa [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hx', Nat.div_eq_of_lt hy'] using hd
    exact Sigma.ext hr (heq_of_eq ht)
  · intro n hn
    obtain ⟨hn,hnT⟩ := Finset.mem_filter.mp hn
    have hr := Nat.mod_lt n ha
    have ht := (Nat.div_lt_iff_lt_mul ha).mpr (by simpa [mul_comm] using Finset.mem_range.mp hn)
    have eq := Nat.mod_add_div n a
    have hT : T (n%a+a*(n/a)) := by rwa [eq]
    exact ⟨⟨n%a,n/a⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr hr, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,hT⟩⟩, eq⟩

theorem card_columns (a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (T : ℕ → Prop) [DecidablePred T] :
    ((Finset.range (a*(b*c))).filter T).card =
      ∑ r ∈ Finset.range a, ∑ t ∈ Finset.range b,
        ((Finset.range c).filter fun x => T (r+a*(t+b*x))).card := by
  rw [card_block_fibers a _ ha]
  apply Finset.sum_congr rfl
  intro r _
  exact card_block_fibers b c hb _

theorem card_columnwise (a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (T : ℕ → Prop) [DecidablePred T] :
    ((Finset.range (a*(b*c))).filter T).card =
      ∑ r ∈ Finset.range a, ∑ x ∈ Finset.range c,
        ((Finset.range b).filter fun t => T (r+a*(b*x+t))).card := by
  rw [card_columns a b c ha hb]
  apply Finset.sum_congr rfl
  intro r _
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [Nat.add_comm _ (b * _)]

noncomputable def allSelectedZero (selected : ℕ → Prop) (k n : ℕ) : Prop :=
  ∀ i ∈ Finset.range k, selected i → digit i n = 0

theorem card_selected_zero (selected : ℕ → Prop) (k : ℕ) : by
    classical
    exact ((Finset.range (baseProduct k)).filter (allSelectedZero selected k)).card =
      ∏ i ∈ Finset.range k, if selected i then 1 else primeAt i := by
  classical
  induction k with
  | zero =>
    have trivialZero : ∀ n, allSelectedZero selected 0 n := by
      intro n i hi
      simp at hi
    simp [OMA.S_oeis_a368916.primorial, trivialZero]
  | succ k ih =>
    rw [primorial_succ, Finset.prod_range_succ]
    have split : ∀ r < baseProduct k, ∀ t < primeAt k,
        allSelectedZero selected (k+1) (r+baseProduct k*t) ↔
          allSelectedZero selected k r ∧ (selected k → t = 0) := by
      intro r hr t ht
      have eqTop : digit k (r+baseProduct k*t) = t := by
        simpa using digit_of_block hr ht 0
      have eqLower (i : ℕ) (hi : i < k) : digit i (r+baseProduct k*t) = digit i r := by
        simpa using digit_lower_of_block hi r t 0
      unfold allSelectedZero
      constructor
      · intro h
        exact ⟨fun i hi hs => (eqLower i (Finset.mem_range.mp hi)) ▸
          h i (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)) hs,
          fun hs => eqTop ▸ h k (Finset.mem_range.mpr (by omega)) hs⟩
      · rintro ⟨lower,top⟩ i hi hs
        have hib := Finset.mem_range.mp hi
        by_cases hik : i = k
        · subst i
          rw [eqTop]
          exact top hs
        · rw [eqLower _ (by omega)]
          exact lower i (Finset.mem_range.mpr (by omega)) hs
    rw [card_block_pred _ _ (primorial_pos k) _ _ _ split, ih]
    congr 1
    by_cases hk : selected k
    · rw [if_pos hk]
      have eq : (Finset.range (primeAt k)).filter (fun t => selected k → t = 0) =
          {0} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hk, true_implies]
        exact ⟨And.right, fun h => ⟨h ▸ (prime_at k).pos, h⟩⟩
      rw [eq, Finset.card_singleton]
    · simp [hk]

end PrimorialDigits


open scoped BigOperators
open OMA.S_oeis_a368916

namespace PrimorialDerivative

theorem factorization_product {ι : Type} (s : Finset ι) (q e : ι → ℕ)
    (prime : ∀ i ∈ s, (q i).Prime) (p : ℕ) :
    (∏ i ∈ s, q i ^ e i).factorization p =
      ∑ i ∈ s, if q i = p then e i else 0 := by
  rw [Nat.factorization_prod_apply (fun i hi => pow_ne_zero _ (prime i hi).ne_zero)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(prime i hi).factorization_pow]
  simp [Finsupp.single_apply]

theorem factorization_at {ι : Type} (s : Finset ι) (q e : ι → ℕ)
    (prime : ∀ i ∈ s, (q i).Prime) (injective : Function.Injective q)
    {j : ι} (hj : j ∈ s) :
    (∏ i ∈ s, q i ^ e i).factorization (q j) = e j := by
  classical
  rw [factorization_product s q e prime, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [show q i ≠ q j from fun eq => hij (injective eq)]
  · exact fun h => False.elim (h hj)

theorem derivative_sum {ι : Type} (s : Finset ι) (q e : ι → ℕ)
    (prime : ∀ i ∈ s, (q i).Prime) (injective : Function.Injective q) :
    let m := ∏ i ∈ s, q i ^ e i
    arithmeticDerivative m = ∑ i ∈ s, e i * (m / q i) := by
  classical
  let m := ∏ i ∈ s, q i ^ e i
  change arithmeticDerivative m = _
  have subset : m.factorization.support ⊆ s.image q := by
    intro p hp
    by_contra notMem
    have hz : m.factorization p = 0 := by
      rw [factorization_product s q e prime]
      apply Finset.sum_eq_zero
      intro i hi
      simp [show q i ≠ p from fun eq => notMem (Finset.mem_image.mpr ⟨i,hi,eq⟩)]
    exact (Finsupp.mem_support_iff.mp hp) hz
  unfold arithmeticDerivative
  rw [Finset.sum_subset subset (fun p _ hp => by
    have hz := Finsupp.notMem_support_iff.mp hp
    simp [hz])]
  rw [Finset.sum_image (fun _ _ _ _ eq => injective eq)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [factorization_at s q e prime injective hi]

/-- A common denominator for the logarithmic derivative of a prime product. -/
theorem derivative_identity {ι : Type} (s : Finset ι) (q e : ι → ℕ)
    (prime : ∀ i ∈ s, (q i).Prime) (injective : Function.Injective q) :
    let m := ∏ i ∈ s, q i ^ e i
    let P := ∏ i ∈ s, q i
    P * arithmeticDerivative m = m * (∑ i ∈ s, e i * (P / q i)) := by
  let m := ∏ i ∈ s, q i ^ e i
  let P := ∏ i ∈ s, q i
  change P * arithmeticDerivative m = m * (∑ i ∈ s, e i * (P / q i))
  rw [derivative_sum s q e prime injective, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hz : e i = 0
  · simp [hz]
  have dP : q i ∣ P := Finset.dvd_prod_of_mem q hi
  have dm : q i ∣ m :=
    (dvd_pow_self _ hz).trans (Finset.dvd_prod_of_mem (fun j => q j ^ e j) hi)
  calc
    P * (e i * (m / q i)) = (q i * (P / q i)) * (e i * (m / q i)) := by
      rw [Nat.mul_div_cancel' dP]
    _ = (q i * (m / q i)) * (e i * (P / q i)) := by ring
    _ = m * (e i * (P / q i)) := by rw [Nat.mul_div_cancel' dm]

theorem numerator_bound {ι : Type} (s : Finset ι) (q e : ι → ℕ)
    (digit : ∀ i ∈ s, e i < q i) :
    let P := ∏ i ∈ s, q i
    ∑ i ∈ s, e i * (P / q i) ≤ s.card * P := by
  let P := ∏ i ∈ s, q i
  change ∑ i ∈ s, e i * (P / q i) ≤ s.card * P
  calc
    _ ≤ ∑ _ ∈ s, P := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        _ ≤ q i * (P / q i) := Nat.mul_le_mul_right _ (digit i hi).le
        _ = P := Nat.mul_div_cancel' (Finset.dvd_prod_of_mem q hi)
    _ = _ := by simp

theorem coprime_factors_cancel {p P m D S k : ℕ} (eq : P * D = m * S)
    (hP : p.Coprime P) (hm : p.Coprime m) :
    p^k ∣ D ↔ p^k ∣ S := by
  constructor
  · intro hd
    have prod : p^k ∣ P * D := dvd_mul_of_dvd_right hd P
    rw [eq] at prod
    exact (hm.pow_left k).dvd_of_dvd_mul_left prod
  · intro hs
    have prod : p^k ∣ m * S := dvd_mul_of_dvd_right hs m
    rw [← eq] at prod
    exact (hP.pow_left k).dvd_of_dvd_mul_left prod

theorem single_factor_cancel {p Q m D S k : ℕ} (pos : 0 < p)
    (eq : (p * Q) * D = m * S) (hQ : p.Coprime Q) (hm : p.Coprime m) :
    p^k ∣ D ↔ p^(k+1) ∣ S := by
  constructor
  · intro hd
    have prod : p^k ∣ Q * D := dvd_mul_of_dvd_right hd Q
    have lifted := (Nat.mul_dvd_mul_iff_left pos).mpr prod
    rw [← pow_succ', ← mul_assoc, eq] at lifted
    exact (hm.pow_left (k+1)).dvd_of_dvd_mul_left lifted
  · intro hs
    have prod : p^(k+1) ∣ m * S := dvd_mul_of_dvd_right hs m
    rw [← eq, mul_assoc, pow_succ'] at prod
    exact (hQ.pow_left k).dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left pos).mp prod)

theorem complement_eq_product {ι : Type} [DecidableEq ι] (s : Finset ι) (q : ι → ℕ)
    {j : ι} (hj : j ∈ s) (pos : 0 < q j) :
    (∏ i ∈ s, q i) / q j = ∏ i ∈ s.erase j, q i := by
  rw [← Finset.mul_prod_erase s q hj, Nat.mul_div_cancel_left _ pos]

theorem complement_coprime {ι : Type} [DecidableEq ι] (s : Finset ι) (q : ι → ℕ)
    (prime : ∀ i ∈ s, (q i).Prime) (injective : Function.Injective q)
    {j : ι} (hj : j ∈ s) :
    (q j).Coprime ((∏ i ∈ s, q i) / q j) := by
  rw [complement_eq_product s q hj (prime j hj).pos, (prime j hj).coprime_iff_not_dvd]
  intro hd
  obtain ⟨i,hi,hd⟩ := ((prime j hj).prime.dvd_finsetProd_iff q).mp hd
  obtain ⟨hne,his⟩ := Finset.mem_erase.mp hi
  exact hne (injective ((Nat.prime_dvd_prime_iff_eq (prime j hj) (prime i his)).mp hd).symm)

theorem numerator_coprime_of_positive_digit {ι : Type} [DecidableEq ι]
    (s : Finset ι) (q e : ι → ℕ) (prime : ∀ i ∈ s, (q i).Prime)
    (injective : Function.Injective q) {j : ι} (hj : j ∈ s)
    (digit_pos : 0 < e j) (digit_bound : e j < q j) :
    let P := ∏ i ∈ s, q i
    (q j).Coprime (∑ i ∈ s, e i * (P / q i)) := by
  let P := ∏ i ∈ s, q i
  change (q j).Coprime (∑ i ∈ s, e i * (P / q i))
  rw [(prime j hj).coprime_iff_not_dvd]
  intro HD
  have rest : q j ∣ ∑ i ∈ s.erase j, e i * (P / q i) := by
    apply Finset.dvd_sum
    intro i hi
    obtain ⟨hne,his⟩ := Finset.mem_erase.mp hi
    apply dvd_mul_of_dvd_right _ (e i)
    change q j ∣ (∏ i ∈ s, q i) / q i
    rw [complement_eq_product s q his (prime i his).pos]
    exact Finset.dvd_prod_of_mem q (Finset.mem_erase.mpr ⟨hne.symm,hj⟩)
  rw [← Finset.sum_erase_add s (fun i => e i * (P / q i)) hj] at HD
  have hd : q j ∣ e j * (P / q j) := by
    simpa using Nat.dvd_sub HD rest
  have hpow := (complement_coprime s q prime injective hj).dvd_of_dvd_mul_right hd
  exact (not_le_of_gt digit_bound) (Nat.le_of_dvd digit_pos hpow)

/-- An exponent between one and the prime minus one prevents excessive divisibility. -/
theorem positive_digit_prevents_event {ι : Type} [DecidableEq ι]
    (s : Finset ι) (q e : ι → ℕ) (prime : ∀ i ∈ s, (q i).Prime)
    (injective : Function.Injective q) {j : ι} (hj : j ∈ s)
    (digit_pos : 0 < e j) (digit_bound : e j < q j) :
    ¬ q j ^ q j ∣ arithmeticDerivative (∏ i ∈ s, q i ^ e i) := by
  let m := ∏ i ∈ s, q i ^ e i
  let P := ∏ i ∈ s, q i
  let S := ∑ i ∈ s, e i * (P / q i)
  let p := q j
  change ¬ p^p ∣ arithmeticDerivative m
  intro hd
  have hcop : p.Coprime S :=
    numerator_coprime_of_positive_digit s q e prime injective hj digit_pos digit_bound
  have dp : p ∣ P := Finset.dvd_prod_of_mem q hj
  have product : p^(p+1) ∣ P * arithmeticDerivative m := by
    rw [pow_succ']
    exact Nat.mul_dvd_mul dp hd
  rw [derivative_identity s q e prime injective] at product
  have dm : p^(p+1) ∣ m := (hcop.pow_left (p+1)).dvd_of_dvd_mul_right product
  have pos : m ≠ 0 := (Finset.prod_pos (fun i hi => pow_pos (prime i hi).pos _)).ne'
  have bound := ((prime j hj).pow_dvd_iff_le_factorization pos).mp dm
  rw [factorization_at s q e prime injective hj] at bound
  omega

theorem zero_digit_event {ι : Type} [DecidableEq ι]
    (s : Finset ι) (q e : ι → ℕ) (prime : ∀ i ∈ s, (q i).Prime)
    (injective : Function.Injective q) {j : ι} (hj : j ∈ s) (zero : e j = 0) :
    let m := ∏ i ∈ s, q i ^ e i
    let P := ∏ i ∈ s, q i
    let S := ∑ i ∈ s, e i * (P / q i)
    q j ^ q j ∣ arithmeticDerivative m ↔ q j ^ (q j + 1) ∣ S := by
  let m := ∏ i ∈ s, q i ^ e i
  let P := ∏ i ∈ s, q i
  let S := ∑ i ∈ s, e i * (P / q i)
  have pos : m ≠ 0 := (Finset.prod_pos (fun i hi => pow_pos (prime i hi).pos _)).ne'
  have hm : (q j).Coprime m := by
    rw [(prime j hj).coprime_iff_not_dvd, ← pow_one (q j)]
    rw [(prime j hj).pow_dvd_iff_le_factorization pos,
      factorization_at s q e prime injective hj, zero]
    decide
  have hP : q j * (P / q j) = P :=
    Nat.mul_div_cancel' (Finset.dvd_prod_of_mem q hj)
  have eq : (q j * (P / q j)) * arithmeticDerivative m = m * S := by
    rw [hP]
    exact derivative_identity s q e prime injective
  exact single_factor_cancel (prime j hj).pos eq
    (complement_coprime s q prime injective hj) hm

theorem outside_event {ι : Type} (s : Finset ι) (q e : ι → ℕ)
    (prime : ∀ i ∈ s, (q i).Prime) (injective : Function.Injective q)
    {p : ℕ} (hp : p.Prime) (outside : ∀ i ∈ s, p ≠ q i) :
    let m := ∏ i ∈ s, q i ^ e i
    let P := ∏ i ∈ s, q i
    let S := ∑ i ∈ s, e i * (P / q i)
    p^p ∣ arithmeticDerivative m ↔ p^p ∣ S := by
  have coprime : ∀ i ∈ s, p.Coprime (q i) := by
    intro i hi
    rw [hp.coprime_iff_not_dvd, Nat.prime_dvd_prime_iff_eq hp (prime i hi)]
    exact outside i hi
  exact coprime_factors_cancel (derivative_identity s q e prime injective)
    (Nat.coprime_prod_right_iff.mpr coprime)
    (Nat.coprime_prod_right_iff.mpr (fun i hi => (coprime i hi).pow_right _))

end PrimorialDerivative


namespace PrimorialResidues

private theorem affine_modEq_cancel {A B M s t : ℕ} (hc : Nat.Coprime M B)
    (hs : M ∣ A+B*s) (ht : M ∣ A+B*t) : s ≡ t [MOD M] := by
  have hs0 : A+B*s ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr hs
  have ht0 : A+B*t ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr ht
  exact Nat.ModEq.cancel_left_of_coprime hc
    (Nat.ModEq.add_left_cancel' A (hs0.trans ht0.symm))

/-- If the solutions lie in one residue class, at most one lies in each interval of its period. -/
theorem card_le_of_modEq {period q : ℕ} (good : ℕ → Prop) [DecidablePred good]
    (congruent : ∀ a b, good a → good b → a ≡ b [MOD period]) :
    ((Finset.range q).filter good).card ≤ q/period+1 := by
  rw [← Finset.card_range (q/period+1)]
  apply Finset.card_le_card_of_injOn (fun t => t/period)
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_range]
    have hq := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hq.le)
  · intro a ha b hb hab
    change a/period = b/period at hab
    have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    have hmod : a%period=b%period := congruent a b ha' hb'
    calc
      a = a%period+period*(a/period) := (Nat.mod_add_div _ _).symm
      _ = b%period+period*(b/period) := by rw [hmod, hab]
      _ = b := Nat.mod_add_div _ _

/-- An invertible coefficient leaves at most one solution per interval of length M. -/
theorem affine_card_le {A B M q : ℕ} (hc : Nat.Coprime M B) :
    ((Finset.range q).filter fun t => M ∣ A+B*t).card ≤ q/M+1 :=
  card_le_of_modEq _ (fun _ _ => affine_modEq_cancel hc)

theorem affine_card_le_div_gcd {A B M q : ℕ} (hM : 0 < M) :
    ((Finset.range q).filter fun t => M ∣ A+B*t).card ≤ q/(M / M.gcd B)+1 := by
  apply card_le_of_modEq
  intro a b ha hb
  have ha0 : A+B*a ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr ha
  have hb0 : A+B*b ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr hb
  exact Nat.ModEq.cancel_left_div_gcd hM (Nat.ModEq.add_left_cancel' A (ha0.trans hb0.symm))

theorem affine_residue {A B M : ℕ} (hM : 0 < M) (hc : Nat.Coprime M B) :
    ∃ r < M, ∀ t, M ∣ A+B*t ↔ t ≡ r [MOD M] := by
  let f : Fin M → Fin M := fun t => ⟨(A+B*t) % M, Nat.mod_lt _ hM⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have heq : A+B*a.val ≡ A+B*b.val [MOD M] := congrArg Fin.val hab
    have h := Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel' A heq)
    exact Fin.ext (h.eq_of_lt_of_lt a.isLt b.isLt)
  have hsurj : Function.Surjective f := Finite.surjective_of_injective hinj
  obtain ⟨r,hr⟩ := hsurj ⟨0,hM⟩
  have hr0 : M ∣ A+B*r.val := Nat.dvd_of_mod_eq_zero (congrArg Fin.val hr)
  refine ⟨r.val,r.isLt,fun t => ⟨fun ht => affine_modEq_cancel hc ht hr0, fun ht => ?_⟩⟩
  exact Nat.modEq_zero_iff_dvd.mp
    ((Nat.ModEq.refl A).add (ht.mul_left B) |>.trans (Nat.modEq_zero_iff_dvd.mpr hr0))

theorem affine_card_ge {A B M q : ℕ} (hM : 0 < M) (hc : Nat.Coprime M B) :
    q/M ≤ ((Finset.range q).filter fun t => M ∣ A+B*t).card := by
  obtain ⟨r,hr,hres⟩ := affine_residue hM hc (A := A)
  rw [← Finset.card_range (q/M)]
  apply Finset.card_le_card_of_injOn (fun k => r+M*k)
  · intro k hk
    have hk' := Finset.mem_range.mp (Finset.mem_coe.mp hk)
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩)
    · calc
        _ < M+M*k := Nat.add_lt_add_right hr _
        _ = M*(k+1) := by ring
        _ ≤ M*(q/M) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hk')
        _ ≤ q := Nat.mul_div_le _ _
    · apply (hres _).mpr
      change (r+M*k)%M=r%M
      exact Nat.add_mul_mod_self_left _ _ _
  · intro a _ b _ hab
    change r+M*a = r+M*b at hab
    exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel hab)

theorem modEq_card_bounds {a M q : ℕ} (ha : a < M) :
    q/M ≤ ((Finset.range q).filter fun t => t ≡ a [MOD M]).card ∧
      ((Finset.range q).filter fun t => t ≡ a [MOD M]).card ≤ q/M+1 := by
  have hM : 0 < M := Nat.zero_le a |>.trans_lt ha
  have heq : (Finset.range q).filter (fun t => t ≡ a [MOD M]) =
      (Finset.range q).filter (fun t => M ∣ (M-a)+1*t) := by
    ext t
    simp only [Finset.mem_filter, one_mul]
    apply and_congr_right
    intro _
    have h0 : (M-a)+a ≡ 0 [MOD M] := by
      rw [Nat.sub_add_cancel ha.le, Nat.modEq_zero_iff_dvd]
    rw [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => ((Nat.ModEq.refl (M-a)).add h).trans h0,
      fun h => Nat.ModEq.add_left_cancel' _ (h.trans h0.symm)⟩
  rw [heq]
  exact ⟨affine_card_ge hM (Nat.coprime_one_right _),
    affine_card_le (Nat.coprime_one_right _)⟩

end PrimorialResidues


namespace PrimorialColumns

open PrimorialDigits PrimorialDerivative PrimorialResidues
open OMA.S_oeis_a368916 (primeAt arithmeticDerivative primeBaseExp)

noncomputable def column (j r x t : ℕ) : ℕ :=
  r + baseProduct j * (primeAt j * x + t)

noncomputable def numerator (k n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, digit i n * (baseProduct k / primeAt i)

noncomputable def slope (k j : ℕ) : ℕ := baseProduct k / primeAt j

theorem column_fixed_digit {i j r x t : ℕ} (hi : i ≠ j)
    (hr : r < baseProduct j) (ht : t < primeAt j) :
    digit i (column j r x t) = digit i (column j r x 0) := by
  rcases lt_or_gt_of_ne hi with hi | hi
  · exact (digit_lower_of_block hi r t x).trans (digit_lower_of_block hi r 0 x).symm
  · exact (digit_upper_of_block hi hr ht x).trans
      (digit_upper_of_block hi hr (prime_at j).pos x).symm

theorem numerator_affine {k j r x t : ℕ} (hj : j < k)
    (hr : r < baseProduct j) (ht : t < primeAt j) :
    numerator k (column j r x t) = numerator k (column j r x 0) + slope k j * t := by
  unfold numerator
  rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hj),
    ← Finset.sum_erase_add (Finset.range k)
      (fun i => digit i (column j r x 0) * (baseProduct k / primeAt i))
      (Finset.mem_range.mpr hj)]
  have heq :
      (∑ i ∈ (Finset.range k).erase j, digit i (column j r x t) * (baseProduct k / primeAt i)) =
        ∑ i ∈ (Finset.range k).erase j, digit i (column j r x 0) * (baseProduct k / primeAt i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [column_fixed_digit (Finset.mem_erase.mp hi).1 hr ht]
  rw [heq, show digit j (column j r x t) = t from digit_of_block hr ht x,
    show digit j (column j r x 0) = 0 from digit_of_block hr (prime_at j).pos x]
  simp [slope, mul_comm]

theorem numerator_pos {k n : ℕ} (hn : 0 < n) (hk : n < baseProduct k) :
    0 < numerator k n := by
  obtain ⟨i,hi,hdigit⟩ := exists_positive_digit hn hk
  have hdiv : primeAt i ∣ baseProduct k := Finset.dvd_prod_of_mem primeAt hi
  have hq : primeAt i ≤ baseProduct k := Nat.le_of_dvd (primorial_pos k) hdiv
  unfold numerator
  exact (Nat.mul_pos hdigit (Nat.div_pos hq (prime_at i).pos)).trans_le
    (Finset.single_le_sum (f := fun i => digit i n * (baseProduct k / primeAt i))
      (fun _ _ => Nat.zero_le _) hi)

theorem numerator_le (k n : ℕ) : numerator k n ≤ k * baseProduct k := by
  simpa [numerator, OMA.S_oeis_a368916.primorial] using
    numerator_bound (Finset.range k) primeAt (fun i => digit i n)
      (fun i _ => digit_lt i n)

private theorem slope_eq_product {k j : ℕ} (hj : j < k) :
    slope k j = ∏ i ∈ (Finset.range k).erase j, primeAt i :=
  complement_eq_product _ _ (Finset.mem_range.mpr hj) (prime_at j).pos

private theorem coprime_slope_if_outside {k j p : ℕ} (hj : j < k)
    (hp : p.Prime) (outside : ∀ i < k, p ≠ primeAt i) :
    p.Coprime (slope k j) := by
  rw [slope_eq_product hj, Nat.coprime_prod_right_iff]
  intro i hi
  have hik := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
  rw [hp.coprime_iff_not_dvd, Nat.prime_dvd_prime_iff_eq hp (prime_at i)]
  exact outside i hik

private theorem slope_factor {k j i : ℕ} (hj : j < k) (hi : i < k) (hne : i ≠ j) :
    ∃ c, slope k j = primeAt i * c ∧ (primeAt i).Coprime c := by
  let s := (Finset.range k).erase j
  have hmem : i ∈ s := Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr hi⟩
  refine ⟨∏ l ∈ s.erase i, primeAt l, ?_, ?_⟩
  · rw [slope_eq_product hj, Finset.mul_prod_erase s primeAt hmem]
  · rw [Nat.coprime_prod_right_iff]
    intro l hl
    rw [(prime_at i).coprime_iff_not_dvd, Nat.prime_dvd_prime_iff_eq (prime_at i) (prime_at l)]
    exact fun heq => (Finset.mem_erase.mp hl).1 (prime_at_injective heq.symm)

def bad (p n : ℕ) : Prop := p^p ∣ arithmeticDerivative (primeBaseExp n)

theorem internal_event {k i n : ℕ} (hi : i < k) (hn : n < baseProduct k) :
    bad (primeAt i) n ↔ digit i n = 0 ∧ primeAt i ^ (primeAt i+1) ∣ numerator k n := by
  unfold bad
  rw [primeBaseExp_eq_product hn]
  by_cases hz : digit i n = 0
  · simpa only [hz, true_and, numerator, OMA.S_oeis_a368916.primorial] using
      zero_digit_event (Finset.range k) primeAt (fun j => digit j n)
        (fun j _ => prime_at j) prime_at_injective (Finset.mem_range.mpr hi) hz
  · have hpos : 0 < digit i n := Nat.pos_of_ne_zero hz
    have hfalse := positive_digit_prevents_event (Finset.range k) primeAt (fun j => digit j n)
      (fun j _ => prime_at j) prime_at_injective (Finset.mem_range.mpr hi) hpos (digit_lt i n)
    exact ⟨fun h => (hfalse h).elim, fun h => (hz h.1).elim⟩

theorem external_event {k p n : ℕ} (hp : p.Prime) (hn : n < baseProduct k)
    (outside : ∀ i < k, p ≠ primeAt i) :
    bad p n ↔ p^p ∣ numerator k n := by
  unfold bad
  rw [primeBaseExp_eq_product hn]
  exact outside_event (Finset.range k) primeAt (fun j => digit j n)
    (fun j _ => prime_at j) prime_at_injective hp
    (fun i hi => outside i (Finset.mem_range.mp hi))

theorem bad_dvd_numerator {k p n : ℕ} (hp : p.Prime) (hn : n < baseProduct k)
    (hb : bad p n) : p^p ∣ numerator k n := by
  by_cases hex : ∃ i < k, p = primeAt i
  · obtain ⟨i,hi,rfl⟩ := hex
    exact (pow_dvd_pow _ (Nat.le_succ _)).trans ((internal_event hi hn).mp hb).2
  · exact (external_event hp hn (by simpa only [not_exists, not_and] using hex)).mp hb

private theorem congruence_bound (p A B q : ℕ) (hp : p.Prime)
    (hB : ∃ c, B = p*c ∧ p.Coprime c) :
    ((Finset.range q).filter fun t => p^(p+1) ∣ A+B*t).card ≤ q/p^p+1 := by
  obtain ⟨c,rfl,hcop⟩ := hB
  have hgcd : (p^(p+1)).gcd (p*c) = p := by
    rw [pow_succ', Nat.gcd_mul_left, show (p^p).gcd c = 1 from hcop.pow_left _, mul_one]
  have h := affine_card_le_div_gcd (q := q) (A := A) (B := p*c) (pow_pos hp.pos (p+1))
  rw [hgcd, pow_succ', Nat.mul_div_cancel_left _ hp.pos] at h
  simpa only [pow_succ'] using h

theorem count_bad_column {k j r x p : ℕ} (hp : p.Prime)
    (hj : j < k) (hr : r < baseProduct j)
    (hblock : ∀ t < primeAt j, column j r x t < baseProduct k) : by
    classical
    exact ((Finset.range (primeAt j)).filter fun t => bad p (column j r x t)).card ≤
      primeAt j / p^p + 1 := by
  classical
  by_cases hex : ∃ i < k, p = primeAt i
  · obtain ⟨i,hi,rfl⟩ := hex
    by_cases hij : i = j
    · subst i
      trans 1
      · rw [← Finset.card_singleton 0]
        apply Finset.card_le_card
        intro t ht
        obtain ⟨ht,hbad⟩ := Finset.mem_filter.mp ht
        have htl := Finset.mem_range.mp ht
        have hzero := ((internal_event hj (hblock t htl)).mp hbad).1
        rw [show digit j (column j r x t) = t from digit_of_block hr htl x] at hzero
        exact Finset.mem_singleton.mpr hzero
      · exact Nat.succ_le_succ (Nat.zero_le _)
    · apply le_trans _ (congruence_bound _ (numerator k (column j r x 0)) _ _
        (prime_at i) (slope_factor hj hi hij))
      apply Finset.card_le_card
      intro t ht
      obtain ⟨ht,hbad⟩ := Finset.mem_filter.mp ht
      have htl := Finset.mem_range.mp ht
      have hdiv := ((internal_event hi (hblock t htl)).mp hbad).2
      rw [numerator_affine hj hr htl] at hdiv
      exact Finset.mem_filter.mpr ⟨ht,hdiv⟩
  · have outside : ∀ i < k, p ≠ primeAt i := by
      simpa only [not_exists, not_and] using hex
    apply le_trans _ (affine_card_le (q := primeAt j) (A := numerator k (column j r x 0))
      ((coprime_slope_if_outside hj hp outside).pow_left p))
    apply Finset.card_le_card
    intro t ht
    obtain ⟨ht,hbad⟩ := Finset.mem_filter.mp ht
    have htl := Finset.mem_range.mp ht
    have hdiv := (external_event hp (hblock t htl) outside).mp hbad
    rw [numerator_affine hj hr htl] at hdiv
    exact Finset.mem_filter.mpr ⟨ht,hdiv⟩

theorem primeAt_succ_le_twice (j : ℕ) : primeAt (j+1) ≤ 2 * primeAt j := by
  obtain ⟨p,hp,hlt,hle⟩ := Nat.bertrand (primeAt j) (prime_at j).ne_zero
  by_contra! hn
  exact (Nat.not_le_of_lt hlt) (Nat.le_nth_of_lt_nth_succ (hle.trans_lt hn) hp)

theorem bad_prime_le {j p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hnk : n < baseProduct (j+3)) (hb : bad p n) :
    p ≤ 8 * primeAt j := by
  let q := primeAt j
  have hq : 2 ≤ q := (prime_at j).two_le
  have hj : j ≤ q :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le _
  have h4 : primeAt (j+2) ≤ 4*q := by
    have h : primeAt (j+2) ≤ 2 * primeAt (j+1) := primeAt_succ_le_twice (j+1)
    have g := primeAt_succ_le_twice j
    omega
  have hP : baseProduct (j+3) ≤ (4*q)^(j+3) := by
    unfold baseProduct OMA.S_oeis_a368916.primorial
    conv_rhs => rw [← Finset.card_range (j+3), ← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro i hi
    have hil : i ≤ j+2 := by have := Finset.mem_range.mp hi; omega
    exact ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hil).trans h4
  have hS : numerator (j+3) n ≤ (8*q)^(8*q) := by
    have hJ : j+3 ≤ 8*q := by omega
    have hJ' : j+3+1 ≤ 8*q := by omega
    calc
      _ ≤ (j+3) * baseProduct (j+3) := numerator_le _ _
      _ ≤ (8*q) * (8*q)^(j+3) := Nat.mul_le_mul hJ
        (hP.trans (Nat.pow_le_pow_left (by omega) _))
      _ = (8*q)^(j+3+1) := (pow_succ' _ _).symm
      _ ≤ (8*q)^(8*q) := Nat.pow_le_pow_right (by omega) hJ'
  by_contra! hbad
  have hlt : (8*q)^(8*q) < p^p := by
    exact (Nat.pow_lt_pow_left hbad (by omega)).trans_le
      (Nat.pow_le_pow_right hp.pos hbad.le)
  exact (not_le_of_gt hlt) ((Nat.le_of_dvd (numerator_pos hn hnk)
    (bad_dvd_numerator hp hnk hb)).trans hS)

open Filter
open scoped Topology

theorem prime_count_over_size_tendsto (c : ℕ) (hc : 0 < c) :
    Tendsto (fun q : ℕ => (Nat.primeCounting (c*q) : ℝ) / (q : ℝ)) atTop (𝓝 0) := by
  have hlinear : Tendsto (fun q : ℕ => (c : ℝ)*(q : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (show 0 < (c : ℝ) by exact_mod_cast hc)).mpr
      tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hlinear
  have hzero : Tendsto (fun q : ℕ =>
      ((Real.log 4 + 1) * (c : ℝ)) / Real.log ((c : ℝ)*(q : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  refine squeeze_zero' (Eventually.of_forall fun q => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    ?_ hzero
  have hCheb := hlinear.eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hCheb, eventually_gt_atTop (0 : ℕ)] with q hq hqPos
  have castq : (0 : ℝ) < q := by exact_mod_cast hqPos
  have floorEq : ⌊(c : ℝ)*(q : ℝ)⌋₊ = c*q := by
    rw [← Nat.cast_mul, Nat.floor_natCast]
  rw [floorEq] at hq
  apply (div_le_iff₀ castq).mpr
  convert hq using 1 <;> first | rfl | ring

noncomputable def badModulus (T : Finset ℕ) : ℕ :=
  ∏ i ∈ T, primeAt i ^ primeAt i

theorem badModulus_pos (T : Finset ℕ) : 0 < badModulus T :=
  Finset.prod_pos (fun i _ => pow_pos (prime_at i).pos _)

private theorem prime_powers_dvd_iff (T : Finset ℕ) (e : ℕ → ℕ) (z : ℕ) :
    (∏ i ∈ T, primeAt i ^ e i) ∣ z ↔ ∀ i ∈ T, primeAt i ^ e i ∣ z := by
  refine ⟨fun h i hi => (Finset.dvd_prod_of_mem _ hi).trans h, ?_⟩
  intro h
  refine Finset.prod_dvd_of_isRelPrime ?_ h
  intro i _ l _ hne
  exact Nat.coprime_iff_isRelPrime.mp
    (((Nat.coprime_primes (prime_at i) (prime_at l)).mpr (fun eq => hne (prime_at_injective eq))).pow _ _)

private theorem product_dvd_numerator {k n : ℕ} {T : Finset ℕ}
    (hT : T ⊆ Finset.range k) (zero : ∀ i ∈ T, digit i n = 0) :
    (∏ i ∈ T, primeAt i) ∣ numerator k n := by
  unfold numerator
  apply Finset.dvd_sum
  intro i hi
  by_cases hit : i ∈ T
  · simp [zero i hit]
  · apply dvd_mul_of_dvd_right _ (digit i n)
    rw [show baseProduct k / primeAt i = ∏ l ∈ (Finset.range k).erase i, primeAt l from
      complement_eq_product _ _ hi (prime_at i).pos]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (fun l hl =>
      Finset.mem_erase.mpr ⟨fun eq => hit (eq ▸ hl),hT hl⟩)

/-- The intersection of a finite family of bad events in a column is one residue class,
provided all selected digits are zero. -/
theorem intersection_column_residue {k j r x : ℕ} (T : Finset ℕ)
    (hj : j < k) (hT : T ⊆ Finset.range k) (hjt : j ∉ T)
    (hr : r < baseProduct j)
    (hblock : ∀ t < primeAt j, column j r x t < baseProduct k)
    (zero : ∀ i ∈ T, digit i (column j r x 0) = 0) :
    ∃ a < badModulus T, ∀ t < primeAt j,
      (∀ i ∈ T, bad (primeAt i) (column j r x t)) ↔ t ≡ a [MOD badModulus T] := by
  let R := ∏ i ∈ T, primeAt i
  let V := ∏ i ∈ (Finset.range k).erase j \ T, primeAt i
  have hR : 0 < R := Finset.prod_pos (fun i _ => (prime_at i).pos)
  have hsubset : T ⊆ (Finset.range k).erase j := fun i hi =>
    Finset.mem_erase.mpr ⟨fun eq => hjt (eq ▸ hi), hT hi⟩
  have hSlope : slope k j = R*V := by
    rw [slope_eq_product hj]
    simpa only [R, V, mul_comm] using (Finset.prod_sdiff (f := primeAt) hsubset).symm
  have hcop : (badModulus T).Coprime V := by
    apply Nat.coprime_prod_left_iff.mpr
    intro i hi
    apply Nat.coprime_prod_right_iff.mpr
    intro l hl
    apply Nat.Coprime.pow_left
    apply (Nat.coprime_primes (prime_at i) (prime_at l)).mpr
    exact fun heq => (Finset.mem_sdiff.mp hl).2 (prime_at_injective heq ▸ hi)
  obtain ⟨A,hA⟩ := product_dvd_numerator hT zero
  have hPow : (∏ i ∈ T, primeAt i ^ (primeAt i + 1)) = R * badModulus T := by
    simp only [pow_succ', Finset.prod_mul_distrib, R, badModulus]
  obtain ⟨a,ha,hResidue⟩ := affine_residue (A := A) (badModulus_pos T) hcop
  refine ⟨a,ha,fun t ht => ?_⟩
  have hN : numerator k (column j r x t) = R * (A + V * t) := by
    rw [numerator_affine hj hr ht, hSlope, hA]
    ring
  have hEach (i : ℕ) (hi : i ∈ T) :
      bad (primeAt i) (column j r x t) ↔
        primeAt i ^ (primeAt i+1) ∣ numerator k (column j r x t) := by
    rw [internal_event (Finset.mem_range.mp (hT hi)) (hblock t ht),
      column_fixed_digit (i := i) (j := j) (fun eq => hjt (eq ▸ hi)) hr ht,
      zero i hi]
    simp
  have hAll :
      (∀ i ∈ T, bad (primeAt i) (column j r x t)) ↔
        (∏ i ∈ T, primeAt i ^ (primeAt i + 1)) ∣ numerator k (column j r x t) := by
    rw [prime_powers_dvd_iff T (fun i => primeAt i + 1)]
    exact ⟨fun h i hi => (hEach i hi).mp (h i hi), fun h i hi => (hEach i hi).mpr (h i hi)⟩
  rw [hAll, hPow, hN, Nat.mul_dvd_mul_iff_left hR, hResidue]

def tailBad (L n : ℕ) : Prop :=
  0 < n ∧ ∃ p, p.Prime ∧ L < p ∧ bad p n

private theorem dyadic_prime_bound {p : ℕ} (hp : p.Prime) :
    (1 : ℝ) / (p : ℝ)^p ≤ (2 : ℝ)⁻¹ ^ p := by
  rw [inv_pow, ← one_div]
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) h2 _)

theorem count_tail_column {j r x L : ℕ} (hr : r < baseProduct j)
    (hblock : ∀ t < primeAt j, column j r x t < baseProduct (j+3)) : by
    classical
    exact (((Finset.range (primeAt j)).filter fun t => tailBad L (column j r x t)).card : ℝ)
      ≤ (primeAt j : ℝ) * (2 : ℝ)⁻¹ ^ L + Nat.primeCounting (8 * primeAt j) := by
  classical
  let q := primeAt j
  let primes := (Nat.primesLE (8*q)).filter (L < ·)
  let B := fun p => (Finset.range q).filter fun t => bad p (column j r x t)
  have hs : (Finset.range q).filter (fun t => tailBad L (column j r x t)) ⊆ primes.biUnion B := by
    intro t ht
    obtain ⟨ht,hn,p,hp,hLp,hpBad⟩ := Finset.mem_filter.mp ht
    have hle := bad_prime_le hp hn (hblock t (Finset.mem_range.mp ht)) hpBad
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hle,hp⟩,hLp⟩,
      Finset.mem_filter.mpr ⟨ht,hpBad⟩⟩
  have hc : ((Finset.range q).filter (fun t => tailBad L (column j r x t))).card ≤
      ∑ p ∈ primes, (q/p^p+1) := by
    refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
    apply Finset.sum_le_sum
    intro p hp
    exact count_bad_column (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1)
      (show j < j+3 by omega) hr hblock
  have hcard : (primes.card : ℝ) ≤ Nat.primeCounting (8*q) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _) :
      primes.card ≤ (Nat.primesLE (8*q)).card)
  have hdyadic : ∑ p ∈ primes, (1 : ℝ) / (p : ℝ)^p ≤ (2 : ℝ)⁻¹ ^ L := by
    calc
      _ ≤ ∑ p ∈ primes, if L+1 ≤ p then (2 : ℝ)⁻¹ ^ p else 0 := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hp,hLp⟩ := Finset.mem_filter.mp hp
        rw [if_pos (Nat.succ_le_of_lt hLp)]
        exact dyadic_prime_bound (Nat.prime_of_mem_primesLE hp)
      _ ≤ ∑' p : ℕ, if L+1 ≤ p then (2 : ℝ)⁻¹ ^ p else 0 := by
        have hh : Summable (fun p : ℕ => if L+1 ≤ p then (2 : ℝ)⁻¹ ^ p else 0) := by
          apply Summable.of_nonneg_of_le (f := fun p : ℕ => (2 : ℝ)⁻¹ ^ p)
          · intro p
            split_ifs <;> positivity
          · intro p
            split_ifs
            · exact le_rfl
            · positivity
          · simpa only [one_div] using summable_geometric_two
        exact hh.sum_le_tsum _ (fun _ _ => by positivity)
      _ = (2 : ℝ)⁻¹ ^ L := by rw [tsum_geometric_inv_two_ge, pow_succ]; ring
  calc
    _ ≤ (↑(∑ p ∈ primes, (q/p^p+1)) : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ p ∈ primes, ((q : ℝ) * ((1 : ℝ) / (p : ℝ)^p) + 1) := by
      push_cast
      apply Finset.sum_le_sum
      intro p _
      rw [mul_one_div]
      exact add_le_add_left (by exact_mod_cast (Nat.cast_div_le (α := ℝ)
        (m := q) (n := p^p))) _
    _ = (q : ℝ) * (∑ p ∈ primes, (1 : ℝ) / (p : ℝ)^p) + primes.card := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hdyadic (Nat.cast_nonneg _)) hcard

noncomputable def count (P : ℕ → Prop) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter P).card

noncomputable def density (P : ℕ → Prop) (N : ℕ) : ℝ :=
  (count P N : ℝ) / (N : ℝ)

theorem count_mono {P : ℕ → Prop} {M N : ℕ} (h : M ≤ N) : count P M ≤ count P N := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

theorem count_le_size (P : ℕ → Prop) (N : ℕ) : count P N ≤ N := by
  classical
  simpa [count] using Finset.card_filter_le (Finset.range N) P

theorem count_prefix_bound {P : ℕ → Prop} {M N : ℕ} (h : M ≤ N) :
    count P N ≤ count P M + (N-M) := by
  classical
  let A := (Finset.range M).filter P
  let B := (Finset.range N).filter P
  have hsub : A ⊆ B := Finset.filter_subset_filter _ (Finset.range_mono h)
  have hs : B \ A ⊆ Finset.range N \ Finset.range M := by
    intro n hn
    obtain ⟨hb,ha⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hN,hP⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_sdiff.mpr ⟨hN, fun hm => ha (Finset.mem_filter.mpr ⟨hm,hP⟩)⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_sdiff_of_subset (Finset.range_mono h),
    Finset.card_range, Finset.card_range] at hc
  have hca := Finset.card_le_card hsub
  change B.card ≤ A.card + (N-M)
  omega

theorem tail_count_bulk {j X L N : ℕ} (hN : N < baseProduct (j+3))
    (hM : baseProduct (j+1) * X ≤ N) :
    (count (tailBad L) (baseProduct (j+1)*X) : ℝ) ≤
      ((baseProduct (j+1)*X : ℕ) : ℝ) *
        ((2 : ℝ)⁻¹^L + (Nat.primeCounting (8*primeAt j) : ℝ) / (primeAt j : ℝ)) := by
  classical
  have hq : (primeAt j : ℝ) ≠ 0 := by exact_mod_cast (prime_at j).ne_zero
  let K : ℝ := (primeAt j : ℝ) * (2 : ℝ)⁻¹^L + Nat.primeCounting (8*primeAt j)
  have eq : count (tailBad L) (baseProduct (j+1)*X) =
      ∑ r ∈ Finset.range (baseProduct j), ∑ x ∈ Finset.range X,
        ((Finset.range (primeAt j)).filter fun t => tailBad L (column j r x t)).card := by
    rw [count, PrimorialDigits.primorial_succ, mul_assoc]
    exact card_columnwise _ _ _ (PrimorialDigits.primorial_pos j) (prime_at j).pos _
  calc
    _ ≤ ∑ _r ∈ Finset.range (baseProduct j), ∑ _x ∈ Finset.range X, K := by
      rw [eq, Nat.cast_sum]
      apply Finset.sum_le_sum
      intro r hr
      rw [Nat.cast_sum]
      apply Finset.sum_le_sum
      intro x hx
      exact count_tail_column (Finset.mem_range.mp hr)
        (fun t ht => (((complete_column_lt (Finset.mem_range.mp hr) (Finset.mem_range.mp hx) ht).trans_le hM).trans hN))
    _ = _ := by
      simp only [K, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        PrimorialDigits.primorial_succ, Nat.cast_mul]
      field_simp [hq]

def intersection (T : Finset ℕ) (n : ℕ) : Prop := ∀ i ∈ T, bad (primeAt i) n

def selectedZero (T : Finset ℕ) (n : ℕ) : Prop := ∀ i ∈ T, digit i n = 0

theorem intersection_count_column {k j r x : ℕ} (T : Finset ℕ)
    (hj : j < k) (hT : T ⊆ Finset.range j) (hr : r < baseProduct j)
    (hblock : ∀ t < primeAt j, column j r x t < baseProduct k) : by
    classical
    exact |(((Finset.range (primeAt j)).filter fun t => intersection T (column j r x t)).card : ℝ)
      - (if selectedZero T r then (primeAt j : ℝ) / (badModulus T : ℝ) else 0)| ≤ 1 := by
  classical
  have hT' := hT.trans (Finset.range_mono hj.le)
  have hnot : j ∉ T := fun h => (Nat.lt_irrefl j) (Finset.mem_range.mp (hT h))
  have hfixed : ∀ i ∈ T, ∀ t, digit i (column j r x t) = digit i r :=
    fun i hi t => digit_lower_of_block (Finset.mem_range.mp (hT hi)) r t x
  by_cases hsel : selectedZero T r
  · obtain ⟨a,ha,hequiv⟩ := intersection_column_residue T hj hT' hnot hr hblock
      (fun i hi => (hfixed i hi 0).trans (hsel i hi))
    rw [if_pos hsel]
    have heq : ((Finset.range (primeAt j)).filter fun t => intersection T (column j r x t)) =
        (Finset.range (primeAt j)).filter (fun t => t ≡ a [MOD badModulus T]) := by
      ext t
      simp only [Finset.mem_filter]
      exact and_congr_right (fun ht => hequiv _ (Finset.mem_range.mp ht))
    rw [heq]
    obtain ⟨lo,hi⟩ := modEq_card_bounds (q := primeAt j) ha
    have hLo : ((primeAt j / badModulus T : ℕ) : ℝ) ≤
        (((Finset.range (primeAt j)).filter fun t => t ≡ a [MOD badModulus T]).card : ℝ) := by
      exact_mod_cast lo
    have hHi : (((Finset.range (primeAt j)).filter fun t => t ≡ a [MOD badModulus T]).card : ℝ) ≤
        ((primeAt j / badModulus T : ℕ) : ℝ) + 1 := by exact_mod_cast hi
    have hf := Nat.cast_div_le (α := ℝ) (m := primeAt j) (n := badModulus T)
    have hg := Nat.lt_floor_add_one ((primeAt j : ℝ)/(badModulus T : ℝ))
    rw [Nat.floor_div_eq_div] at hg
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [if_neg hsel]
    have heq : ((Finset.range (primeAt j)).filter fun t => intersection T (column j r x t)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro t ht hbad
      apply hsel
      intro i hi
      have h := (internal_event (Finset.mem_range.mp (hT' hi)) (hblock t (Finset.mem_range.mp ht))).mp
        (hbad i hi)
      simpa only [hfixed i hi t] using h.1
    simp [heq]

theorem selected_count_mul {T : Finset ℕ} {j : ℕ} (hT : T ⊆ Finset.range j) :
    count (selectedZero T) (baseProduct j) * (∏ i ∈ T, primeAt i) = baseProduct j := by
  classical
  have hEq : selectedZero T = allSelectedZero (fun i => i ∈ T) j := by
    funext n
    apply propext
    exact ⟨fun h i _ hi => h i hi, fun h i hi => h i (hT hi) hi⟩
  rw [hEq, count, card_selected_zero]
  have hC : (∏ i ∈ Finset.range j, @ite ℕ (i ∈ T) (Classical.propDecidable _) 1 (primeAt i)) =
      ∏ i ∈ Finset.range j \ T, primeAt i := by
    have eq : Finset.range j \ T = (Finset.range j).filter (· ∉ T) := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_filter]
    rw [eq, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ T <;> simp [hi]
  rw [hC, Finset.prod_sdiff hT]
  rfl

noncomputable def mass (T : Finset ℕ) : ℝ :=
  1 / ((↑(∏ i ∈ T, primeAt i) : ℝ) * (badModulus T : ℝ))

theorem intersection_count_bulk {k j X : ℕ} (T : Finset ℕ)
    (hj : j < k) (hT : T ⊆ Finset.range j) (hB : baseProduct (j+1)*X ≤ baseProduct k) :
    |(count (intersection T) (baseProduct (j+1)*X) : ℝ) -
       ((baseProduct (j+1)*X : ℕ) : ℝ) * mass T| ≤
      (baseProduct j : ℝ) * (X : ℝ) := by
  classical
  let A := Finset.range (baseProduct j)
  let U := Finset.range X
  let q := primeAt j
  let R := ∏ i ∈ T, primeAt i
  let E : ℕ → ℝ := fun r => if selectedZero T r then (q : ℝ)/(badModulus T : ℝ) else 0
  let C := fun r x => ((Finset.range q).filter fun t => intersection T (column j r x t)).card
  have hC : count (intersection T) (baseProduct (j+1)*X) = ∑ r ∈ A, ∑ x ∈ U, C r x := by
    rw [count, PrimorialDigits.primorial_succ, mul_assoc]
    exact card_columnwise _ _ _ (PrimorialDigits.primorial_pos j) (prime_at j).pos _
  have hE : ∑ r ∈ A, ∑ _x ∈ U, E r = ((baseProduct (j+1)*X : ℕ) : ℝ) * mass T := by
    rw [Finset.sum_comm]
    simp only [A, U, E, ← Finset.sum_filter, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    change (X : ℝ) * ((count (selectedZero T) (baseProduct j) : ℝ) * ((q : ℝ) / (badModulus T : ℝ))) = _
    have hCR : (count (selectedZero T) (baseProduct j) : ℝ) * (R : ℝ) = baseProduct j := by
      exact_mod_cast (selected_count_mul hT)
    have hR : (R : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.prod_pos (fun i (_ : i ∈ T) => (prime_at i).pos)).ne'
    have hM : (badModulus T : ℝ) ≠ 0 := by exact_mod_cast (badModulus_pos T).ne'
    simp only [mass, PrimorialDigits.primorial_succ, Nat.cast_mul]
    change _ = (baseProduct j : ℝ) * (q : ℝ) * (X : ℝ) *
      (1 / ((R : ℝ) * (badModulus T : ℝ)))
    rw [← hCR]
    field_simp
  rw [hC, ← hE]
  simp_rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ r ∈ A, |∑ x ∈ U, ((C r x : ℝ) - E r)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ A, ∑ _x ∈ U, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro r hr
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro x hx
      exact intersection_count_column T hj hT (Finset.mem_range.mp hr)
        (fun t ht => (complete_column_lt (Finset.mem_range.mp hr) (Finset.mem_range.mp hx) ht).trans_le hB)
    _ = _ := by simp [A, U, nsmul_eq_mul]

theorem remainder_bound {N j : ℕ} (hN : baseProduct (j+2) ≤ N) :
    ((N - baseProduct (j+1) * (N / baseProduct (j+1)) : ℕ) : ℝ) ≤
      (N : ℝ) / (primeAt (j+1) : ℝ) := by
  let P := baseProduct (j+1)
  have hPP : P * primeAt (j+1) ≤ N := by
    rw [← PrimorialDigits.primorial_succ]
    exact hN
  have hmod : N % P = N-P*(N/P) := by
    have eq := Nat.mod_add_div N P
    omega
  change ((N-P*(N/P) : ℕ) : ℝ) ≤ _
  rw [← hmod]
  have hle : ((N % P : ℕ) : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast (Nat.mod_lt N (PrimorialDigits.primorial_pos (j+1))).le
  apply hle.trans
  apply (le_div_iff₀ (show (0 : ℝ) < primeAt (j+1) by exact_mod_cast (prime_at (j+1)).pos)).mpr
  exact_mod_cast hPP

theorem tail_density_bound {N j L : ℕ} (hlo : baseProduct (j+2) ≤ N)
    (hhi : N < baseProduct (j+3)) :
    density (tailBad L) N ≤
      (2 : ℝ)⁻¹^L + (Nat.primeCounting (8*primeAt j) : ℝ) / (primeAt j : ℝ) +
        1 / (primeAt (j+1) : ℝ) := by
  let P := baseProduct (j+1)
  let X := N/P
  let M := P*X
  let K : ℝ := (2 : ℝ)⁻¹^L + (Nat.primeCounting (8*primeAt j) : ℝ) / (primeAt j : ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hM : M ≤ N := Nat.mul_div_le _ _
  have hN : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (PrimorialDigits.primorial_pos (j+2)).trans_le hlo
  unfold density
  apply (div_le_iff₀ hN).mpr
  calc
    _ ≤ (count (tailBad L) M : ℝ) + ((N-M : ℕ) : ℝ) := by
      exact_mod_cast (count_prefix_bound (P := tailBad L) hM)
    _ ≤ (M : ℝ) * K + (N : ℝ) / (primeAt (j+1) : ℝ) :=
      add_le_add (tail_count_bulk hhi hM) (remainder_bound hlo)
    _ ≤ (N : ℝ) * K + (N : ℝ) / (primeAt (j+1) : ℝ) := by
      gcongr
    _ = _ := by dsimp [K]; ring

theorem intersection_density_bound {N j : ℕ} (T : Finset ℕ)
    (hT : T ⊆ Finset.range j) (hlo : baseProduct (j+2) ≤ N) (hhi : N < baseProduct (j+3)) :
    |density (intersection T) N - mass T| ≤
      1 / (primeAt j : ℝ) + 1 / (primeAt (j+1) : ℝ) := by
  let P := baseProduct (j+1)
  let X := N/P
  let M := P*X
  let q := primeAt j
  let C := fun n => count (intersection T) n
  have hq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (prime_at j).pos
  have hN : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (PrimorialDigits.primorial_pos (j+2)).trans_le hlo
  have hM : M ≤ N := Nat.mul_div_le _ _
  have hM' : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hM
  have hRm : ((N-M : ℕ) : ℝ) = (N : ℝ) - (M : ℝ) := Nat.cast_sub hM
  have hLo : (C M : ℝ) ≤ (C N : ℝ) := by
    exact_mod_cast (count_mono (P := intersection T) hM)
  have hHi : (C N : ℝ) ≤ (C M : ℝ) + ((N-M : ℕ) : ℝ) := by
    exact_mod_cast (count_prefix_bound (P := intersection T) hM)
  have hMass0 : 0 ≤ mass T := by unfold mass; positivity
  have hMass1 : mass T ≤ 1 := by
    unfold mass
    have h : 1 ≤ (∏ i ∈ T, primeAt i) * badModulus T :=
      Nat.succ_le_of_lt (Nat.mul_pos (Finset.prod_pos (fun i _ => (prime_at i).pos)) (badModulus_pos T))
    exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)
  have hSc : (baseProduct j : ℝ)*(X : ℝ) = (M : ℝ) / (q : ℝ) := by
    dsimp [M, P, q]
    rw [PrimorialDigits.primorial_succ]
    push_cast
    calc
      _ = ((baseProduct j : ℝ) * (X : ℝ)) * (q : ℝ) / (q : ℝ) :=
        (mul_div_cancel_right₀ _ hq.ne').symm
      _ = _ := by congr 1; dsimp [q]; ring
  have hB := intersection_count_bulk T (show j < j+3 by omega) hT (hM.trans hhi.le)
  change |(C M : ℝ) - (M : ℝ) * mass T| ≤ _ at hB
  rw [hSc] at hB
  obtain ⟨hBL,hBH⟩ := abs_le.mp hB
  have hD :
      |(C N : ℝ) - (N : ℝ)*mass T| ≤ (M : ℝ)/(q : ℝ) + ((N-M : ℕ) : ℝ) := by
    have hp0 : 0 ≤ ((N : ℝ)-(M : ℝ))*mass T := mul_nonneg (sub_nonneg.mpr hM') hMass0
    have hp1 : ((N : ℝ)-(M : ℝ))*mass T ≤ (N : ℝ)-(M : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hMass1 (sub_nonneg.mpr hM')
    rw [hRm] at hHi ⊢
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hFinal :
      |(C N : ℝ) - (N : ℝ)*mass T| ≤
        (N : ℝ)/(q : ℝ) + (N : ℝ)/(primeAt (j+1) : ℝ) :=
    hD.trans (add_le_add (div_le_div_of_nonneg_right hM' hq.le) (remainder_bound hlo))
  change |(C N : ℝ)/(N : ℝ) - mass T| ≤ _
  have hdiv : ((N : ℝ)*mass T)/(N : ℝ) = mass T := by field_simp
  rw [← hdiv, ← sub_div,
    abs_div, abs_of_pos hN]
  apply (div_le_iff₀ hN).mpr
  convert hFinal using 1 <;> first | rfl | ring

theorem primeAt_tendsto : Tendsto primeAt atTop atTop :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop

theorem inverse_primeAt_tendsto :
    Tendsto (fun j : ℕ => 1 / (primeAt j : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => (primeAt j : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp primeAt_tendsto
  exact tendsto_const_nhds.div_atTop h

theorem inverse_next_primeAt_tendsto :
    Tendsto (fun j : ℕ => 1 / (primeAt (j+1) : ℝ)) atTop (𝓝 0) :=
  inverse_primeAt_tendsto.comp (tendsto_atTop_mono (fun j => Nat.le_succ j) tendsto_id)

theorem window_index_ge {J j N : ℕ}
    (hJ : baseProduct (J+2) ≤ N) (hj : N < baseProduct (j+3)) : J ≤ j := by
  by_contra! h
  exact (not_lt_of_ge ((primorial_strictMono.monotone (show j+3 ≤ J+2 by omega)).trans hJ)) hj

theorem intersection_density_tendsto (T : Finset ℕ) :
    Tendsto (density (intersection T)) atTop (𝓝 (mass T)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have he : Tendsto (fun j : ℕ => 1 / (primeAt j : ℝ) + 1/(primeAt (j+1) : ℝ))
      atTop (𝓝 0) := by
    simpa only [zero_add] using inverse_primeAt_tendsto.add inverse_next_primeAt_tendsto
  have hu := he.eventually (gt_mem_nhds hε)
  obtain ⟨J,hJ⟩ := Filter.eventually_atTop.mp hu
  let K := max J (T.sup id + 1)
  refine ⟨baseProduct (K+2), fun N hN => ?_⟩
  have hN' : baseProduct 2 ≤ N :=
    (primorial_strictMono.monotone (show 2 ≤ K+2 by omega)).trans hN
  obtain ⟨j,hlo,hhi⟩ := exists_window hN'
  have hj : K ≤ j := window_index_ge hN hhi
  have hT : T ⊆ Finset.range j := by
    intro i hi
    have hi' : i ≤ T.sup id := Finset.le_sup (f := id) hi
    have hK' : T.sup id + 1 ≤ K := le_max_right _ _
    exact Finset.mem_range.mpr (by omega)
  rw [Real.dist_eq]
  exact (intersection_density_bound T hT hlo hhi).trans_lt (hJ j ((le_max_left _ _).trans hj))

noncomputable def massAt (i : ℕ) : ℝ :=
  1 / (primeAt i : ℝ)^(1+primeAt i)

theorem mass_eq_prod (T : Finset ℕ) : mass T = ∏ i ∈ T, massAt i := by
  simp only [mass, badModulus, massAt, Nat.cast_prod, Nat.cast_pow,
    ← Finset.prod_mul_distrib, pow_add, pow_one, Finset.prod_div_distrib, Finset.prod_const_one]

def good (T : Finset ℕ) (n : ℕ) : Prop := ∀ i ∈ T, ¬ bad (primeAt i) n

noncomputable def indic (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

private theorem indic_count (P : ℕ → Prop) (N : ℕ) :
    (count P N : ℝ) = ∑ n ∈ Finset.range N, indic (P n) := by
  classical
  simp only [count, indic, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem indic_intersection (T : Finset ℕ) (n : ℕ) :
    (∏ i ∈ T, indic (bad (primeAt i) n)) = indic (intersection T n) := by
  classical
  by_cases h : intersection T n
  · have eq : (∏ i ∈ T, indic (bad (primeAt i) n)) = ∏ _i ∈ T, (1 : ℝ) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [indic, h i hi]
    rw [eq]
    simp [indic, h]
  · have hex : ∃ i ∈ T, ¬ bad (primeAt i) n := by simpa [intersection] using h
    obtain ⟨i,hi,hb⟩ := hex
    rw [Finset.prod_eq_zero hi (by simp [indic, hb])]
    simp [indic, h]

private theorem indic_good (T : Finset ℕ) (n : ℕ) :
    indic (good T n) = ∏ i ∈ T, (1 - indic (bad (primeAt i) n)) := by
  classical
  by_cases h : good T n
  · have eq : (∏ i ∈ T, (1 - indic (bad (primeAt i) n))) = ∏ _i ∈ T, (1 : ℝ) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [indic, h i hi]
    rw [eq]
    simp [indic, h]
  · have hex : ∃ i ∈ T, bad (primeAt i) n := by simpa [good] using h
    obtain ⟨i,hi,hb⟩ := hex
    rw [Finset.prod_eq_zero hi (by simp [indic, hb])]
    simp [indic, h]

theorem good_density_eq (T : Finset ℕ) (N : ℕ) :
    density (good T) N = ∑ U ∈ T.powerset, (-1 : ℝ)^U.card * density (intersection U) N := by
  classical
  simp only [density, indic_count, indic_good, Finset.prod_sub (fun _ => 1)
    (fun i => indic (bad (primeAt i) _)), Finset.prod_const_one, mul_one, indic_intersection]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro U _
  rw [← Finset.mul_sum, mul_div_assoc]

theorem good_density_tendsto (T : Finset ℕ) :
    Tendsto (density (good T)) atTop (𝓝 (∏ i ∈ T, (1 - massAt i))) := by
  rw [Finset.prod_sub (fun _ => 1) massAt]
  simp only [Finset.prod_const_one, mul_one, ← mass_eq_prod]
  rw [show density (good T) = (fun N =>
    ∑ U ∈ T.powerset, (-1 : ℝ)^U.card * density (intersection U) N) from
      funext (good_density_eq T)]
  exact tendsto_finsetSum _ (fun U _ => tendsto_const_nhds.mul (intersection_density_tendsto U))

private theorem exists_prime_index {p : ℕ} (hp : p.Prime) : ∃ i, primeAt i = p := by
  have h := Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime
  exact Set.mem_range.mp (h.symm ▸ (show p ∈ Set.ofPred Nat.Prime from hp))

noncomputable def primeIndexEquiv : ℕ ≃ {p : ℕ // p.Prime} :=
  Equiv.ofBijective (fun i => ⟨primeAt i, prime_at i⟩)
    ⟨fun _ _ h => prime_at_injective (congrArg Subtype.val h),
      fun p => by obtain ⟨i,hi⟩ := exists_prime_index p.prop; exact ⟨i,Subtype.ext hi⟩⟩

noncomputable def targetProduct : ℝ :=
  tprod (fun p : {q : ℕ // q.Prime} => 1 - 1 / (p.val : ℝ)^(1+p.val))

theorem product_tendsto :
    Tendsto (fun L : ℕ => ∏ i ∈ Finset.range (L+1), (1 - massAt i)) atTop (𝓝 targetProduct) := by
  have hs : Summable massAt := by
    apply Summable.of_nonneg_of_le (f := fun i : ℕ => ((1 : ℝ) / 2)^i)
    · intro i
      unfold massAt
      positivity
    · intro i
      have hq : i ≤ primeAt i := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le _
      have hq2 : (2 : ℝ) ≤ primeAt i := by exact_mod_cast (prime_at i).two_le
      have hpower : (2 : ℝ)^i ≤ (primeAt i : ℝ)^(1+primeAt i) :=
        (pow_le_pow_left₀ (by norm_num) hq2 _).trans
          (pow_le_pow_right₀ (by linarith) (by omega))
      rw [div_pow, one_pow]
      exact one_div_le_one_div_of_le (by positivity) hpower
    · exact summable_geometric_two
  have hm : Multipliable (fun i => 1 - massAt i) := by
    simpa only [sub_eq_add_neg] using Real.multipliable_one_add_of_summable hs.neg
  have heq : tprod (fun i => 1 - massAt i) = targetProduct := by
    exact primeIndexEquiv.tprod_eq (fun p => 1 - 1 / (p.val : ℝ)^(1+p.val))
  rw [← heq]
  exact hm.hasProd.tendsto_prod_nat.comp (tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id)

def goodAll (n : ℕ) : Prop := ∀ p, p.Prime → ¬ bad p n

theorem good_count_gap (L N : ℕ) :
    count goodAll N ≤ count (good (Finset.range (L+1))) N ∧
    count (good (Finset.range (L+1))) N ≤ count goodAll N + count (tailBad L) N + 1 := by
  classical
  let A := (Finset.range N).filter goodAll
  let B := (Finset.range N).filter (good (Finset.range (L+1)))
  let D := (Finset.range N).filter (tailBad L)
  have hAB : A ⊆ B := by
    intro n hn
    obtain ⟨hn,h⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hn, fun i _ => h _ (prime_at i)⟩
  have hBD : B \ A ⊆ D ∪ {0} := by
    intro n hn
    obtain ⟨hnB,hnA⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hnN,hnGood⟩ := Finset.mem_filter.mp hnB
    by_cases hz : n = 0
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hz)
    · have hnot : ¬ goodAll n := fun h => hnA (Finset.mem_filter.mpr ⟨hnN,h⟩)
      have hex : ∃ p, p.Prime ∧ bad p n := by simpa [goodAll] using hnot
      obtain ⟨p,hp,hbad⟩ := hex
      obtain ⟨i,hi⟩ := exists_prime_index hp
      have hlarge : L < p := by
        by_contra! hle
        have hip : i ≤ p := hi ▸ (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le i
        have hsmall : i ∈ Finset.range (L+1) := Finset.mem_range.mpr (by omega)
        exact (hnGood i hsmall) (hi.symm ▸ hbad)
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hnN,Nat.pos_of_ne_zero hz,p,hp,hlarge,hbad⟩)
  have hd := (Finset.card_le_card hBD).trans (Finset.card_union_le D ({0} : Finset ℕ))
  rw [Finset.card_singleton, Finset.card_sdiff_of_subset hAB] at hd
  have hmono := Finset.card_le_card hAB
  change A.card ≤ B.card ∧ B.card ≤ A.card + D.card + 1
  omega

theorem eventually_tail_density (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, density (tailBad L) N ≤ (2 : ℝ)⁻¹^L + ε := by
  have hprime : Tendsto (fun j : ℕ => (Nat.primeCounting (8*primeAt j) : ℝ)/(primeAt j : ℝ))
      atTop (𝓝 0) :=
    (prime_count_over_size_tendsto 8 (by decide)).comp primeAt_tendsto
  have he : Tendsto (fun j : ℕ =>
      (Nat.primeCounting (8*primeAt j) : ℝ)/(primeAt j : ℝ) +
        1/(primeAt (j+1) : ℝ)) atTop (𝓝 0) := by
    simpa only [zero_add] using hprime.add inverse_next_primeAt_tendsto
  obtain ⟨J,hJ⟩ := Filter.eventually_atTop.mp (he.eventually (gt_mem_nhds hε))
  refine Filter.eventually_atTop.mpr ⟨baseProduct (J+2), fun N hN => ?_⟩
  have hN' : baseProduct 2 ≤ N :=
    (primorial_strictMono.monotone (show 2 ≤ J+2 by omega)).trans hN
  obtain ⟨j,hlo,hhi⟩ := exists_window hN'
  have hj : J ≤ j := window_index_ge hN hhi
  have herr := hJ j hj
  have hb := tail_density_bound (L := L) hlo hhi
  linarith

theorem good_density_gap {L N : ℕ} (hN : 0 < N) :
    dist (density goodAll N) (density (good (Finset.range (L+1))) N) ≤
      density (tailBad L) N + 1/(N : ℝ) := by
  obtain ⟨hm,hb⟩ := good_count_gap L N
  have hr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hm' : (count goodAll N : ℝ) ≤ count (good (Finset.range (L+1))) N := by exact_mod_cast hm
  have hb' : (count (good (Finset.range (L+1))) N : ℝ) ≤
      (count goodAll N : ℝ) + (count (tailBad L) N : ℝ) + 1 := by exact_mod_cast hb
  have hd := sub_nonpos.mpr (div_le_div_of_nonneg_right hm' hr.le)
  unfold density
  rw [Real.dist_eq, abs_of_nonpos hd, neg_sub]
  simp only [← sub_div, ← add_div]
  apply div_le_div_of_nonneg_right _ hr.le
  linarith

theorem good_all_tendsto : Tendsto (density goodAll) atTop (𝓝 targetProduct) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hSmall : ∀ᶠ L : ℕ in atTop, (2 : ℝ)⁻¹^L < ε/4 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).eventually (gt_mem_nhds (by linarith))
  have hProd := Metric.tendsto_nhds.mp product_tendsto (ε/4) (by positivity)
  obtain ⟨L,hDyadic,hProdL⟩ := (hSmall.and hProd).exists
  let P := ∏ i ∈ Finset.range (L+1), (1-massAt i)
  have hNear := Metric.tendsto_nhds.mp (good_density_tendsto (Finset.range (L+1))) (ε/4) (by positivity)
  have hTail := eventually_tail_density L (show (0 : ℝ) < ε/8 by positivity)
  have hInv : Tendsto (fun N : ℕ => 1/(N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hNear, hTail, hInv.eventually (gt_mem_nhds (show 0 < ε/8 by positivity)),
    eventually_gt_atTop (0 : ℕ)] with N hGood hBad hNinv hN
  have hGap := good_density_gap (L := L) hN
  calc
    _ ≤ dist (density goodAll N) (density (good (Finset.range (L+1))) N) +
        dist (density (good (Finset.range (L+1))) N) targetProduct := dist_triangle _ _ _
    _ ≤ dist (density goodAll N) (density (good (Finset.range (L+1))) N) +
        (dist (density (good (Finset.range (L+1))) N) P + dist P targetProduct) :=
      add_le_add_right (dist_triangle _ P _) _
    _ < ε := by
      change dist (density (good (Finset.range (L+1))) N) P < ε/4 at hGood
      change dist P targetProduct < ε/4 at hProdL
      linarith

end PrimorialColumns


theorem OMA.solution : type_of% @OMA.S_oeis_a368916.main := by
  intro _
  change Filter.Tendsto (PrimorialColumns.density PrimorialColumns.goodAll)
    Filter.atTop (nhds PrimorialColumns.targetProduct)
  exact PrimorialColumns.good_all_tendsto

