import OMAStatements.S_oeis_a352797

namespace OMA.S_oeis_a352797

open Nat

private abbrev tau (n : ℕ) := n.divisors.card

/-- Before the first non-power record, every divisor count is bounded
by the count at an earlier or equal power of two. -/
private theorem dominated {k t : ℕ} (ht : FirstNonPower k t) {u : ℕ}
    (hu : 0 < u) (hut : u < t) :
    ∃ i : ℕ, 2 ^ i ≤ u ∧ tau (k * u) ≤ tau (k * 2 ^ i) := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases hpow : ∃ i : ℕ, u = 2 ^ i
    · obtain ⟨i, rfl⟩ := hpow
      exact ⟨i, le_rfl, le_rfl⟩
    have hnot : ¬ DivisorRecord k u := fun h =>
      hut.not_ge (ht.2 ⟨h, hpow⟩)
    obtain ⟨v, hv, hvu, hcount⟩ : ∃ v, 0 < v ∧ v < u ∧
        tau (k * v) ≥ tau (k * u) := by
      unfold DivisorRecord at hnot
      push Not at hnot
      exact hnot hu
    obtain ⟨i, hi, hle⟩ := ih v hvu hv (hvu.trans hut)
    exact ⟨i, hi.trans hvu.le, hcount.trans hle⟩

private theorem tau_prime_mul {p x : ℕ} (hp : p.Prime) (hx : ¬ p ∣ x) (a : ℕ) :
    tau (p ^ a * x) = (a + 1) * tau x := by
  change (p ^ a * x).divisors.card = (a + 1) * x.divisors.card
  rw [((hp.coprime_iff_not_dvd.mpr hx).pow_left a).card_divisors_mul]
  simp [Nat.divisors_prime_pow hp]

/-- Delete the factor at two. Any earlier non-power record for the odd
part would also beat every preceding power of two for the original base. -/
private theorem odd_of_record {k t : ℕ} (hk : 0 < k) (ht : FirstNonPower k t)
    (hsmall : ∀ j : ℕ, 0 < j → j < k → ∃ r < t, FirstNonPower j r) : Odd k := by
  by_contra! hodd
  have htwo : 2 ∣ k := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
  let K := ordCompl[2] k
  let a := k.factorization 2
  have hK : 0 < K := ordCompl_pos 2 hk.ne'
  have hkfac : 2 ^ a * K = k := ordProj_mul_ordCompl_eq_self k 2
  have ha : 0 < a := Nat.Prime.factorization_pos_of_dvd prime_two hk.ne' htwo
  have hKlt : K < k := by
    rw [← hkfac]
    simpa using Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) ha.ne') hK
  obtain ⟨s, hst, hs⟩ := hsmall K hK hKlt
  obtain ⟨i, hi, hicount⟩ := dominated ht hs.1.1.1 hst
  have his : 2 ^ i < s := lt_of_le_of_ne hi (fun h => hs.1.2 ⟨i, h.symm⟩)
  have hgood := hs.1.1.2 (2 ^ i) (by positivity) his
  let S := ordCompl[2] s
  let b := s.factorization 2
  have hS : 0 < S := ordCompl_pos 2 hs.1.1.1.ne'
  change tau (K * 2 ^ i) < tau (K * s) at hgood
  have hsfac : 2 ^ b * S = s := ordProj_mul_ordCompl_eq_self s 2
  have hKn : ¬ 2 ∣ K := not_dvd_ordCompl prime_two hk.ne'
  have hSn : ¬ 2 ∣ S := not_dvd_ordCompl prime_two hs.1.1.1.ne'
  have hKSn : ¬ 2 ∣ K * S := fun h => (prime_two.dvd_mul.mp h).elim hKn hSn
  have hmul (u v : ℕ) :
      (2 ^ u * K) * (2 ^ v * S) = 2 ^ (u + v) * (K * S) := by rw [pow_add]; ac_rfl
  have hone (u v : ℕ) : (2 ^ u * K) * 2 ^ v = 2 ^ (u + v) * K := by
    rw [pow_add]
    ac_rfl
  rw [← hkfac, ← hsfac, hmul, hone, tau_prime_mul prime_two hKSn,
    tau_prime_mul prime_two hKn] at hicount
  rw [← hsfac, show K * (2 ^ b * S) = 2 ^ b * (K * S) by ac_rfl, mul_comm K (2 ^ i),
    tau_prime_mul prime_two hKSn, tau_prime_mul prime_two hKn] at hgood
  have hcard : tau K ≤ tau (K * S) :=
    Finset.card_le_card (divisors_subset_of_dvd (by positivity) (dvd_mul_right K S))
  nlinarith [Nat.mul_le_mul_left a hcard]

private theorem separate {n p q : ℕ} (hn : 0 < n) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    ∃ r : ℕ, 0 < r ∧ ¬ p ∣ r ∧ ¬ q ∣ r ∧
      n = p ^ n.factorization p * q ^ n.factorization q * r := by
  let s := ordCompl[q] n
  have hs : 0 < s := ordCompl_pos q hn.ne'
  have hpval : s.factorization p = n.factorization p := by
    rw [show s = ordCompl[q] n from rfl, factorization_ordCompl, Finsupp.erase_ne hpq]
  refine ⟨ordCompl[p] s, ordCompl_pos p hs.ne', not_dvd_ordCompl hp hs.ne', ?_, ?_⟩
  · exact fun h => not_dvd_ordCompl hq hn.ne' (h.trans (ordCompl_dvd s p))
  calc
    n = q ^ n.factorization q * s := (ordProj_mul_ordCompl_eq_self n q).symm
    _ = q ^ n.factorization q * (p ^ s.factorization p * ordCompl[p] s) := by
      rw [ordProj_mul_ordCompl_eq_self s p]
    _ = _ := by rw [hpval]; ac_rfl

private theorem tau_two_primes {p q x : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpx : ¬ p ∣ x) (hqx : ¬ q ∣ x) (a b : ℕ) :
    tau (p ^ a * q ^ b * x) = (a + 1) * (b + 1) * tau x := by
  have hqn : ¬ p ∣ q ^ b :=
    fun h => hpq ((prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))
  rw [mul_assoc, tau_prime_mul hp (fun h => (hp.dvd_mul.mp h).elim hqn hpx),
    tau_prime_mul hq hqx, mul_assoc]

private theorem tau_two_products {p q K S : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hKp : ¬ p ∣ K) (hKq : ¬ q ∣ K) (hSp : ¬ p ∣ S) (hSq : ¬ q ∣ S)
    (a b c d : ℕ) :
    tau ((p ^ a * q ^ b * K) * (p ^ c * q ^ d * S)) =
      (a + c + 1) * (b + d + 1) * tau (K * S) := by
  rw [show (p ^ a * q ^ b * K) * (p ^ c * q ^ d * S) =
      p ^ (a + c) * q ^ (b + d) * (K * S) by rw [pow_add, pow_add]; ac_rfl]
  exact tau_two_primes hp hq hpq
    (fun h => (hp.dvd_mul.mp h).elim hKp hSp)
    (fun h => (hq.dvd_mul.mp h).elim hKq hSq) _ _

private theorem swap_lt {p q a b K : ℕ} (hp : 0 < p) (hpq : p < q)
    (hab : a < b) (hK : 0 < K) : p ^ b * q ^ a * K < p ^ a * q ^ b * K := by
  have he : b = a + (b - a) := by omega
  have hpows : p ^ (b - a) < q ^ (b - a) :=
    Nat.pow_lt_pow_left hpq (by omega)
  have hfac := mul_pos (mul_pos (pow_pos hp a) (pow_pos (hp.trans hpq) a)) hK
  have h := Nat.mul_lt_mul_of_pos_left hpows hfac
  conv_lhs => rw [he, pow_add]
  conv_rhs => rw [he, pow_add]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

private theorem swap_le {p q a b K : ℕ} (hp : 0 < p) (hpq : p < q)
    (hab : a ≤ b) (hK : 0 < K) : p ^ b * q ^ a * K ≤ p ^ a * q ^ b * K := by
  obtain rfl | hlt := eq_or_lt_of_le hab
  · rfl
  · exact (swap_lt hp hpq hlt hK).le

private theorem count_rearrangement {a b c d : ℕ} (hab : a ≤ b) (hdc : d ≤ c) :
    (b + c + 1) * (a + d + 1) ≤ (a + c + 1) * (b + d + 1) := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hdc
  nlinarith [Nat.zero_le (x * y)]

private theorem odd_exponent_order {k t : ℕ} (hk : 0 < k) (ht : FirstNonPower k t)
    (hsmall : ∀ j : ℕ, 0 < j → j < k → ∃ r < t, FirstNonPower j r)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hpq : p < q) :
    k.factorization q ≤ k.factorization p := by
  by_contra! hab
  let a := k.factorization p
  let b := k.factorization q
  obtain ⟨K, hK, hKp, hKq, hkfac⟩ := separate hk hp hq hpq.ne
  change k = p ^ a * q ^ b * K at hkfac
  let k' := p ^ b * q ^ a * K
  have hk' : 0 < k' := mul_pos (mul_pos (pow_pos hp.pos b) (pow_pos hq.pos a)) hK
  have hklt : k' < k := hkfac ▸ swap_lt hp.pos hpq hab hK
  obtain ⟨s, hst, hs⟩ := hsmall k' hk' hklt
  let c := s.factorization p
  let d := s.factorization q
  have hpos := hs.1.1.1
  obtain ⟨S, hS, hSp, hSq, hsfac⟩ := separate hpos hp hq hpq.ne
  change s = p ^ c * q ^ d * S at hsfac
  have hpPow (i : ℕ) : ¬ p ∣ 2 ^ i := fun h =>
    hp2.ne' ((prime_dvd_prime_iff_eq hp prime_two).mp (hp.dvd_of_dvd_pow h))
  have hqPow (i : ℕ) : ¬ q ∣ 2 ^ i := fun h =>
    (hp2.trans hpq).ne' ((prime_dvd_prime_iff_eq hq prime_two).mp (hq.dvd_of_dvd_pow h))
  have hpower (i : ℕ) : tau (k * 2 ^ i) = tau (k' * 2 ^ i) := by
    have hc₁ := tau_two_products hp hq hpq.ne hKp hKq (hpPow i) (hqPow i) a b 0 0
    have hc₂ := tau_two_products hp hq hpq.ne hKp hKq (hpPow i) (hqPow i) b a 0 0
    simp only [pow_zero, one_mul, add_zero] at hc₁ hc₂
    rw [hkfac, show k' = _ from rfl, hc₁, hc₂, mul_comm (a + 1) (b + 1)]
  have hcandidate : ∃ u : ℕ, 0 < u ∧ u ≤ s ∧ tau (k' * s) ≤ tau (k * u) := by
    by_cases hcd : c < d
    · refine ⟨p ^ d * q ^ c * S, mul_pos (mul_pos (pow_pos hp.pos d) (pow_pos hq.pos c)) hS,
        hsfac ▸ swap_le hp.pos hpq hcd.le hS, ?_⟩
      rw [show k' = _ from rfl, hsfac, hkfac,
        tau_two_products hp hq hpq.ne hKp hKq hSp hSq,
        tau_two_products hp hq hpq.ne hKp hKq hSp hSq]
      exact le_of_eq (by ac_rfl)
    · refine ⟨s, hpos, le_rfl, ?_⟩
      rw [show k' = _ from rfl, hsfac, hkfac,
        tau_two_products hp hq hpq.ne hKp hKq hSp hSq,
        tau_two_products hp hq hpq.ne hKp hKq hSp hSq]
      exact Nat.mul_le_mul_right _ (count_rearrangement hab.le (le_of_not_gt hcd))
  obtain ⟨u, hu, hus, hcounts⟩ := hcandidate
  obtain ⟨i, hi, hbound⟩ := dominated ht hu (hus.trans_lt hst)
  have his : 2 ^ i < s :=
    lt_of_le_of_ne (hi.trans hus) (fun h => hs.1.2 ⟨i, h.symm⟩)
  rw [hpower] at hbound
  exact (hs.1.1.2 (2 ^ i) (by positivity) his).not_ge (hcounts.trans hbound)

end OMA.S_oeis_a352797

theorem OMA.solution : type_of% @OMA.S_oeis_a352797.main := by
  intro k hk
  obtain ⟨hk, t, ht, hsmall⟩ := hk
  exact ⟨OMA.S_oeis_a352797.odd_of_record hk ht hsmall,
    fun _ _ hp hq hp2 hpq => OMA.S_oeis_a352797.odd_exponent_order hk ht hsmall hp hq hp2 hpq⟩
