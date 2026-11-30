import OMAStatements.S_oeis_a296362
import Mathlib

/-!
# OEIS A296362: the conjectured generating function holds

`a n = 2 * ∑ i < 11, U i (n * (10 - i))` for `n > 1`, where `U` is the necklace formula of A241926, and
`a 1 = 2`.

* Closed forms (`A296362_cf0` to `A296362_cf10`). The gcd of `i` and `n * (10 - i)` depends only on `n`
  modulo 2, 4, 3, 9, 7, so each divisor sum is explicit: `U i (n * (10 - i))` is a polynomial in `n` plus
  indicator terms. Binomial coefficients become polynomials by `Nat.cast_choose_eq_descPochhammer_div`.
* Hence (`A296362_closed`), with `M = 362880` and `m ≥ 1`,
  `M * a (m + 1) = 2 * (p m + [3 ∣ m+1] t m + [2 ∣ m+1] d m + [4 ∣ m+1] M/2 + [7 ∣ m+1] 6M/7 + [9 ∣ m+1] 2M/3)`
  with integer polynomials `p` (degree 8), `t` (degree 2), `d` (degree 1); at `m = 0` there is a correction
  because `a 1 = 2` is set by hand (the formula would give 216).
* Series (`A296362_step`): if `h x - h (x - e) = h' x` then
  `mk ([e ∣ m+1] h m) * (1 - X^e) = mk ([e ∣ m+1] h' m) + h (-1) * X^(e-1)`.
  Iterating until the difference is zero gives each piece times its own factor
  `(1-X)^9`, `(1-X^3)^3`, `(1-X^2)^2`, `1-X^4`, `1-X^7`, `1-X^9` as an explicit polynomial.
* All six factors divide the denominator, so the rest is one polynomial identity (`A296362_final`), and
  the denominator has constant coefficient 1, so it can be moved to the other side.

Credit: @minilozio
-/

open PowerSeries
open OMA.S_oeis_a296362

/-! ## Indicators and the one-step series lemma -/

noncomputable def A296362_ind (e n : ℕ) : ℚ := if e ∣ n then 1 else 0

lemma A296362_ind_add (e n : ℕ) : A296362_ind e (n + e) = A296362_ind e n := by
  unfold A296362_ind
  simp

lemma A296362_step (e : ℕ) (he : 1 ≤ e) (h h' : ℚ → ℚ) (c : ℤ)
    (hh : ∀ x, h x - h (x - e) = h' x) (hc : h (-1) = c) :
    PowerSeries.mk (fun m : ℕ => A296362_ind e (m + 1) * h m) * (1 - (PowerSeries.X : ℚ⟦X⟧) ^ e)
      = PowerSeries.mk (fun m : ℕ => A296362_ind e (m + 1) * h' m)
        + (c : ℚ⟦X⟧) * PowerSeries.X ^ (e - 1) := by
  ext m
  rw [mul_sub, mul_one, map_sub, map_add, PowerSeries.coeff_mul_X_pow',
    ← map_intCast (PowerSeries.C (R := ℚ)) c, PowerSeries.coeff_C_mul_X_pow]
  simp only [PowerSeries.coeff_mk]
  by_cases hm : e ≤ m
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [if_pos hm, if_neg (by omega), Nat.add_sub_cancel_left, ← hh]
    have h1 : A296362_ind e (e + k + 1) = A296362_ind e (k + 1) := by
      rw [show e + k + 1 = k + 1 + e from by omega, A296362_ind_add]
    rw [h1]
    push_cast
    rw [show ((e : ℚ) + k - e) = k from by ring]
    ring
  · rw [if_neg hm]
    by_cases hm1 : m = e - 1
    · rw [if_pos hm1, ← hh, ← hc]
      have h1 : A296362_ind e (m + 1) = 1 := by
        unfold A296362_ind
        rw [if_pos]
        rw [hm1, Nat.sub_add_cancel he]
      rw [h1]
      have h2 : (m : ℚ) - e = -1 := by
        rw [hm1]
        push_cast [Nat.cast_sub he]
        ring
      rw [h2]
      ring
    · rw [if_neg hm1]
      have h1 : A296362_ind e (m + 1) = 0 := by
        unfold A296362_ind
        rw [if_neg]
        intro hd
        have := Nat.le_of_dvd (by omega) hd
        omega
      rw [h1]
      ring

/-! ## Closed forms of `U` -/

lemma A296362_choose2 (m : ℕ) : (m.choose 2 : ℚ) = m * (m - 1) / 2 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_eval, Nat.factorial]

lemma A296362_choose3 (m : ℕ) : (m.choose 3 : ℚ) = m * (m - 1) * (m - 2) / 6 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_eval, Nat.factorial]

lemma A296362_choose4 (m : ℕ) : (m.choose 4 : ℚ) = m * (m - 1) * (m - 2) * (m - 3) / 24 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_eval, Nat.factorial]

lemma A296362_choose5 (m : ℕ) :
    (m.choose 5 : ℚ) = m * (m - 1) * (m - 2) * (m - 3) * (m - 4) / 120 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_eval, Nat.factorial]

lemma A296362_choose6 (m : ℕ) :
    (m.choose 6 : ℚ) = m * (m - 1) * (m - 2) * (m - 3) * (m - 4) * (m - 5) / 720 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_eval, Nat.factorial]

lemma A296362_choose7 (m : ℕ) :
    (m.choose 7 : ℚ) = m * (m - 1) * (m - 2) * (m - 3) * (m - 4) * (m - 5) * (m - 6) / 5040 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_eval, Nat.factorial]

lemma A296362_choose8 (m : ℕ) :
    (m.choose 8 : ℚ)
      = m * (m - 1) * (m - 2) * (m - 3) * (m - 4) * (m - 5) * (m - 6) * (m - 7) / 40320 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_eval, Nat.factorial]

lemma A296362_choose9 (m : ℕ) :
    (m.choose 9 : ℚ)
      = m * (m - 1) * (m - 2) * (m - 3) * (m - 4) * (m - 5) * (m - 6) * (m - 7) * (m - 8)
        / 362880 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_eval, Nat.factorial]

lemma A296362_tot2 : Nat.totient 2 = 1 := by decide
lemma A296362_tot3 : Nat.totient 3 = 2 := by decide
lemma A296362_tot4 : Nat.totient 4 = 2 := by decide
lemma A296362_tot5 : Nat.totient 5 = 4 := by decide
lemma A296362_tot6 : Nat.totient 6 = 2 := by decide
lemma A296362_tot7 : Nat.totient 7 = 6 := by decide
lemma A296362_tot8 : Nat.totient 8 = 4 := by decide
lemma A296362_tot9 : Nat.totient 9 = 6 := by decide
lemma A296362_tot10 : Nat.totient 10 = 4 := by decide

lemma A296362_gcd (i k r : ℕ) (h : k % i = r) : Nat.gcd i k = Nat.gcd r i := by
  rw [Nat.gcd_rec, h]

lemma A296362_U (i k g : ℕ) (hg : Nat.gcd i k = g) :
    U i k = (∑ d ∈ g.divisors, ((Nat.totient d : ℚ) * ((i + k) / d).choose (i / d)))
      / ((i : ℚ) + k) := by
  subst hg; rfl

lemma A296362_div1 (f : ℕ → ℚ) : ∑ d ∈ Nat.divisors 1, f d = f 1 := by
  simp
lemma A296362_div2 (f : ℕ → ℚ) : ∑ d ∈ Nat.divisors 2, f d = f 1 + f 2 := by
  rw [show Nat.divisors 2 = {1, 2} from by decide, Finset.sum_pair (by decide)]
lemma A296362_div3 (f : ℕ → ℚ) : ∑ d ∈ Nat.divisors 3, f d = f 1 + f 3 := by
  rw [show Nat.divisors 3 = {1, 3} from by decide, Finset.sum_pair (by decide)]
lemma A296362_div5 (f : ℕ → ℚ) : ∑ d ∈ Nat.divisors 5, f d = f 1 + f 5 := by
  rw [show Nat.divisors 5 = {1, 5} from by decide, Finset.sum_pair (by decide)]
lemma A296362_div7 (f : ℕ → ℚ) : ∑ d ∈ Nat.divisors 7, f d = f 1 + f 7 := by
  rw [show Nat.divisors 7 = {1, 7} from by decide, Finset.sum_pair (by decide)]
lemma A296362_div4 (f : ℕ → ℚ) : ∑ d ∈ Nat.divisors 4, f d = f 1 + (f 2 + f 4) := by
  rw [show Nat.divisors 4 = {1, 2, 4} from by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
lemma A296362_div9 (f : ℕ → ℚ) : ∑ d ∈ Nat.divisors 9, f d = f 1 + (f 3 + f 9) := by
  rw [show Nat.divisors 9 = {1, 3, 9} from by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
lemma A296362_div6 (f : ℕ → ℚ) : ∑ d ∈ Nat.divisors 6, f d = f 1 + (f 2 + (f 3 + f 6)) := by
  rw [show Nat.divisors 6 = {1, 2, 3, 6} from by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
lemma A296362_div8 (f : ℕ → ℚ) : ∑ d ∈ Nat.divisors 8, f d = f 1 + (f 2 + (f 4 + f 8)) := by
  rw [show Nat.divisors 8 = {1, 2, 4, 8} from by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
lemma A296362_div10 (f : ℕ → ℚ) : ∑ d ∈ Nat.divisors 10, f d = f 1 + (f 2 + (f 5 + f 10)) := by
  rw [show Nat.divisors 10 = {1, 2, 5, 10} from by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]

lemma A296362_cf9 (n : ℕ) :
    U 9 n = ((n : ℚ) + 8) * (n + 7) * (n + 6) * (n + 5) * (n + 4) * (n + 3) * (n + 2) * (n + 1)
        / 362880
      + A296362_ind 3 n * (((n : ℚ) / 3 + 2) * ((n : ℚ) / 3 + 1) / 9)
      + A296362_ind 9 n * (2 / 3) := by
  have hd : (9 : ℚ) + n ≠ 0 := by positivity
  by_cases h3 : 3 ∣ n
  · have i3 : A296362_ind 3 n = 1 := if_pos h3
    by_cases h9 : 9 ∣ n
    · have i9 : A296362_ind 9 n = 1 := if_pos h9
      obtain ⟨s, hs⟩ := h9
      have hg : Nat.gcd 9 n = 9 := (A296362_gcd 9 n 0 (by omega)).trans (by decide)
      have e1 : (9 + n) / 3 = 3 + 3 * s := by omega
      have e2 : (9 + n) / 9 = 1 + s := by omega
      have hc : (n : ℚ) = 9 * s := by exact_mod_cast hs
      rw [A296362_U 9 n 9 hg, A296362_div9, i3, i9]
      simp only [Nat.div_one, Nat.reduceDiv, e1, e2, Nat.totient_one, A296362_tot3, A296362_tot9,
        A296362_choose9, A296362_choose3, Nat.choose_one_right]
      push_cast
      rw [hc]
      field_simp
      ring
    · have i9 : A296362_ind 9 n = 0 := if_neg h9
      obtain ⟨s, hs⟩ := h3
      have hg : Nat.gcd 9 n = 3 := by
        have : n % 9 = 3 ∨ n % 9 = 6 := by omega
        rcases this with h | h <;> exact (A296362_gcd 9 n _ h).trans (by decide)
      have e1 : (9 + n) / 3 = 3 + s := by omega
      have hc : (n : ℚ) = 3 * s := by exact_mod_cast hs
      rw [A296362_U 9 n 3 hg, A296362_div3, i3, i9]
      simp only [Nat.div_one, Nat.reduceDiv, e1, Nat.totient_one, A296362_tot3,
        A296362_choose9, A296362_choose3]
      push_cast
      rw [hc]
      field_simp
      ring
  · have i3 : A296362_ind 3 n = 0 := if_neg h3
    have i9 : A296362_ind 9 n = 0 := if_neg (by omega)
    have hg : Nat.gcd 9 n = 1 := by
      have : n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
      rcases this with h | h | h | h | h | h <;> exact (A296362_gcd 9 n _ h).trans (by decide)
    rw [A296362_U 9 n 1 hg, A296362_div1, i3, i9]
    simp only [Nat.div_one, Nat.totient_one, A296362_choose9]
    push_cast
    field_simp
    ring

lemma A296362_cf8 (n : ℕ) :
    U 8 (n * 2) = (2 * (n : ℚ) + 7) * (2 * n + 6) * (2 * n + 5) * (2 * n + 4) * (2 * n + 3)
        * (2 * n + 2) * (2 * n + 1) / 40320
      + ((n : ℚ) + 3) * (n + 2) * (n + 1) / 48
      + A296362_ind 2 n * (((n : ℚ) / 2 + 1) / 4)
      + A296362_ind 4 n * (1 / 2) := by
  have hd : (8 : ℚ) + (n : ℚ) * 2 ≠ 0 := by positivity
  by_cases h2 : 2 ∣ n
  · have i2 : A296362_ind 2 n = 1 := if_pos h2
    by_cases h4 : 4 ∣ n
    · have i4 : A296362_ind 4 n = 1 := if_pos h4
      obtain ⟨s, hs⟩ := h4
      have hg : Nat.gcd 8 (n * 2) = 8 := (A296362_gcd 8 (n * 2) 0 (by omega)).trans (by decide)
      have e1 : (8 + n * 2) / 2 = 4 + 4 * s := by omega
      have e2 : (8 + n * 2) / 4 = 2 + 2 * s := by omega
      have e3 : (8 + n * 2) / 8 = 1 + s := by omega
      have hc : (n : ℚ) = 4 * s := by exact_mod_cast hs
      rw [A296362_U 8 (n * 2) 8 hg, A296362_div8, i2, i4]
      simp only [Nat.div_one, Nat.reduceDiv, e1, e2, e3, Nat.totient_one, A296362_tot2,
        A296362_tot4, A296362_tot8, A296362_choose8, A296362_choose4, A296362_choose2,
        Nat.choose_one_right]
      push_cast
      rw [hc]
      field_simp
      ring
    · have i4 : A296362_ind 4 n = 0 := if_neg h4
      obtain ⟨s, hs⟩ := h2
      have hg : Nat.gcd 8 (n * 2) = 4 := (A296362_gcd 8 (n * 2) 4 (by omega)).trans (by decide)
      have e1 : (8 + n * 2) / 2 = 4 + 2 * s := by omega
      have e2 : (8 + n * 2) / 4 = 2 + s := by omega
      have hc : (n : ℚ) = 2 * s := by exact_mod_cast hs
      rw [A296362_U 8 (n * 2) 4 hg, A296362_div4, i2, i4]
      simp only [Nat.div_one, Nat.reduceDiv, e1, e2, Nat.totient_one, A296362_tot2,
        A296362_tot4, A296362_choose8, A296362_choose4, A296362_choose2]
      push_cast
      rw [hc]
      field_simp
      ring
  · have i2 : A296362_ind 2 n = 0 := if_neg h2
    have i4 : A296362_ind 4 n = 0 := if_neg (by omega)
    have hg : Nat.gcd 8 (n * 2) = 2 := by
      have : n * 2 % 8 = 2 ∨ n * 2 % 8 = 6 := by omega
      rcases this with h | h <;> exact (A296362_gcd 8 (n * 2) _ h).trans (by decide)
    have e1 : (8 + n * 2) / 2 = 4 + n := by omega
    rw [A296362_U 8 (n * 2) 2 hg, A296362_div2, i2, i4]
    simp only [Nat.div_one, Nat.reduceDiv, e1, Nat.totient_one, A296362_tot2,
      A296362_choose8, A296362_choose4]
    push_cast
    field_simp
    ring

lemma A296362_cf7 (n : ℕ) :
    U 7 (n * 3) = (3 * (n : ℚ) + 6) * (3 * n + 5) * (3 * n + 4) * (3 * n + 3) * (3 * n + 2)
        * (3 * n + 1) / 5040
      + A296362_ind 7 n * (6 / 7) := by
  have hd : (7 : ℚ) + (n : ℚ) * 3 ≠ 0 := by positivity
  by_cases h7 : 7 ∣ n
  · have i7 : A296362_ind 7 n = 1 := if_pos h7
    obtain ⟨s, hs⟩ := h7
    have hg : Nat.gcd 7 (n * 3) = 7 := (A296362_gcd 7 (n * 3) 0 (by omega)).trans (by decide)
    have e1 : (7 + n * 3) / 7 = 1 + 3 * s := by omega
    have hc : (n : ℚ) = 7 * s := by exact_mod_cast hs
    rw [A296362_U 7 (n * 3) 7 hg, A296362_div7, i7]
    simp only [Nat.div_one, Nat.reduceDiv, e1, Nat.totient_one, A296362_tot7,
      A296362_choose7, Nat.choose_one_right]
    push_cast
    rw [hc]
    field_simp
    ring
  · have i7 : A296362_ind 7 n = 0 := if_neg h7
    have hg : Nat.gcd 7 (n * 3) = 1 := by
      have : n * 3 % 7 = 1 ∨ n * 3 % 7 = 2 ∨ n * 3 % 7 = 3 ∨ n * 3 % 7 = 4 ∨ n * 3 % 7 = 5
          ∨ n * 3 % 7 = 6 := by omega
      rcases this with h | h | h | h | h | h <;>
        exact (A296362_gcd 7 (n * 3) _ h).trans (by decide)
    rw [A296362_U 7 (n * 3) 1 hg, A296362_div1, i7]
    simp only [Nat.div_one, Nat.totient_one, A296362_choose7]
    push_cast
    field_simp
    ring

lemma A296362_cf6 (n : ℕ) :
    U 6 (n * 4) = (4 * (n : ℚ) + 5) * (4 * n + 4) * (4 * n + 3) * (4 * n + 2) * (4 * n + 1) / 720
      + (2 * (n : ℚ) + 2) * (2 * n + 1) / 12
      + A296362_ind 3 n * ((4 * (n : ℚ) / 3 + 1) / 3 + 1 / 3) := by
  have hd : (6 : ℚ) + (n : ℚ) * 4 ≠ 0 := by positivity
  by_cases h3 : 3 ∣ n
  · have i3 : A296362_ind 3 n = 1 := if_pos h3
    obtain ⟨s, hs⟩ := h3
    have hg : Nat.gcd 6 (n * 4) = 6 := (A296362_gcd 6 (n * 4) 0 (by omega)).trans (by decide)
    have e1 : (6 + n * 4) / 2 = 3 + 6 * s := by omega
    have e2 : (6 + n * 4) / 3 = 2 + 4 * s := by omega
    have e3 : (6 + n * 4) / 6 = 1 + 2 * s := by omega
    have hc : (n : ℚ) = 3 * s := by exact_mod_cast hs
    rw [A296362_U 6 (n * 4) 6 hg, A296362_div6, i3]
    simp only [Nat.div_one, Nat.reduceDiv, e1, e2, e3, Nat.totient_one, A296362_tot2,
      A296362_tot3, A296362_tot6, A296362_choose6, A296362_choose3, A296362_choose2,
      Nat.choose_one_right]
    push_cast
    rw [hc]
    field_simp
    ring
  · have i3 : A296362_ind 3 n = 0 := if_neg h3
    have hg : Nat.gcd 6 (n * 4) = 2 := by
      have : n * 4 % 6 = 2 ∨ n * 4 % 6 = 4 := by omega
      rcases this with h | h <;> exact (A296362_gcd 6 (n * 4) _ h).trans (by decide)
    have e1 : (6 + n * 4) / 2 = 3 + 2 * n := by omega
    rw [A296362_U 6 (n * 4) 2 hg, A296362_div2, i3]
    simp only [Nat.div_one, Nat.reduceDiv, e1, Nat.totient_one, A296362_tot2,
      A296362_choose6, A296362_choose3]
    push_cast
    field_simp
    ring

lemma A296362_cf5 (n : ℕ) :
    U 5 (n * 5) = (5 * (n : ℚ) + 4) * (5 * n + 3) * (5 * n + 2) * (5 * n + 1) / 120 + 4 / 5 := by
  have hd : (5 : ℚ) + (n : ℚ) * 5 ≠ 0 := by positivity
  have hg : Nat.gcd 5 (n * 5) = 5 := (A296362_gcd 5 (n * 5) 0 (by omega)).trans (by decide)
  have e1 : (5 + n * 5) / 5 = 1 + n := by omega
  rw [A296362_U 5 (n * 5) 5 hg, A296362_div5]
  simp only [Nat.div_one, Nat.reduceDiv, e1, Nat.totient_one, A296362_tot5,
    A296362_choose5, Nat.choose_one_right]
  push_cast
  field_simp
  ring

lemma A296362_cf4 (n : ℕ) :
    U 4 (n * 6) = (6 * (n : ℚ) + 3) * (6 * n + 2) * (6 * n + 1) / 24 + (3 * (n : ℚ) + 1) / 4
      + A296362_ind 2 n * (1 / 2) := by
  have hd : (4 : ℚ) + (n : ℚ) * 6 ≠ 0 := by positivity
  by_cases h2 : 2 ∣ n
  · have i2 : A296362_ind 2 n = 1 := if_pos h2
    obtain ⟨s, hs⟩ := h2
    have hg : Nat.gcd 4 (n * 6) = 4 := (A296362_gcd 4 (n * 6) 0 (by omega)).trans (by decide)
    have e1 : (4 + n * 6) / 2 = 2 + 6 * s := by omega
    have e2 : (4 + n * 6) / 4 = 1 + 3 * s := by omega
    have hc : (n : ℚ) = 2 * s := by exact_mod_cast hs
    rw [A296362_U 4 (n * 6) 4 hg, A296362_div4, i2]
    simp only [Nat.div_one, Nat.reduceDiv, e1, e2, Nat.totient_one, A296362_tot2,
      A296362_tot4, A296362_choose4, A296362_choose2, Nat.choose_one_right]
    push_cast
    rw [hc]
    field_simp
    ring
  · have i2 : A296362_ind 2 n = 0 := if_neg h2
    have hg : Nat.gcd 4 (n * 6) = 2 := (A296362_gcd 4 (n * 6) 2 (by omega)).trans (by decide)
    have e1 : (4 + n * 6) / 2 = 2 + 3 * n := by omega
    rw [A296362_U 4 (n * 6) 2 hg, A296362_div2, i2]
    simp only [Nat.div_one, Nat.reduceDiv, e1, Nat.totient_one, A296362_tot2,
      A296362_choose4, A296362_choose2]
    push_cast
    field_simp
    ring

lemma A296362_cf3 (n : ℕ) :
    U 3 (n * 7) = (7 * (n : ℚ) + 2) * (7 * n + 1) / 6 + A296362_ind 3 n * (2 / 3) := by
  have hd : (3 : ℚ) + (n : ℚ) * 7 ≠ 0 := by positivity
  by_cases h3 : 3 ∣ n
  · have i3 : A296362_ind 3 n = 1 := if_pos h3
    obtain ⟨s, hs⟩ := h3
    have hg : Nat.gcd 3 (n * 7) = 3 := (A296362_gcd 3 (n * 7) 0 (by omega)).trans (by decide)
    have e1 : (3 + n * 7) / 3 = 1 + 7 * s := by omega
    have hc : (n : ℚ) = 3 * s := by exact_mod_cast hs
    rw [A296362_U 3 (n * 7) 3 hg, A296362_div3, i3]
    simp only [Nat.div_one, Nat.reduceDiv, e1, Nat.totient_one, A296362_tot3,
      A296362_choose3, Nat.choose_one_right]
    push_cast
    rw [hc]
    field_simp
    ring
  · have i3 : A296362_ind 3 n = 0 := if_neg h3
    have hg : Nat.gcd 3 (n * 7) = 1 := by
      have : n * 7 % 3 = 1 ∨ n * 7 % 3 = 2 := by omega
      rcases this with h | h <;> exact (A296362_gcd 3 (n * 7) _ h).trans (by decide)
    rw [A296362_U 3 (n * 7) 1 hg, A296362_div1, i3]
    simp only [Nat.div_one, Nat.totient_one, A296362_choose3]
    push_cast
    field_simp
    ring

lemma A296362_cf2 (n : ℕ) : U 2 (n * 8) = 4 * (n : ℚ) + 1 := by
  have hd : (2 : ℚ) + (n : ℚ) * 8 ≠ 0 := by positivity
  have hg : Nat.gcd 2 (n * 8) = 2 := (A296362_gcd 2 (n * 8) 0 (by omega)).trans (by decide)
  have e1 : (2 + n * 8) / 2 = 1 + 4 * n := by omega
  rw [A296362_U 2 (n * 8) 2 hg, A296362_div2]
  simp only [Nat.div_one, Nat.reduceDiv, e1, Nat.totient_one, A296362_tot2,
    A296362_choose2, Nat.choose_one_right]
  push_cast
  field_simp
  ring

lemma A296362_cf1 (n : ℕ) : U 1 (n * 9) = 1 := by
  have hd : (1 : ℚ) + (n : ℚ) * 9 ≠ 0 := by positivity
  rw [A296362_U 1 (n * 9) 1 (Nat.gcd_one_left _), A296362_div1]
  simp only [Nat.div_one, Nat.totient_one, Nat.choose_one_right]
  push_cast
  field_simp

lemma A296362_cf10 : U 10 0 = 1 := by
  rw [A296362_U 10 0 10 (Nat.gcd_zero_right _), A296362_div10]
  simp only [Nat.add_zero, Nat.div_one, Nat.reduceDiv, Nat.totient_one, A296362_tot2,
    A296362_tot5, A296362_tot10, Nat.choose_self]
  norm_num

lemma A296362_cf0 (n : ℕ) (hn : 1 ≤ n) : U 0 (n * 10) = 1 := by
  have hd : ((n * 10 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [A296362_U 0 (n * 10) (n * 10) (Nat.gcd_zero_left _)]
  simp only [Nat.zero_div, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero, zero_add]
  rw [← Nat.cast_sum, Nat.sum_totient]
  exact div_self hd

lemma A296362_sum (n : ℕ) :
    ∑ i ∈ Finset.range 11, U i (n * (10 - i))
      = U 0 (n * 10) + U 1 (n * 9) + U 2 (n * 8) + U 3 (n * 7) + U 4 (n * 6) + U 5 (n * 5)
        + U 6 (n * 4) + U 7 (n * 3) + U 8 (n * 2) + U 9 n + U 10 0 := by
  simp [Finset.sum_range_succ]

/-! ## The pieces of the sequence and their series -/

noncomputable def A296362_z (x : ℚ) : ℚ := 0 * x

lemma A296362_zero (e : ℕ) :
    PowerSeries.mk (fun m : ℕ => A296362_ind e (m + 1) * A296362_z m) = (0 : ℚ⟦X⟧) := by
  ext m
  simp [A296362_z]

noncomputable def A296362_p0 (x : ℚ) : ℚ :=
  39191040 + 92555280 * x + 89609724 * x ^ 2 + 43614044 * x ^ 3 + 11133649 * x ^ 4 + 1420760 * x ^ 5
    + 77506 * x ^ 6 + 1196 * x ^ 7 + x ^ 8

noncomputable def A296362_p1 (x : ℚ) : ℚ :=
  36770400 + 86264784 * x + 77110336 * x ^ 2 + 31835312 * x ^ 3 + 5983000 * x ^ 4 + 439976 * x ^ 5
    + 8344 * x ^ 6 + 8 * x ^ 7

noncomputable def A296362_p2 (x : ℚ) : ℚ :=
  35438400 + 80496864 * x + 63882704 * x ^ 2 + 19698840 * x ^ 3 + 2075000 * x ^ 4 + 49896 * x ^ 5
    + 56 * x ^ 6

noncomputable def A296362_p3 (x : ℚ) : ℚ :=
  34287840 + 76719744 * x + 47144640 * x ^ 2 + 7802160 * x ^ 3 + 248640 * x ^ 4 + 336 * x ^ 5

noncomputable def A296362_p4 (x : ℚ) : ℚ :=
  37128960 + 71875680 * x + 21918000 * x ^ 2 + 991200 * x ^ 3 + 1680 * x ^ 4

noncomputable def A296362_p5 (x : ℚ) : ℚ :=
  50947200 + 40869120 * x + 2963520 * x ^ 2 + 6720 * x ^ 3

noncomputable def A296362_p6 (x : ℚ) : ℚ :=
  37912320 + 5906880 * x + 20160 * x ^ 2

noncomputable def A296362_p7 (x : ℚ) : ℚ :=
  5886720 + 40320 * x

noncomputable def A296362_p8 (_ : ℚ) : ℚ :=
  40320

lemma A296362_piece_p :
    PowerSeries.mk (fun m : ℕ => A296362_ind 1 (m + 1) * A296362_p0 m) * (1 - (X : ℚ⟦X⟧)) ^ 9
      = 2420640 * (1 - (X : ℚ⟦X⟧)) ^ 8 + 1332000 * (1 - (X : ℚ⟦X⟧)) ^ 7 + 1150560 * (1 - (X : ℚ⟦X⟧)) ^ 6
        + (-2841120) * (1 - (X : ℚ⟦X⟧)) ^ 5 + (-13818240) * (1 - (X : ℚ⟦X⟧)) ^ 4
        + 13034880 * (1 - (X : ℚ⟦X⟧)) ^ 3 + 32025600 * (1 - (X : ℚ⟦X⟧)) ^ 2 + 5846400 * (1 - (X : ℚ⟦X⟧))
        + 40320 := by
  have s0 := A296362_step 1 (by norm_num) A296362_p0 A296362_p1 2420640
    (by intro x; unfold A296362_p0 A296362_p1; push_cast; ring) (by norm_num [A296362_p0])
  have s1 := A296362_step 1 (by norm_num) A296362_p1 A296362_p2 1332000
    (by intro x; unfold A296362_p1 A296362_p2; push_cast; ring) (by norm_num [A296362_p1])
  have s2 := A296362_step 1 (by norm_num) A296362_p2 A296362_p3 1150560
    (by intro x; unfold A296362_p2 A296362_p3; push_cast; ring) (by norm_num [A296362_p2])
  have s3 := A296362_step 1 (by norm_num) A296362_p3 A296362_p4 (-2841120)
    (by intro x; unfold A296362_p3 A296362_p4; push_cast; ring) (by norm_num [A296362_p3])
  have s4 := A296362_step 1 (by norm_num) A296362_p4 A296362_p5 (-13818240)
    (by intro x; unfold A296362_p4 A296362_p5; push_cast; ring) (by norm_num [A296362_p4])
  have s5 := A296362_step 1 (by norm_num) A296362_p5 A296362_p6 13034880
    (by intro x; unfold A296362_p5 A296362_p6; push_cast; ring) (by norm_num [A296362_p5])
  have s6 := A296362_step 1 (by norm_num) A296362_p6 A296362_p7 32025600
    (by intro x; unfold A296362_p6 A296362_p7; push_cast; ring) (by norm_num [A296362_p6])
  have s7 := A296362_step 1 (by norm_num) A296362_p7 A296362_p8 5846400
    (by intro x; unfold A296362_p7 A296362_p8; push_cast; ring) (by norm_num [A296362_p7])
  have s8 := A296362_step 1 (by norm_num) A296362_p8 A296362_z 40320
    (by intro x; unfold A296362_p8 A296362_z; ring) (by norm_num [A296362_p8])
  have s9 := A296362_zero 1
  simp only [pow_one, Nat.sub_self, pow_zero, mul_one, Int.cast_ofNat, Int.cast_neg] at s0 s1 s2 s3 s4 s5 s6 s7 s8
  linear_combination (1 - (X : ℚ⟦X⟧)) ^ 8 * s0 + (1 - (X : ℚ⟦X⟧)) ^ 7 * s1 + (1 - (X : ℚ⟦X⟧)) ^ 6 * s2
      + (1 - (X : ℚ⟦X⟧)) ^ 5 * s3 + (1 - (X : ℚ⟦X⟧)) ^ 4 * s4 + (1 - (X : ℚ⟦X⟧)) ^ 3 * s5
      + (1 - (X : ℚ⟦X⟧)) ^ 2 * s6 + (1 - (X : ℚ⟦X⟧)) * s7 + s8 + s9

noncomputable def A296362_t0 (x : ℚ) : ℚ :=
  770560 + 210560 * x + 4480 * x ^ 2

noncomputable def A296362_t1 (x : ℚ) : ℚ :=
  591360 + 26880 * x

noncomputable def A296362_t2 (_ : ℚ) : ℚ :=
  80640

lemma A296362_piece_t :
    PowerSeries.mk (fun m : ℕ => A296362_ind 3 (m + 1) * A296362_t0 m) * (1 - (X : ℚ⟦X⟧) ^ 3) ^ 3
      = 564480 * X ^ 2 * (1 - (X : ℚ⟦X⟧) ^ 3) ^ 2 + 564480 * X ^ 2 * (1 - (X : ℚ⟦X⟧) ^ 3) + 80640 * X ^ 2 := by
  have s0 := A296362_step 3 (by norm_num) A296362_t0 A296362_t1 564480
    (by intro x; unfold A296362_t0 A296362_t1; push_cast; ring) (by norm_num [A296362_t0])
  have s1 := A296362_step 3 (by norm_num) A296362_t1 A296362_t2 564480
    (by intro x; unfold A296362_t1 A296362_t2; push_cast; ring) (by norm_num [A296362_t1])
  have s2 := A296362_step 3 (by norm_num) A296362_t2 A296362_z 80640
    (by intro x; unfold A296362_t2 A296362_z; ring) (by norm_num [A296362_t2])
  have s3 := A296362_zero 3
  simp only [Nat.reduceSub, Int.cast_ofNat] at s0 s1 s2
  linear_combination (1 - (X : ℚ⟦X⟧) ^ 3) ^ 2 * s0 + (1 - (X : ℚ⟦X⟧) ^ 3) * s1 + s2 + s3

noncomputable def A296362_d0 (x : ℚ) : ℚ :=
  317520 + 45360 * x

noncomputable def A296362_d1 (_ : ℚ) : ℚ :=
  90720

lemma A296362_piece_d :
    PowerSeries.mk (fun m : ℕ => A296362_ind 2 (m + 1) * A296362_d0 m) * (1 - (X : ℚ⟦X⟧) ^ 2) ^ 2
      = 272160 * X * (1 - (X : ℚ⟦X⟧) ^ 2) + 90720 * X := by
  have s0 := A296362_step 2 (by norm_num) A296362_d0 A296362_d1 272160
    (by intro x; unfold A296362_d0 A296362_d1; push_cast; ring) (by norm_num [A296362_d0])
  have s1 := A296362_step 2 (by norm_num) A296362_d1 A296362_z 90720
    (by intro x; unfold A296362_d1 A296362_z; ring) (by norm_num [A296362_d1])
  have s2 := A296362_zero 2
  simp only [Nat.reduceSub, pow_one, Int.cast_ofNat] at s0 s1
  linear_combination (1 - (X : ℚ⟦X⟧) ^ 2) * s0 + s1 + s2

noncomputable def A296362_q0 (_ : ℚ) : ℚ :=
  181440

lemma A296362_piece_q :
    PowerSeries.mk (fun m : ℕ => A296362_ind 4 (m + 1) * A296362_q0 m) * (1 - (X : ℚ⟦X⟧) ^ 4)
      = 181440 * X ^ 3 := by
  have s0 := A296362_step 4 (by norm_num) A296362_q0 A296362_z 181440
    (by intro x; unfold A296362_q0 A296362_z; ring) (by norm_num [A296362_q0])
  have s1 := A296362_zero 4
  simp only [Nat.reduceSub, Int.cast_ofNat] at s0
  linear_combination s0 + s1

noncomputable def A296362_s0 (_ : ℚ) : ℚ :=
  311040

lemma A296362_piece_s :
    PowerSeries.mk (fun m : ℕ => A296362_ind 7 (m + 1) * A296362_s0 m) * (1 - (X : ℚ⟦X⟧) ^ 7)
      = 311040 * X ^ 6 := by
  have s0 := A296362_step 7 (by norm_num) A296362_s0 A296362_z 311040
    (by intro x; unfold A296362_s0 A296362_z; ring) (by norm_num [A296362_s0])
  have s1 := A296362_zero 7
  simp only [Nat.reduceSub, Int.cast_ofNat] at s0
  linear_combination s0 + s1

noncomputable def A296362_n0 (_ : ℚ) : ℚ :=
  241920

lemma A296362_piece_n :
    PowerSeries.mk (fun m : ℕ => A296362_ind 9 (m + 1) * A296362_n0 m) * (1 - (X : ℚ⟦X⟧) ^ 9)
      = 241920 * X ^ 8 := by
  have s0 := A296362_step 9 (by norm_num) A296362_n0 A296362_z 241920
    (by intro x; unfold A296362_n0 A296362_z; ring) (by norm_num [A296362_n0])
  have s1 := A296362_zero 9
  simp only [Nat.reduceSub, Int.cast_ofNat] at s0
  linear_combination s0 + s1

/-! ## Assembly -/

lemma A296362_ind_one (n : ℕ) : A296362_ind 1 n = 1 := by
  simp [A296362_ind]

lemma A296362_closed (m : ℕ) :
    362880 * a (m + 1)
      = 2 * (A296362_ind 1 (m + 1) * A296362_p0 m + A296362_ind 3 (m + 1) * A296362_t0 m
          + A296362_ind 2 (m + 1) * A296362_d0 m + A296362_ind 4 (m + 1) * A296362_q0 m
          + A296362_ind 7 (m + 1) * A296362_s0 m + A296362_ind 9 (m + 1) * A296362_n0 m)
        + (if m = 0 then -77656320 else 0) := by
  rw [A296362_ind_one]
  unfold A296362_p0 A296362_t0 A296362_d0 A296362_q0 A296362_s0 A296362_n0
  by_cases hm : m = 0
  · subst hm
    rw [if_pos rfl]
    have i3 : A296362_ind 3 (0 + 1) = 0 := if_neg (by decide)
    have i2 : A296362_ind 2 (0 + 1) = 0 := if_neg (by decide)
    have i4 : A296362_ind 4 (0 + 1) = 0 := if_neg (by decide)
    have i7 : A296362_ind 7 (0 + 1) = 0 := if_neg (by decide)
    have i9 : A296362_ind 9 (0 + 1) = 0 := if_neg (by decide)
    have ha : a (0 + 1) = 2 := if_pos rfl
    rw [i3, i2, i4, i7, i9, ha]
    norm_num
  · rw [if_neg hm]
    have ha : a (m + 1) = 2 * ∑ i ∈ Finset.range 11, U i ((m + 1) * (10 - i)) :=
      if_neg (by omega)
    rw [ha, A296362_sum, A296362_cf0 _ (by omega), A296362_cf1, A296362_cf2, A296362_cf3,
      A296362_cf4, A296362_cf5, A296362_cf6, A296362_cf7, A296362_cf8, A296362_cf9, A296362_cf10]
    push_cast
    ring

lemma A296362_mk :
    PowerSeries.C (362880 : ℚ) * PowerSeries.mk (fun m => a (m + 1))
      = PowerSeries.C (2 : ℚ) * (PowerSeries.mk (fun m : ℕ => A296362_ind 1 (m + 1) * A296362_p0 m)
          + PowerSeries.mk (fun m : ℕ => A296362_ind 3 (m + 1) * A296362_t0 m)
          + PowerSeries.mk (fun m : ℕ => A296362_ind 2 (m + 1) * A296362_d0 m)
          + PowerSeries.mk (fun m : ℕ => A296362_ind 4 (m + 1) * A296362_q0 m)
          + PowerSeries.mk (fun m : ℕ => A296362_ind 7 (m + 1) * A296362_s0 m)
          + PowerSeries.mk (fun m : ℕ => A296362_ind 9 (m + 1) * A296362_n0 m))
        + PowerSeries.C (-77656320 : ℚ) := by
  ext m
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_C]
  exact A296362_closed m

lemma A296362_final (x F Gp Gt Gd Gq Gs Gn : ℚ⟦X⟧)
    (hmk : 362880 * F = 2 * (Gp + Gt + Gd + Gq + Gs + Gn) + (-77656320))
    (hp : Gp * (1 - x) ^ 9
      = 2420640 * (1 - x) ^ 8 + 1332000 * (1 - x) ^ 7 + 1150560 * (1 - x) ^ 6
        + (-2841120) * (1 - x) ^ 5 + (-13818240) * (1 - x) ^ 4 + 13034880 * (1 - x) ^ 3
        + 32025600 * (1 - x) ^ 2 + 5846400 * (1 - x) + 40320)
    (ht : Gt * (1 - x ^ 3) ^ 3
      = 564480 * x ^ 2 * (1 - x ^ 3) ^ 2 + 564480 * x ^ 2 * (1 - x ^ 3) + 80640 * x ^ 2)
    (hd : Gd * (1 - x ^ 2) ^ 2 = 272160 * x * (1 - x ^ 2) + 90720 * x)
    (hq : Gq * (1 - x ^ 4) = 181440 * x ^ 3)
    (hs : Gs * (1 - x ^ 7) = 311040 * x ^ 6)
    (hn : Gn * (1 - x ^ 9) = 241920 * x ^ 8) :
    362880 * (F * ((1 - x) ^ 9 * (1 + x) ^ 2 * (1 + x ^ 2) * (1 + x + x ^ 2) ^ 3
        * (1 + x ^ 3 + x ^ 6) * (1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6)))
      = 362880 * (2 * (1 + 763 * x + 905 * x ^ 2 + 1871 * x ^ 3 + 2142 * x ^ 4 + 2318 * x ^ 5
        + 2333 * x ^ 6 + 1022 * x ^ 7 + 602 * x ^ 8 - 348 * x ^ 9 - 1422 * x ^ 10
        - 1599 * x ^ 11 - 2949 * x ^ 12 - 3041 * x ^ 13 - 2413 * x ^ 14 - 2329 * x ^ 15
        - 316 * x ^ 16 - 538 * x ^ 17 + 175 * x ^ 18 + 703 * x ^ 19 + 562 * x ^ 20
        + 1446 * x ^ 21 + 852 * x ^ 22 + 147 * x ^ 23 + 48 * x ^ 24 - 646 * x ^ 25
        - 6 * x ^ 26 + 224 * x ^ 27 + 16 * x ^ 28 + 184 * x ^ 29 - 310 * x ^ 30
        + 107 * x ^ 31)) := by
  linear_combination
    ((1 - x) ^ 9 * (1 + x) ^ 2 * (1 + x ^ 2) * (1 + x + x ^ 2) ^ 3
        * (1 + x ^ 3 + x ^ 6) * (1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6)) * hmk
    + 2 * ((1 + x) ^ 2 * (1 + x ^ 2) * (1 + x + x ^ 2) ^ 3 * (1 + x ^ 3 + x ^ 6)
        * (1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6)) * hp
    + 2 * ((1 - x) ^ 6 * (1 + x) ^ 2 * (1 + x ^ 2) * (1 + x ^ 3 + x ^ 6)
        * (1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6)) * ht
    + 2 * ((1 - x) ^ 7 * (1 + x ^ 2) * (1 + x + x ^ 2) ^ 3 * (1 + x ^ 3 + x ^ 6)
        * (1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6)) * hd
    + 2 * ((1 - x) ^ 8 * (1 + x) * (1 + x + x ^ 2) ^ 3 * (1 + x ^ 3 + x ^ 6)
        * (1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6)) * hq
    + 2 * ((1 - x) ^ 8 * (1 + x) ^ 2 * (1 + x ^ 2) * (1 + x + x ^ 2) ^ 3
        * (1 + x ^ 3 + x ^ 6)) * hs
    + 2 * ((1 - x) ^ 8 * (1 + x) ^ 2 * (1 + x ^ 2) * (1 + x + x ^ 2) ^ 2
        * (1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6)) * hn

theorem OMA.solution : type_of% @OMA.S_oeis_a296362.main := by
  have hmk := A296362_mk
  have h2 : PowerSeries.C (2 : ℚ) = (2 : ℚ⟦X⟧) := map_ofNat _ 2
  have hM : PowerSeries.C (362880 : ℚ) = (362880 : ℚ⟦X⟧) := map_ofNat _ 362880
  have hδ : PowerSeries.C (-77656320 : ℚ) = (-77656320 : ℚ⟦X⟧) := by
    rw [map_neg, map_ofNat]
  rw [h2, hM, hδ] at hmk
  have key := A296362_final X _ _ _ _ _ _ _ hmk A296362_piece_p A296362_piece_t A296362_piece_d
    A296362_piece_q A296362_piece_s A296362_piece_n
  have hne : (362880 : ℚ⟦X⟧) ≠ 0 := by
    rw [← hM]
    intro h
    have h0 := congrArg (PowerSeries.coeff 0) h
    rw [PowerSeries.coeff_zero_C, map_zero] at h0
    norm_num at h0
  have key2 := mul_left_cancel₀ hne key
  refine (PowerSeries.eq_mul_inv_iff_mul_eq ?_).2 ?_
  · simp
  · linear_combination X * key2
