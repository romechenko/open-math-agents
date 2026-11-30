import Mathlib

/-!
# A first-digit obstruction to Benford's law for reversed primes

Source: https://oeis.org/A095180

A multi-digit prime can end only in 1, 3, 7, or 9. Its reversal
therefore starts with one of those digits, including when the
reversal is required to be prime as in the source. The empirical
frequency of leading digit 2 is zero in any such infinite sequence
after ignoring a finite initial segment, whereas Benford's law
assigns that digit positive frequency.
-/

namespace OMA.S_oeis_a095180

def reverseDecimal (p : ℕ) : ℕ :=
  Nat.ofDigits 10 (Nat.digits 10 p).reverse

def firstDigit (p : ℕ) : Option ℕ :=
  (Nat.digits 10 p).getLast?

noncomputable def frequency (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  (((Finset.range n).filter (fun k => firstDigit (a k) = some 2)).card : ℝ) / (n : ℝ)

theorem main :
    (∀ p : ℕ, 10 ≤ p → p.Prime →
      firstDigit (reverseDecimal p) ∈ [some 1, some 3, some 7, some 9]) ∧
    (∀ a : ℕ → ℕ,
      (∃ N : ℕ, ∀ n ≥ N, ∃ p : ℕ, 10 ≤ p ∧ p.Prime ∧
        (reverseDecimal p).Prime ∧ a n = reverseDecimal p) →
      Filter.Tendsto (frequency a) Filter.atTop (nhds 0)) := by
  sorry

end OMA.S_oeis_a095180
