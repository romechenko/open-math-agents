import OMAStatements.S_mo_484411

/-!
The expected matching cost separates into a nearest-supply lower bound,
a balanced matching upper bound, a bound from a circular queue and a
finite binomial-tail estimate.
-/

namespace OMA.R_mo_484411_R1

open OMA.S_mo_484411

def H1 : Prop := ∀ m n : ℕ, m ≤ n →
  (m : ℝ) / (2 * ((n : ℝ) + 1)) ≤ expectedCost m n

def H2 : Prop := ∀ m n : ℕ, m ≤ n →
  expectedCost m n ≤ Real.sqrt ((m : ℝ) / 2)

def H3 : Prop := ∀ m n : ℕ, m ≤ n →
  expectedCost m n ≤ bridgeBound m n

def H4 : Prop := ∀ m n : ℕ, m ≤ n →
  bridgeBound m n ≤ 2 * (m : ℝ) / ((n - m : ℕ) + 1 : ℝ)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_484411.main := by
  intro nearest balanced circular tail m n hmn
  exact ⟨nearest m n hmn, le_min (balanced m n hmn) (circular m n hmn), tail m n hmn⟩

end OMA.R_mo_484411_R1
