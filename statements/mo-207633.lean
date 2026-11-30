import Mathlib

/-!
# A family of free-group equations solvable in all finite quotients

Source: https://mathoverflow.net/questions/207633

The source gives the Sabbagh-type equation with the two free
generators as constants. Their powers also give such equations
whenever both exponents are nonzero modulo the first prime.
In a finite group the two adjusted constants can be placed in
one Sylow subgroup. In the free group their abelianizations
are independent modulo that prime.
-/

namespace OMA.S_mo_207633

def commutator {G : Type*} [Group G] (u v : G) : G :=
  u * v * u⁻¹ * v⁻¹

def solvable {G : Type*} [Group G] (p q : ℕ) (a b : G) : Prop :=
  ∃ x y z t : G, commutator (x ^ p * a) (y⁻¹ * (z ^ p * b) * y) = t ^ q

theorem main :
    ∀ (p q : ℕ), p.Prime → q.Prime → p ≠ q →
      (∀ (G : Type) [Group G] [Finite G] (a b : G), solvable p q a b) ∧
      (∀ r s : ℕ, ¬ p ∣ r → ¬ p ∣ s →
        ¬ solvable p q ((FreeGroup.of (0 : Fin 2)) ^ r)
          ((FreeGroup.of (1 : Fin 2)) ^ s)) := by
  sorry

end OMA.S_mo_207633
