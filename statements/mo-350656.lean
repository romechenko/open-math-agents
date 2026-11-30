import Mathlib

/-!
# Recognizing a reflection subgroup of type D inside type B

Source: https://mathoverflow.net/questions/350656

This is the explicit diagram example requested in the question.
Keep every simple generator except the one at the short-root end
of the B diagram. Replace that generator by the conjugate of its
neighbor by the short-root reflection. The resulting reflection
subgroup has the D diagram and is the kernel of the character
that records the parity of the number of short-root generators.
The final two nodes of the D diagram are both joined to their
common neighbor and have no edge between them.
-/

namespace OMA.S_mo_350656

/-- The penultimate and final vertices are the two leaves at the fork. -/
def typeD (n : ℕ) : CoxeterMatrix (Fin n) where
  M := Matrix.of fun i j : Fin n =>
    if i = j then 1
    else if (i.val < n - 1 ∧ j.val < n - 1 ∧
        (i.val + 1 = j.val ∨ j.val + 1 = i.val)) ∨
        (i.val = n - 1 ∧ j.val = n - 3) ∨ (j.val = n - 1 ∧ i.val = n - 3)
      then 3 else 2
  isSymm := by unfold Matrix.IsSymm; aesop
  diagonal := by simp
  off_diagonal := by aesop

theorem main :
    ∀ (n : ℕ), 4 ≤ n → ∀ (last next : Fin n),
      last.val = n - 1 → next.val = n - 2 →
      let B := CoxeterMatrix.B n
      let D := typeD n
      ∃ (embed : D.Group →* B.Group) (parity : B.Group →* Multiplicative (ZMod 2)),
        Function.Injective embed ∧
        embed.range = parity.ker ∧
        (∀ j : Fin n, parity (B.simple j) = Multiplicative.ofAdd (if j = last then 1 else 0)) ∧
        ∀ j : Fin n,
          embed (D.simple j) =
            if j = last then B.simple last * B.simple next * (B.simple last)⁻¹
            else B.simple j := by
  sorry

end OMA.S_mo_350656
