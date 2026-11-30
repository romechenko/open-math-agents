import Mathlib

/-!
# Changing a splitting in second cohomology of a semidirect product

Source: https://mathoverflow.net/questions/394958

This is the setting requested for the application: the kernel is
abelian and the coefficients are trivial. The difference of the two
pullbacks is represented by the restricted cocycle on the kernel
together with the mixed term measuring conjugation of a kernel lift
by a splitting lift. The displayed coboundary comes from using the
product of those two lifts as a section.
-/

namespace OMA.S_mo_394958

def IsNormalizedCocycle {E K : Type*} [Group E] [AddCommGroup K]
    (c : E → E → K) : Prop :=
  (∀ x : E, c 1 x = 0 ∧ c x 1 = 0) ∧
    ∀ x y z : E, c x y + c (x * y) z = c y z + c x (y * z)

theorem main :
    ∀ (A G K : Type) [CommGroup A] [Group G] [AddCommGroup K]
      (action : G →* MulAut A)
      (s : G →* (A ⋊[action] G)) (φ : G → A)
      (c : (A ⋊[action] G) → (A ⋊[action] G) → K),
      (∀ g : G, (s g).right = g) →
      (∀ g h : G, φ (g * h) = φ g * action g (φ h)) →
      IsNormalizedCocycle c →
      let i : A →* (A ⋊[action] G) := SemidirectProduct.inl
      let twisted := fun g : G => i (φ g) * s g
      let change := fun g : G => c (i (φ g)) (s g)
      ∀ g h : G,
        c (twisted g) (twisted h) - c (s g) (s h) +
          (change g + change h - change (g * h)) =
        (c (s g) (i (φ h)) - c (i (action g (φ h))) (s g)) +
          c (i (φ g)) (i (action g (φ h))) := by
  sorry

end OMA.S_mo_394958
