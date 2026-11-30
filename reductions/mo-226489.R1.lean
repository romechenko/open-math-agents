import OMAStatements.S_mo_226489

namespace OMA.R_mo_226489_R1

open OMA.S_mo_226489

/-- The row with one complete binary block has not returned at the midpoint. -/
def H1 : Prop :=
  ∀ (op : ℕ → ℕ → ℕ → ℕ), IsLaverFamily op →
    ∀ r d : ℕ, 0 < d → 2^r ∣ d →
      op (2^r+d) (2^d-1) (2^(2^r-1)) ≠ 2^(2^r+d)

/-- A full upper block guarantees the midpoint test for the row with both blocks. -/
def H2 : Prop :=
  ∀ (op : ℕ → ℕ → ℕ → ℕ), IsLaverFamily op →
    ∀ r d : ℕ, 0 < d → 2^r ∣ d →
      op (2^(r+1)+d) (2^(d+2^r)-1) (2^(2^r-1)) ≠ 2^(2^(r+1)+d) →
      op (2^(r+1)+d) (2^d-1) (2^(2^(r+1)-1)) ≠ 2^(2^(r+1)+d)

/-- A single midpoint test gives the dilation on each smaller carrier. -/
def H3 : Prop :=
  ∀ (op : ℕ → ℕ → ℕ → ℕ), IsLaverFamily op →
    ∀ (k l d x y : ℕ), k ≤ l → 0 < l → 0 < d →
      op (l+d) (2^d-1) (2^(l-1)) ≠ 2^(l+d) →
      InTable k x → InTable k y →
        op (k+d) (x*2^d) (y*2^d) = op k x y * 2^d

section Proof

private theorem scale_mem {n m x : ℕ} (hn : m ≤ n) (hx : InTable m x) :
    InTable n (x * 2^(n-m)) := by
  have hp : 0 < (2:ℕ)^(n-m) := by positivity
  have hscale : (2:ℕ)^n = 2^m * 2^(n-m) := by
    rw [← pow_add, Nat.add_comm, Nat.sub_add_cancel hn]
  exact ⟨Nat.mul_pos hx.1 hp, (Nat.mul_le_mul_right _ hx.2).trans_eq hscale.symm⟩

private theorem full_dilation (h₁ : H1) (h₂ : H2) (h₃ : H3)
    {op : ℕ → ℕ → ℕ → ℕ} (ho : IsLaverFamily op)
    {k d r x y : ℕ} (hdiv : 2^r ∣ d) (hk : k ≤ 2^(r+1))
    (hx : InTable k x) (hy : InTable k y) :
    op (k+d) (x*2^d) (y*2^d) = op k x y * 2^d := by
  by_cases hd : d = 0
  · subst d
    simp
  have hd₀ : 0 < d := Nat.pos_of_ne_zero hd
  let p := (2:ℕ)^r
  let l := (2:ℕ)^(r+1)
  have hp : 0 < p := by dsimp [p]; positivity
  have hl : 0 < l := by dsimp [l]; positivity
  have hdouble : l = p+p := by dsimp [l, p]; rw [pow_succ, Nat.mul_two]
  have hupper := h₁ op ho r (d+p) (by omega) (Nat.dvd_add hdiv (dvd_refl p))
  change op (p+(d+p)) (2^(d+p)-1) (2^(p-1)) ≠ 2^(p+(d+p)) at hupper
  rw [show p+(d+p) = l+d by omega] at hupper
  exact h₃ op ho k l d x y hk hl hd₀ (h₂ op ho r d hd₀ hdiv hupper) hx hy

private theorem jump_dilation (h₁ : H1) (h₂ : H2) (h₃ : H3)
    {op : ℕ → ℕ → ℕ → ℕ} (ho : IsLaverFamily op)
    {m k d r x y : ℕ} (hmk : m ≤ k) (hd : 2^r ∣ d) (hk : k ≤ 2^(r+1))
    (hx : InTable m x) (hy : InTable m y) :
    jump op m (k+d) x y = jump op m k x y := by
  have hscale : (2 : ℕ)^(k+d-m) = 2^(k-m) * 2^d := by
    rw [← pow_add]
    congr 1
    omega
  have h := full_dilation h₁ h₂ h₃ ho hd hk (scale_mem hmk hx) (scale_mem hmk hy)
  have hp : 0 < (2:ℕ)^d := by positivity
  simp only [jump, hscale, ← Nat.mul_assoc, h, Nat.mul_div_mul_right _ _ hp]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_226489.main := by
  intro h₁ h₂ h₃ op ho m
  let p := (2:ℕ)^m
  have hp : 0 < p := by dsimp [p]; positivity
  refine ⟨p, hp, ?_⟩
  intro n hn x y hx hy
  let k := m + (n-m) % p
  let d := p * ((n-m) / p)
  have hmod := Nat.mod_lt (n-m) hp
  have hkn : k+d = n := by
    have h := Nat.mod_add_div (n-m) p
    dsimp [k, d]
    omega
  have hmk : m ≤ k := Nat.le_add_right _ _
  have hk : k ≤ (2 : ℕ)^(m+1) := by
    rw [pow_succ, Nat.mul_two]
    change k ≤ p+p
    have hm : m ≤ p := (Nat.lt_two_pow_self (n := m)).le
    dsimp [k]
    omega
  have hd : p ∣ d := dvd_mul_right _ _
  have hdp : p ∣ d+p := Nat.dvd_add hd (dvd_refl p)
  have h := jump_dilation h₁ h₂ h₃ ho hmk hd hk hx hy
  have h' := jump_dilation h₁ h₂ h₃ ho hmk hdp hk hx hy
  rw [hkn] at h
  rw [← Nat.add_assoc, hkn] at h'
  exact h'.trans h.symm

end Proof

end OMA.R_mo_226489_R1
