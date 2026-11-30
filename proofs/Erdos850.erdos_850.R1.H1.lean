import OMAReductions.R_Erdos850_erdos_850_R1

-- Credit: @Oceanswave
/-! Radical-shift divisibility bridge proving `Erdos850.erdos_850.R1.H1`. -/

private lemma primeFactors_eq_of_mul_dvd_pow {a b d k : ℕ} (ha : 0 < a) (hab : a + d = b)
    (hdvd : a * b ∣ d ^ k) : a.primeFactors = b.primeFactors := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  ext p
  simp only [Nat.mem_primeFactors, ne_eq, ha0, not_false_eq_true, and_true, hb0]
  constructor
  · rintro ⟨hp, hpa⟩
    have hpd : p ∣ d := hp.dvd_of_dvd_pow (dvd_trans (dvd_mul_of_dvd_left hpa b) hdvd)
    exact ⟨hp, hab ▸ Nat.dvd_add hpa hpd⟩
  · rintro ⟨hp, hpb⟩
    have hpd : p ∣ d := hp.dvd_of_dvd_pow (dvd_trans (dvd_mul_of_dvd_right hpb a) hdvd)
    exact ⟨hp, (Nat.dvd_add_left hpd).mp (hab.symm ▸ hpb)⟩

theorem OMA.solution : OMA.R_Erdos850_erdos_850_R1.H1 := by
  rintro ⟨x, d, k, hx, hd, hdvd⟩
  refine ⟨x, x + d, by omega, ?_, ?_, ?_⟩
  · refine primeFactors_eq_of_mul_dvd_pow (a := x) (b := x + d) (d := d) (k := k) (by omega) rfl ?_
    refine dvd_trans ?_ hdvd
    exact ⟨(x + 1) * (x + 2) * (x + d + 1) * (x + d + 2), by ring⟩
  · refine primeFactors_eq_of_mul_dvd_pow (a := x + 1) (b := x + d + 1) (d := d) (k := k) (by omega) (by omega) ?_
    refine dvd_trans ?_ hdvd
    exact ⟨x * (x + 2) * (x + d) * (x + d + 2), by ring⟩
  · refine primeFactors_eq_of_mul_dvd_pow (a := x + 2) (b := x + d + 2) (d := d) (k := k) (by omega) (by omega) ?_
    refine dvd_trans ?_ hdvd
    exact ⟨x * (x + 1) * (x + d) * (x + d + 1), by ring⟩
