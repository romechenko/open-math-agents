import OMAStatements.S_oeis_a386963
import Mathlib.NumberTheory.Chebyshev

open OMA.S_oeis_a386963 Filter Topology Finset

private abbrev P (m : ℕ) := Odd m ∧ ¬m.Prime

private theorem progression (j : ℕ) : P (6*j+9) := by
  refine ⟨⟨3*j+4, by omega⟩, ?_⟩
  intro h
  have hd : 3 ∣ 6*j+9 := ⟨2*j+3, by omega⟩
  rcases (Nat.dvd_prime h).mp hd with h | h <;> omega

private theorem infiniteP : (Set.ofPred P).Infinite := by
  have hi : Function.Injective (fun j : ℕ => 6*j+9) := by intro i j h; dsimp at h; omega
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨j,rfl⟩
  exact progression j

private theorem value_le (i : ℕ) : oddValue i ≤ 6*i+9 :=
  Nat.nth_le_of_strictMonoOn_of_mapsTo (p := P) (fun j => 6*j+9)
    (fun j _ => progression j) (by intro i _ j _ hij; dsimp; omega)

private theorem gap_of_nonprime (i : ℕ) (hp : ¬ (oddValue i + 2).Prime) : a i = 2 := by
  have hi : P (oddValue i) := Nat.nth_mem_of_infinite infiniteP i
  have hj : P (oddValue (i+1)) := Nat.nth_mem_of_infinite infiniteP (i+1)
  have hlt : oddValue i < oddValue (i+1) := Nat.nth_strictMono infiniteP (Nat.lt_succ_self i)
  obtain ⟨k,hk⟩ := hi.1
  obtain ⟨l,hl⟩ := hj.1
  have hu : oddValue (i+1) ≤ oddValue i + 2 := by
    by_contra! h
    have := Nat.le_nth_of_lt_nth_succ (p := P) h ⟨⟨k+1, by omega⟩, hp⟩
    change oddValue i + 2 ≤ oddValue i at this
    omega
  have heq : oddValue (i+1) = oddValue i + 2 := by omega
  have h₀ : isA065090 (oddValue i) := ⟨by omega, Or.inr hi.2⟩
  have h₁ : isA065090 (oddValue i+1) := ⟨by omega, Or.inl ⟨k+1, by omega⟩⟩
  unfold a pos
  rw [heq, Nat.count_succ_eq_succ_count h₁, Nat.count_succ_eq_succ_count h₀]
  omega

private theorem bad_le (N : ℕ) :
    ((range N).filter (fun i => a i ≠ 2)).card ≤ (6*N+11).primeCounting := by
  classical
  rw [← Nat.primesLE_card_eq_primeCounting]
  refine card_le_card_of_injOn (fun i => oddValue i + 2) ?_ ?_
  · intro i hi
    obtain ⟨hlt, hbad⟩ := mem_filter.mp hi
    have hiN := mem_range.mp hlt
    exact Nat.mem_primesLE.mpr ⟨by dsimp; have := value_le i; omega,
      not_not.mp fun hp => hbad (gap_of_nonprime i hp)⟩
  · intro i _ j _ h
    exact Nat.nth_injective infiniteP (Nat.add_right_cancel h)

theorem OMA.solution : type_of% @OMA.S_oeis_a386963.main := by
  let X (N : ℕ) := 6*N+11
  let C := Real.log 4 + 1
  have hx : Tendsto (fun N => (X N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop.mpr fun b =>
      eventually_atTop.mpr ⟨b, fun n hn => by dsimp [X]; omega⟩)
  have hlo : Tendsto (fun n => 1 - 17*C / Real.log (X n)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ((Real.tendsto_log_atTop.comp hx).const_div_atTop (17*C))
  have hb : ∀ᶠ N in atTop,
      1 - 17*C / Real.log (X N) ≤ (((range N).filter (fun i => a i = 2)).card : ℝ) / N ∧
        (((range N).filter (fun i => a i = 2)).card : ℝ) / N ≤ 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      hx.eventually (Chebyshev.eventually_primeCounting_le (show (0:ℝ)<1 by norm_num))] with N hN hπ
    change ((Nat.floor (↑(X N) : ℝ)).primeCounting : ℝ) ≤ _ at hπ
    rw [Nat.floor_natCast] at hπ
    let good := ((range N).filter (fun i => a i = 2)).card
    let bad := ((range N).filter (fun i => a i ≠ 2)).card
    have hs : (good : ℝ) + bad = N := by
      exact_mod_cast (card_filter_add_card_filter_not (s := range N) (fun i => a i = 2)).trans (card_range N)
    have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
    have hn : (0:ℝ) < N := by linarith
    have hX : (X N : ℝ) ≤ 17*N := by simp [X]; linarith
    have hlog : 0 ≤ Real.log (X N) := Real.log_nonneg (by simp [X]; linarith)
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have he : (bad : ℝ) ≤ 17*C / Real.log (X N) * N := calc
      _ ≤ ((X N).primeCounting : ℝ) := by exact_mod_cast bad_le N
      _ ≤ C * X N / Real.log (X N) := hπ
      _ ≤ C * (17*N) / Real.log (X N) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX hC) hlog
      _ = _ := by ring
    change 1 - _ ≤ (good:ℝ)/N ∧ (good:ℝ)/N ≤ 1
    exact ⟨(le_div_iff₀ hn).2 (by linarith), (div_le_one hn).2 (by linarith [show 0 ≤ (bad:ℝ) by positivity])⟩
  exact hlo.squeeze' tendsto_const_nhds (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

