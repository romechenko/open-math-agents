import OMAReductions.R_oeis_a394500_R1

namespace OMA.A394500Certificate

private theorem non_squarefree (d : ℕ) {k : ℕ} (hd : d ≠ 1) (h : d * d ∣ k) :
    ¬ Squarefree k := by
  intro hs
  exact hd (Nat.isUnit_iff.mp (hs d h))

private def Claim (n : ℕ) : Prop :=
  ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n

private theorem block25 (n : ℕ) (hl : 25 ≤ n) (hu : n ≤ 40) : Claim n := by
  interval_cases n
  · exact ⟨20, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨24, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨25, 2, by decide, non_squarefree 5 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨25, 3, by decide, non_squarefree 5 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨27, 2, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨28, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨28, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨27, 5, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨28, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨32, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨32, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨25, 11, by decide, non_squarefree 5 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨32, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨36, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨36, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨27, 13, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩

private theorem block41 (n : ℕ) (hl : 41 ≤ n) (hu : n ≤ 56) : Claim n := by
  interval_cases n
  · exact ⟨36, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨40, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨40, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨27, 17, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨40, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨44, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨45, 2, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨45, 3, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨44, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨48, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨49, 2, by decide, non_squarefree 7 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨50, 2, by decide, non_squarefree 5 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨50, 3, by decide, non_squarefree 5 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨52, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨52, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨54, 2, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩

private theorem block57 (n : ℕ) (hl : 57 ≤ n) (hu : n ≤ 72) : Claim n := by
  interval_cases n
  · exact ⟨54, 3, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨56, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨56, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨49, 11, by decide, non_squarefree 7 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨56, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨60, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨60, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨45, 19, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨63, 2, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨64, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨64, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨63, 5, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨64, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨68, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨68, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨49, 23, by decide, non_squarefree 7 (by decide) (by decide), by decide +kernel, by decide⟩

private theorem block73 (n : ℕ) (hl : 73 ≤ n) (hu : n ≤ 88) : Claim n := by
  interval_cases n
  · exact ⟨68, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨72, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨72, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨63, 13, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨75, 2, by decide, non_squarefree 5 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨76, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨76, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨75, 5, by decide, non_squarefree 5 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨76, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨80, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨81, 2, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨81, 3, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨80, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨84, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨84, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨81, 7, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩

private theorem block89 (n : ℕ) (hl : 89 ≤ n) (hu : n ≤ 104) : Claim n := by
  interval_cases n
  · exact ⟨84, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨88, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨88, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨90, 2, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨90, 3, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨92, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨92, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨49, 47, by decide, non_squarefree 7 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨92, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨96, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨96, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨98, 2, by decide, non_squarefree 7 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨99, 2, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨100, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨100, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨99, 5, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩

private theorem block105 (n : ℕ) (hl : 105 ≤ n) (hu : n ≤ 120) : Claim n := by
  interval_cases n
  · exact ⟨100, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨104, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨104, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨49, 59, by decide, non_squarefree 7 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨104, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨108, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨108, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨99, 13, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨108, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨112, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨112, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨99, 17, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨112, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨116, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨117, 2, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨117, 3, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩

private theorem block121 (n : ℕ) (hl : 121 ≤ n) (hu : n ≤ 136) : Claim n := by
  interval_cases n
  · exact ⟨116, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨120, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨121, 2, by decide, non_squarefree 11 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨121, 3, by decide, non_squarefree 11 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨120, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨124, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨125, 2, by decide, non_squarefree 5 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨126, 2, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨126, 3, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨128, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨128, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨125, 7, by decide, non_squarefree 5 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨128, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨132, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨132, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨125, 11, by decide, non_squarefree 5 (by decide) (by decide), by decide +kernel, by decide⟩

private theorem block137 (n : ℕ) (hl : 137 ≤ n) (hu : n ≤ 152) : Claim n := by
  interval_cases n
  · exact ⟨135, 2, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨136, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨136, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨135, 5, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨136, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨140, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨140, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨125, 19, by decide, non_squarefree 5 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨140, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨144, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨144, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨135, 13, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨147, 2, by decide, non_squarefree 7 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨148, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨148, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨150, 2, by decide, non_squarefree 5 (by decide) (by decide), by decide +kernel, by decide⟩

private theorem block153 (n : ℕ) (hl : 153 ≤ n) (hu : n ≤ 168) : Claim n := by
  interval_cases n
  · exact ⟨150, 3, by decide, non_squarefree 5 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨152, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨153, 2, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨153, 3, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨152, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨156, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨156, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨153, 7, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨156, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨160, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨160, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨162, 2, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨162, 3, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨164, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨164, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨125, 43, by decide, non_squarefree 5 (by decide) (by decide), by decide +kernel, by decide⟩

private theorem block169 (n : ℕ) (hl : 169 ≤ n) (hu : n ≤ 184) : Claim n := by
  interval_cases n
  · exact ⟨164, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨168, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨169, 2, by decide, non_squarefree 13 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨169, 3, by decide, non_squarefree 13 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨171, 2, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨172, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨172, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨171, 5, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨175, 2, by decide, non_squarefree 5 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨176, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨176, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨175, 5, by decide, non_squarefree 5 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨176, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨180, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨180, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨171, 13, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩

private theorem block185 (n : ℕ) (hl : 185 ≤ n) (hu : n ≤ 200) : Claim n := by
  interval_cases n
  · exact ⟨180, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨184, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨184, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨175, 13, by decide, non_squarefree 5 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨184, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨188, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨189, 2, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨189, 3, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨188, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨192, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨192, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨189, 7, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨192, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨196, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨196, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨198, 2, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩

private theorem block201 (n : ℕ) (hl : 201 ≤ n) (hu : n ≤ 216) : Claim n := by
  interval_cases n
  · exact ⟨198, 3, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨200, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨200, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨175, 29, by decide, non_squarefree 5 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨200, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨204, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨204, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨189, 19, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨207, 2, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨208, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨208, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨207, 5, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨208, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨212, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨212, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨175, 41, by decide, non_squarefree 5 (by decide) (by decide), by decide +kernel, by decide⟩

private theorem block217 (n : ℕ) (hl : 217 ≤ n) (hu : n ≤ 232) : Claim n := by
  interval_cases n
  · exact ⟨212, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨216, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨216, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨207, 13, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨216, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨220, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨220, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨207, 17, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨220, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨224, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨225, 2, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨225, 3, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨224, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨228, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨228, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨225, 7, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩

private theorem block233 (n : ℕ) (hl : 233 ≤ n) (hu : n ≤ 248) : Claim n := by
  interval_cases n
  · exact ⟨228, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨232, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨232, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨234, 2, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨234, 3, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨236, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨236, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨169, 71, by decide, non_squarefree 13 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨236, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨240, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨240, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨242, 2, by decide, non_squarefree 11 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨243, 2, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨244, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨245, 2, by decide, non_squarefree 7 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨245, 3, by decide, non_squarefree 7 (by decide) (by decide), by decide +kernel, by decide⟩

private theorem block249 (n : ℕ) (hl : 249 ≤ n) (hu : n ≤ 264) : Claim n := by
  interval_cases n
  · exact ⟨244, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨248, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨248, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨250, 2, by decide, non_squarefree 5 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨250, 3, by decide, non_squarefree 5 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨252, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨252, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨245, 11, by decide, non_squarefree 7 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨252, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨256, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨256, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨243, 17, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨256, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨260, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨261, 2, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨261, 3, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩

private theorem block265 (n : ℕ) (hl : 265 ≤ n) (hu : n ≤ 280) : Claim n := by
  interval_cases n
  · exact ⟨260, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨264, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨264, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨261, 7, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨264, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨268, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨268, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨270, 2, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨270, 3, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨272, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨272, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨245, 31, by decide, non_squarefree 7 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨275, 2, by decide, non_squarefree 5 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨276, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨276, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨275, 5, by decide, non_squarefree 5 (by decide) (by decide), by decide +kernel, by decide⟩

private theorem block281 (n : ℕ) (hl : 281 ≤ n) (hu : n ≤ 296) : Claim n := by
  interval_cases n
  · exact ⟨279, 2, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨280, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨280, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨279, 5, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨280, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨284, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨284, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨275, 13, by decide, non_squarefree 5 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨284, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨288, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨289, 2, by decide, non_squarefree 17 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨289, 3, by decide, non_squarefree 17 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨288, 5, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨292, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨292, 3, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨294, 2, by decide, non_squarefree 7 (by decide) (by decide), by decide +kernel, by decide⟩

private theorem block297 (n : ℕ) (hl : 297 ≤ n) (hu : n ≤ 300) : Claim n := by
  interval_cases n
  · exact ⟨294, 3, by decide, non_squarefree 7 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨296, 2, by decide, non_squarefree 2 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨297, 2, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩
  · exact ⟨297, 3, by decide, non_squarefree 3 (by decide) (by decide), by decide +kernel, by decide⟩

theorem bounded : OMA.R_oeis_a394500_R1.H1 := by
  intro n hi lo
  obtain h25 | h41 | h57 | h73 | h89 | h105 | h121 | h137 | h153 | h169 | h185 | h201 | h217 | h233 | h249 | h265 | h281 | h297 :
    (25 ≤ n ∧ n ≤ 40) ∨ (41 ≤ n ∧ n ≤ 56) ∨ (57 ≤ n ∧ n ≤ 72) ∨ (73 ≤ n ∧ n ≤ 88) ∨ (89 ≤ n ∧ n ≤ 104) ∨ (105 ≤ n ∧ n ≤ 120) ∨ (121 ≤ n ∧ n ≤ 136) ∨ (137 ≤ n ∧ n ≤ 152) ∨ (153 ≤ n ∧ n ≤ 168) ∨ (169 ≤ n ∧ n ≤ 184) ∨ (185 ≤ n ∧ n ≤ 200) ∨ (201 ≤ n ∧ n ≤ 216) ∨ (217 ≤ n ∧ n ≤ 232) ∨ (233 ≤ n ∧ n ≤ 248) ∨ (249 ≤ n ∧ n ≤ 264) ∨ (265 ≤ n ∧ n ≤ 280) ∨ (281 ≤ n ∧ n ≤ 296) ∨ (297 ≤ n ∧ n ≤ 300) := by omega
  · exact block25 n h25.1 h25.2
  · exact block41 n h41.1 h41.2
  · exact block57 n h57.1 h57.2
  · exact block73 n h73.1 h73.2
  · exact block89 n h89.1 h89.2
  · exact block105 n h105.1 h105.2
  · exact block121 n h121.1 h121.2
  · exact block137 n h137.1 h137.2
  · exact block153 n h153.1 h153.2
  · exact block169 n h169.1 h169.2
  · exact block185 n h185.1 h185.2
  · exact block201 n h201.1 h201.2
  · exact block217 n h217.1 h217.2
  · exact block233 n h233.1 h233.2
  · exact block249 n h249.1 h249.2
  · exact block265 n h265.1 h265.2
  · exact block281 n h281.1 h281.2
  · exact block297 n h297.1 h297.2

end OMA.A394500Certificate

theorem OMA.solution : OMA.R_oeis_a394500_R1.H1 := OMA.A394500Certificate.bounded
