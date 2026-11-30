import OMAStatements.S_oeis_a151987

open Function OMA.S_oeis_a151987

namespace OMA.R_oeis_a151987_R1

/-- Check a concrete row for the specified number of moves. The current
row is materialized before computing its successor. -/
private def check {n : ℕ} (row : Vector ℕ (n + 1)) (moves : ℕ) : Bool :=
  if ∀ i : Fin (n + 1), row.get i < n + 1 then
    match moves with
    | 0 => true
    | t + 1 => check (Vector.ofFn (step row.get)) t
  else false

/-- The polynomial horizon counts one window of d + d² moves per glass. -/
private def passes {n : ℕ} (c : Fin (n + 1) → Fin (n + 1)) : Bool :=
  let d := n + 1
  check (Vector.ofFn (fun j => (c j).val)) (d * (d + d * d))

/-- A finite, executable version of the legal-configuration count. -/
private def boundedCount : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
      ((Finset.univ : Finset (Fin (n + 1) → Fin (n + 1))).filter
        (fun c => passes c = true)).card

/-- The finite simulation detects every possible failure. -/
def H1 : Prop := ∀ (n : ℕ) (c : Fin (n + 1) → Fin (n + 1)), passes c = true ↔ Legal c

private theorem get_ofFn {n : ℕ} (f : Fin (n + 1) → ℕ) :
    (Vector.ofFn f).get = f := by
  funext i
  simp [Vector.get]
  exact congrArg f (Fin.ext rfl)

private theorem check_iff {n : ℕ} (row : Vector ℕ (n + 1)) (moves : ℕ) :
    check row moves = true ↔ ∀ t ≤ moves, ∀ i : Fin (n + 1), (step^[t]) row.get i < n + 1 := by
  induction moves generalizing row with
  | zero =>
    simp [check]
  | succ moves ih =>
    rw [check]
    by_cases h : ∀ i : Fin (n + 1), row.get i < n + 1
    · rw [if_pos h, ih, get_ofFn]
      constructor
      · intro ht t htm i
        cases t with
        | zero => exact h i
        | succ t =>
          rw [Function.iterate_succ_apply]
          exact ht t (by omega) i
      · intro ht t htm i
        exact ht (t + 1) (by omega) i
    · rw [if_neg h]
      constructor
      · simp
      · intro ht
        exact (h (ht 0 (Nat.zero_le _))).elim

theorem H1_of_polynomial_horizon
    (h : ∀ (n : ℕ) (c : Fin (n + 1) → Fin (n + 1)),
      (∀ t ≤ (n + 1) * ((n + 1) + (n + 1) * (n + 1)), ∀ i,
        (step^[t]) (fun j => (c j).val) i < n + 1) → Legal c) : H1 := by
  intro n c
  unfold passes
  rw [check_iff, get_ofFn]
  exact ⟨h n c, fun hl t _ i => hl t i⟩

/-- The finite counts have the conjectured asymptotic. -/
def H2 : Prop := Filter.Tendsto (fun n : ℕ =>
  (boundedCount n : ℝ) / (((n : ℝ) + 1) ^ (n + 1) / Real.exp n)) Filter.atTop (nhds 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a151987.main := by
  classical
  intro hfinite hasympt
  have hcount : count = boundedCount := by
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      rw [count, boundedCount]
      congr 1
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hfinite n c).symm
  rw [hcount]
  exact hasympt

end OMA.R_oeis_a151987_R1
