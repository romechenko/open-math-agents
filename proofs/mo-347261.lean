import OMAStatements.S_mo_347261
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find

/-!
Work in row prefix sums. A legal adjacent-row transfer can be inserted
at the beginning by projecting the original chain up to the first drop
of that prefix. Transposition gives the dual insertion at the end.
If there is no horizontal transfer at the top, the first maximum of
the prefix difference supplies two equal rows at the bottom and hence
a legal transfer in the transpose. This constructs the required
horizontal-then-vertical chain without a two-step interchange argument.
-/

namespace OMA.S_mo_347261

open Finset

abbrev Below {n : ℕ} (Q P : Partition n) : Prop :=
  ∀ k ≤ n, rowPrefix Q k ≤ rowPrefix P k

theorem rowPrefix_succ {n k : ℕ} (P : Partition n) (hk : k < n) :
    rowPrefix P (k + 1) = rowPrefix P k + P.val ⟨k,hk⟩ := by
  classical
  let j : Fin n := ⟨k,hk⟩
  have hs : (univ.filter fun i : Fin n => i.val < k + 1) =
      insert j (univ.filter fun i : Fin n => i.val < k) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    have hij : i = j ↔ i.val = k := Fin.ext_iff
    rw [hij]
    omega
  unfold rowPrefix
  rw [hs, sum_insert (by simp [j])]
  exact Nat.add_comm _ _

@[simp] theorem rowPrefix_zero {n : ℕ} (P : Partition n) : rowPrefix P 0 = 0 := by
  simp [rowPrefix]

@[simp] theorem rowPrefix_end {n : ℕ} (P : Partition n) : rowPrefix P n = n := by
  simpa [rowPrefix] using P.property.2

theorem rowPrefix_injective {n : ℕ} {P Q : Partition n}
    (h : ∀ k ≤ n, rowPrefix P k = rowPrefix Q k) : P = Q := by
  apply Subtype.ext
  funext i
  obtain ⟨k,hk⟩ := i
  have h₀ := h k hk.le
  have h₁ := h (k + 1) (by omega)
  rw [rowPrefix_succ P hk, rowPrefix_succ Q hk] at h₁
  omega

theorem below_antisymm {n : ℕ} {P Q : Partition n} (h₁ : Below P Q) (h₂ : Below Q P) :
    P = Q :=
  rowPrefix_injective (fun k hk => le_antisymm (h₁ k hk) (h₂ k hk))

theorem rowPrefix_concave {n k : ℕ} (P : Partition n) (hk : k + 1 < n) :
    (rowPrefix P k : ℤ) + rowPrefix P (k + 2) ≤ 2 * (rowPrefix P (k + 1) : ℤ) := by
  have hk₀ : k < n := by omega
  have hm := P.property.1 (show (⟨k,hk₀⟩ : Fin n) ≤ ⟨k+1,hk⟩ by simp)
  rw [show k + 2 = (k + 1) + 1 by omega, rowPrefix_succ P hk, rowPrefix_succ P hk₀]
  omega

theorem fromPrefix {n : ℕ} (f : ℕ → ℤ) (h0 : f 0 = 0) (hn : f n = n)
    (hMon : ∀ k < n, f k ≤ f (k + 1))
    (hConc : ∀ k, k + 1 < n → f k + f (k + 2) ≤ 2 * f (k + 1)) :
    ∃ P : Partition n, ∀ k ≤ n, (rowPrefix P k : ℤ) = f k := by
  let r (i : Fin n) := (f (i.val + 1) - f i.val).toNat
  have hr (i : Fin n) : (r i : ℤ) = f (i.val + 1) - f i.val :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hMon i.val i.isLt))
  have hAnti : Antitone r := by
    have hExt : Antitone (fun k : ℕ => if k < n then (f (k + 1) - f k).toNat else 0) := by
      apply antitone_nat_of_succ_le
      intro k
      by_cases hk : k + 1 < n
      · have hk₀ : k < n := by omega
        simp only [hk, hk₀, if_true]
        apply Int.toNat_le_toNat
        have hGap := hConc k hk
        change f (k + 2) - f (k + 1) ≤ f (k + 1) - f k
        omega
      · simp [hk]
    intro i j hij
    simpa only [i.isLt, j.isLt, if_true, r] using (hExt (show i.val ≤ j.val from hij))
  have hSum (k : ℕ) (hk : k ≤ n) :
      ((∑ i ∈ univ.filter (fun i : Fin n => i.val < k), r i : ℕ) : ℤ) = f k := by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      have hkn : k < n := by omega
      let j : Fin n := ⟨k,hkn⟩
      have hs : (univ.filter fun i : Fin n => i.val < k + 1) =
          insert j (univ.filter fun i : Fin n => i.val < k) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        have hij : i = j ↔ i.val = k := Fin.ext_iff
        rw [hij]
        omega
      rw [hs,sum_insert (by simp [j]),Nat.cast_add,hr,ih (by omega)]
      change f (k + 1) - f k + f k = f (k + 1)
      omega
  have hTotal : (∑ i : Fin n, r i) = n := by
    have hh : ((∑ i : Fin n, r i : ℕ) : ℤ) = n := by
      simpa [Fin.isLt,hn] using hSum n (le_refl n)
    exact_mod_cast hh
  exact ⟨⟨r,hAnti,hTotal⟩, hSum⟩


end OMA.S_mo_347261

namespace OMA.S_mo_347261

abbrev PrefixDrop {n : ℕ} (P Q : Partition n) (k : ℕ) : Prop :=
  ∀ j ≤ n, (rowPrefix Q j : ℤ) = (rowPrefix P j : ℤ) - (if j = k then 1 else 0)

def CanLower {n : ℕ} (P : Partition n) (k : ℕ) : Prop :=
  0 < k ∧ k < n ∧ (rowPrefix P (k - 1) : ℤ) + rowPrefix P (k + 1) + 2 ≤
    2 * (rowPrefix P k : ℤ)

theorem canLower_of_below_at_same_prefix {n : ℕ} {P Q : Partition n} {k : ℕ}
    (h : CanLower P k) (hQP : Below Q P) (hk : rowPrefix P k = rowPrefix Q k) :
    CanLower Q k := by
  obtain ⟨hk₀,hk₁,hGap⟩ := h
  have hLeft := hQP (k - 1) (by omega)
  have hRight := hQP (k + 1) (by omega)
  exact ⟨hk₀,hk₁,by omega⟩

theorem exists_prefixDrop {n : ℕ} {P : Partition n} {k : ℕ} (h : CanLower P k) :
    ∃ Q : Partition n, PrefixDrop P Q k := by
  obtain ⟨hk₀,hk₁,hGap⟩ := h
  let f (j : ℕ) := (rowPrefix P j : ℤ) - (if j = k then 1 else 0)
  apply fromPrefix f
  · simp [f, show 0 ≠ k by omega]
  · simp [f, show n ≠ k by omega]
  · intro j hj
    have hStep := rowPrefix_succ P hj
    by_cases he : j + 1 = k
    · have hjk : j ≠ k := by omega
      have hRight := rowPrefix_succ P hk₁
      dsimp [f]
      simp only [he, hjk, if_true, if_false]
      rw [show k - 1 = j by omega] at hGap
      omega
    · dsimp [f]
      simp only [he,if_false]
      split <;> omega
  · intro j hj
    have hConc := rowPrefix_concave P hj
    by_cases he : j + 1 = k
    · have hjk : j ≠ k := by omega
      have hjk' : j + 2 ≠ k := by omega
      dsimp [f]
      simp only [he, hjk, hjk', if_false, if_true]
      rw [show k - 1 = j by omega, show k + 1 = j + 2 by omega] at hGap
      omega
    · dsimp [f]
      simp only [he,if_false]
      split <;> split <;> omega

theorem strictlyDominates_of_prefixDrop {n : ℕ} {P Q : Partition n} {k : ℕ}
    (hk : k ≤ n) (h : PrefixDrop P Q k) : StrictlyDominates P Q := by
  refine ⟨?_,?_⟩
  · intro he
    have hDiff := h k hk
    rw [he] at hDiff
    simp only [if_true] at hDiff
    omega
  · intro j hj
    have hh := h j hj
    split at hh <;> omega

theorem covers_of_prefixDrop {n : ℕ} {P Q : Partition n} {k : ℕ}
    (hk : k ≤ n) (h : PrefixDrop P Q k) : Covers P Q := by
  refine ⟨strictlyDominates_of_prefixDrop hk h,?_⟩
  rintro ⟨R,hPR,hRQ⟩
  have hCompare (j : ℕ) (hj : j ≤ n) (he : j ≠ k) :
      rowPrefix P j = rowPrefix R j ∧ rowPrefix Q j = rowPrefix R j := by
    have hPQ := h j hj
    simp only [he,if_false] at hPQ
    have hLeft := hPR.2 j hj
    have hRight := hRQ.2 j hj
    omega
  have hFirst := hPR.2 k hk
  have hSecond := hRQ.2 k hk
  have hDiff := h k hk
  simp only [if_true] at hDiff
  by_cases he : rowPrefix R k = rowPrefix P k
  · apply hPR.1
    apply rowPrefix_injective
    intro j hj
    by_cases hjk : j = k
    · simpa [hjk] using he.symm
    · exact (hCompare j hj hjk).1
  · apply hRQ.1
    have hEq : rowPrefix R k = rowPrefix Q k := by omega
    apply rowPrefix_injective
    intro j hj
    by_cases hjk : j = k
    · simpa [hjk] using hEq
    · exact (hCompare j hj hjk).2.symm

theorem isHStep_of_prefixDrop {n : ℕ} {P Q : Partition n} {k : ℕ}
    (hk₀ : 0 < k) (hk₁ : k < n) (h : PrefixDrop P Q k) : IsHStep P Q := by
  let i : Fin n := ⟨k - 1,by omega⟩
  let j : Fin n := ⟨k,hk₁⟩
  refine ⟨covers_of_prefixDrop hk₁.le h,i,j,by dsimp [i,j]; omega,?_⟩
  intro a
  have hBefore := h a.val a.isLt.le
  have hAfter := h (a.val + 1) (by omega)
  rw [rowPrefix_succ P a.isLt, rowPrefix_succ Q a.isLt] at hAfter
  have ha : (⟨a.val,a.isLt⟩ : Fin n) = a := rfl
  simp only [ha,Nat.cast_add] at hAfter
  have hi : a = i ↔ a.val + 1 = k := by
    rw [Fin.ext_iff]
    change a.val = k - 1 ↔ a.val + 1 = k
    omega
  have hj : a = j ↔ a.val = k := Fin.ext_iff
  simp only [hi,hj]
  split <;> split <;> omega


end OMA.S_mo_347261

namespace OMA.S_mo_347261

open Finset

theorem card_fin_below {n k : ℕ} (hk : k ≤ n) :
    (univ.filter fun i : Fin n => i.val < k).card = k := by
  rcases hk.eq_or_lt with rfl | hlt
  · simp
  · have hs : (univ.filter fun i : Fin n => i.val < k) = Iio ⟨k,hlt⟩ := by
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_Iio]
      rfl
    rw [hs,Fin.card_Iio]

theorem mem_initialSegment_iff {n : ℕ} (S : Finset (Fin n))
    (hs : ∀ {i j : Fin n}, i ≤ j → j ∈ S → i ∈ S) (i : Fin n) :
    i ∈ S ↔ i.val < S.card := by
  constructor
  · intro hi
    have hsub : Iic i ⊆ S := fun _ h => hs (mem_Iic.mp h) hi
    have hcard := card_le_card hsub
    rw [Fin.card_Iic] at hcard
    omega
  · intro hi
    by_contra hn
    have hsub : S ⊆ Iio i := by
      intro j hj
      apply mem_Iio.mpr
      exact lt_of_not_ge fun hji => hn (hs hji hj)
    have hcard := card_le_card hsub
    rw [Fin.card_Iio] at hcard
    omega

theorem part_le_total {n : ℕ} (P : Partition n) (i : Fin n) : P.val i ≤ n := by
  calc
    P.val i ≤ ∑ j : Fin n, P.val j :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    _ = n := P.property.2

theorem mem_column_iff {n : ℕ} (P : Partition n) (i j : Fin n) :
    i.val < columnLength P j ↔ j.val < P.val i := by
  unfold columnLength
  rw [← mem_initialSegment_iff (univ.filter fun x : Fin n => j.val < P.val x)
    (fun h hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans_le (P.property.1 h)⟩) i]
  simp

theorem transposed_rowPrefix_formula {n : ℕ} (P : Partition n) {k : ℕ} (hk : k ≤ n) :
    (∑ j ∈ univ.filter (fun j : Fin n => j.val < k), columnLength P j) =
      ∑ i : Fin n, min k (P.val i) := by
  classical
  have hCard (j : Fin n) :
      columnLength P j = ∑ i : Fin n, if j.val < P.val i then 1 else 0 := by
    simp [columnLength]
  simp_rw [hCard]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_boole]
  have he :
      ((univ.filter (fun j : Fin n => j.val < k)).filter (fun j => j.val < P.val i)) =
        univ.filter (fun j : Fin n => j.val < min k (P.val i)) := by
    ext j
    simp
  rw [he,card_fin_below ((min_le_left _ _).trans hk)]
  rfl

def transposePartition {n : ℕ} (P : Partition n) : Partition n :=
  ⟨columnLength P, fun i j hij => card_le_card
    (fun k h => mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt hij (mem_filter.mp h).2⟩), by
      have h := transposed_rowPrefix_formula P (le_refl n)
      simpa [Fin.isLt, min_eq_right (part_le_total P _), P.property.2] using h⟩

@[simp] theorem transpose_value {n : ℕ} (P : Partition n) (i : Fin n) :
    (transposePartition P).val i = columnLength P i := rfl

@[simp] theorem transpose_involutive {n : ℕ} (P : Partition n) :
    transposePartition (transposePartition P) = P := by
  apply Subtype.ext
  funext i
  change columnLength (transposePartition P) i = P.val i
  unfold columnLength
  have he :
      ((univ : Finset (Fin n)).filter fun j => i.val < (transposePartition P).val j) =
        univ.filter (fun j : Fin n => j.val < P.val i) := by
    ext j
    simp [mem_column_iff]
  rw [he, card_fin_below (part_le_total P i)]

theorem conjugate_prefix_bound {n : ℕ} (P : Partition n) {k r : ℕ} (hk : k ≤ n)
    (hr : r ≤ n) : rowPrefix (transposePartition P) k + rowPrefix P r ≤ n + r * k := by
  change (∑ j ∈ univ.filter (fun j : Fin n => j.val < k), columnLength P j) + rowPrefix P r ≤ _
  rw [transposed_rowPrefix_formula P hk]
  rw [← sum_filter_add_sum_filter_not univ (fun i : Fin n => i.val < r) (fun i => min k (P.val i))]
  have h₁ : (∑ i ∈ univ.filter (fun i : Fin n => i.val < r), min k (P.val i)) ≤ r * k := by
    calc
      _ ≤ ∑ i ∈ univ.filter (fun i : Fin n => i.val < r), k :=
        sum_le_sum (fun _ _ => min_le_left _ _)
      _ = _ := by simp [card_fin_below hr]
  have h₂ :
      (∑ i ∈ univ.filter (fun i : Fin n => ¬i.val < r), min k (P.val i)) ≤
        ∑ i ∈ univ.filter (fun i : Fin n => ¬i.val < r), P.val i :=
    sum_le_sum (fun _ _ => min_le_right _ _)
  have hTotal := sum_filter_add_sum_filter_not univ (fun i : Fin n => i.val < r) P.val
  rw [P.property.2] at hTotal
  change rowPrefix P r + _ = n at hTotal
  omega

theorem conjugate_prefix_eq_at_cut {n : ℕ} (P : Partition n) {k r : ℕ} (hk : k ≤ n)
    (hr : r ≤ n) (hLeft : ∀ i : Fin n, i.val < r → k ≤ P.val i)
    (hRight : ∀ i : Fin n, r ≤ i.val → P.val i ≤ k) :
    rowPrefix (transposePartition P) k + rowPrefix P r = n + r * k := by
  change (∑ j ∈ univ.filter (fun j : Fin n => j.val < k), columnLength P j) + rowPrefix P r = _
  rw [transposed_rowPrefix_formula P hk]
  rw [← sum_filter_add_sum_filter_not univ (fun i : Fin n => i.val < r) (fun i => min k (P.val i))]
  have h₁ : (∑ i ∈ univ.filter (fun i : Fin n => i.val < r), min k (P.val i)) = r * k := by
    calc
      _ = ∑ i ∈ univ.filter (fun i : Fin n => i.val < r), k :=
        sum_congr rfl fun i hi => min_eq_left (hLeft i (mem_filter.mp hi).2)
      _ = _ := by simp [card_fin_below hr]
  have h₂ :
      (∑ i ∈ univ.filter (fun i : Fin n => ¬i.val < r), min k (P.val i)) =
        ∑ i ∈ univ.filter (fun i : Fin n => ¬i.val < r), P.val i :=
    sum_congr rfl fun i hi => min_eq_right (hRight i (Nat.le_of_not_gt (mem_filter.mp hi).2))
  have hTotal := sum_filter_add_sum_filter_not univ (fun i : Fin n => i.val < r) P.val
  rw [P.property.2] at hTotal
  change rowPrefix P r + _ = n at hTotal
  rw [h₁,h₂]
  omega

theorem exists_conjugate_prefix_eq {n : ℕ} (P : Partition n) {k : ℕ} (hk : k ≤ n) :
    ∃ r ≤ n, rowPrefix (transposePartition P) k + rowPrefix P r = n + r * k := by
  let S := univ.filter fun i : Fin n => k ≤ P.val i
  let r := S.card
  have hr : r ≤ n := by
    simpa [S,r] using card_le_card (subset_univ S)
  have hSet (i : Fin n) : i.val < r ↔ k ≤ P.val i := by
    rw [← mem_initialSegment_iff S
      (fun hij hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.trans (P.property.1 hij)⟩) i]
    simp [S]
  exact ⟨r,hr,conjugate_prefix_eq_at_cut P hk hr (fun i hi => (hSet i).mp hi)
    (fun i hi => (not_le.mp ((hSet i).not.mp (Nat.not_lt.mpr hi))).le)⟩

theorem transpose_reverses_below {n : ℕ} {P Q : Partition n} (h : Below Q P) :
    Below (transposePartition P) (transposePartition Q) := by
  intro k hk
  obtain ⟨r,hr,hQ⟩ := exists_conjugate_prefix_eq Q hk
  have hP := conjugate_prefix_bound P hk hr
  have hh := h r hr
  omega

theorem transpose_reverses_strict {n : ℕ} {P Q : Partition n} (h : StrictlyDominates P Q) :
    StrictlyDominates (transposePartition Q) (transposePartition P) := by
  refine ⟨?_,transpose_reverses_below h.2⟩
  intro he
  have hh := congrArg transposePartition he
  exact h.1 (by simpa using hh.symm)

theorem transpose_reverses_covers {n : ℕ} {P Q : Partition n} (h : Covers P Q) :
    Covers (transposePartition Q) (transposePartition P) := by
  refine ⟨transpose_reverses_strict h.1,?_⟩
  rintro ⟨R,h₁,h₂⟩
  exact h.2 ⟨transposePartition R,by simpa using transpose_reverses_strict h₂,
    by simpa using transpose_reverses_strict h₁⟩

theorem transpose_hStep_vStep {n : ℕ} {P Q : Partition n} (h : IsHStep P Q) :
    IsVStep (transposePartition Q) (transposePartition P) := by
  obtain ⟨hc,i,j,hij,hRows⟩ := h
  refine ⟨transpose_reverses_covers hc,i,j,hij,?_⟩
  intro a
  have hP := congrArg (fun T : Partition n => T.val a) (transpose_involutive P)
  have hQ := congrArg (fun T : Partition n => T.val a) (transpose_involutive Q)
  change columnLength (transposePartition P) a = P.val a at hP
  change columnLength (transposePartition Q) a = Q.val a at hQ
  rw [hP,hQ,hRows]
  omega


end OMA.S_mo_347261

namespace OMA.S_mo_347261

inductive StepChain {α : Type*} (r : α → α → Prop) : ℕ → α → α → Prop
  | nil (a : α) : StepChain r 0 a a
  | cons {L : ℕ} {a b c : α} : r a b → StepChain r L b c → StepChain r (L + 1) a c

namespace StepChain

theorem snoc {α : Type*} {r : α → α → Prop} {L : ℕ} {a b c : α}
    (h : StepChain r L a b) (he : r b c) : StepChain r (L + 1) a c := by
  induction h with
  | nil a => exact StepChain.cons he (.nil c)
  | cons hEdge _ ih => exact StepChain.cons hEdge (ih he)

theorem reverse_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    {L : ℕ} {a b : α} (h : StepChain r L a b) (f : α → β)
    (hf : ∀ ⦃x y⦄, r x y → s (f y) (f x)) : StepChain s L (f b) (f a) := by
  induction h with
  | nil a => exact StepChain.nil (f a)
  | cons he _ ih => exact ih.snoc (hf he)

theorem fromFin {α : Type*} {r : α → α → Prop} {L : ℕ} (c : Fin (L + 1) → α)
    (hc : ∀ i : Fin L, r (c i.castSucc) (c i.succ)) :
    StepChain r L (c 0) (c (Fin.last L)) := by
  induction L with
  | zero =>
    have h : (Fin.last 0 : Fin 1) = 0 := Fin.ext rfl
    rw [h]
    exact StepChain.nil _
  | succ L ih =>
    have ht (i : Fin L) :
        r (c (i.castSucc.succ)) (c (i.succ.succ)) := by
      simpa only [Fin.succ_castSucc] using hc i.succ
    have hh := ih (fun i => c i.succ) ht
    exact StepChain.cons (hc 0) hh

end StepChain

abbrev Descending {n : ℕ} := StepChain (StrictlyDominates (n := n))

theorem below_of_chain {n L : ℕ} {P Q : Partition n} (h : Descending L P Q) :
    Below Q P := by
  induction h with
  | nil _ => intro k hk; rfl
  | cons h₁ _ ih => exact fun k hk => (ih k hk).trans (h₁.2 k hk)

theorem lift_prefixDrop_strict {n : ℕ} {P Q R S : Partition n} {k : ℕ}
    (hPQ : StrictlyDominates P Q) (hPR : PrefixDrop P R k) (hQS : PrefixDrop Q S k) :
    StrictlyDominates R S := by
  constructor
  · intro he
    apply hPQ.1
    apply rowPrefix_injective
    intro j hj
    have hP := hPR j hj
    have hQ := hQS j hj
    rw [he] at hP
    omega
  · intro j hj
    have hP := hPR j hj
    have hQ := hQS j hj
    have hh := hPQ.2 j hj
    omega

theorem chain_remove_first_drop {n L : ℕ} {P Q : Partition n}
    (h : Descending L P Q) {k : ℕ} (hCan : CanLower P k)
    (hSlack : rowPrefix Q k < rowPrefix P k) {R : Partition n}
    (hDrop : PrefixDrop P R k) :
    ∃ M : ℕ, L ≤ M + 1 ∧ Descending M R Q := by
  induction h generalizing R with
  | nil => exact (Nat.lt_irrefl _ hSlack).elim
  | @cons L P X Q hPX hXQ ih =>
    have hk := hCan.2.1.le
    have hX := hPX.2 k hk
    by_cases he : rowPrefix X k = rowPrefix P k
    · have hCanX := canLower_of_below_at_same_prefix hCan hPX.2 he.symm
      obtain ⟨S,hS⟩ := exists_prefixDrop hCanX
      have hSlackX : rowPrefix Q k < rowPrefix X k := he ▸ hSlack
      obtain ⟨M,hM,hTail⟩ := ih hCanX hSlackX hS
      exact ⟨M+1,by omega,StepChain.cons (lift_prefixDrop_strict hPX hDrop hS) hTail⟩
    · have hXR : Below X R := by
        intro j hj
        have h₁ := hPX.2 j hj
        have h₂ := hDrop j hj
        by_cases hjk : j = k
        · subst j
          simp only [if_true] at h₂
          omega
        · simp only [hjk,if_false] at h₂
          omega
      by_cases hEq : R = X
      · subst R
        exact ⟨L,le_rfl,hXQ⟩
      · exact ⟨L+1,by omega,StepChain.cons ⟨hEq,hXR⟩ hXQ⟩


end OMA.S_mo_347261

namespace OMA.S_mo_347261

open Finset

theorem rowPrefix_le_total {n : ℕ} (P : Partition n) (k : ℕ) : rowPrefix P k ≤ n := by
  calc
    rowPrefix P k ≤ ∑ i : Fin n, P.val i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = n := P.property.2

theorem rowPrefix_ge_part {n : ℕ} (P : Partition n) (k : ℕ) (i : Fin n) (hi : i.val < k) :
    P.val i ≤ rowPrefix P k := single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _,hi⟩)

theorem rowPrefix_eq_total_of_zero_part {n : ℕ} (P : Partition n) {i : Fin n}
    (hi : P.val i = 0) : rowPrefix P i.val = n := by
  calc
    rowPrefix P i.val = ∑ j : Fin n, P.val j :=
      sum_subset (subset_univ _) fun j _ hj => by
        have hij : i.val ≤ j.val := by simpa using hj
        exact Nat.eq_zero_of_le_zero (hi ▸ P.property.1 (show i ≤ j from hij))
    _ = n := P.property.2

theorem canLower_iff_gap {n k : ℕ} (P : Partition n) (hk₀ : 0 < k) (hk₁ : k < n) :
    CanLower P k ↔ P.val ⟨k,hk₁⟩ + 2 ≤ P.val ⟨k-1,by omega⟩ := by
  constructor
  · rintro ⟨_,_,hGap⟩
    have hLeft := rowPrefix_succ P (show k - 1 < n by omega)
    have hRight := rowPrefix_succ P hk₁
    rw [show k - 1 + 1 = k by omega] at hLeft
    omega
  · intro hGap
    have hLeft := rowPrefix_succ P (show k - 1 < n by omega)
    have hRight := rowPrefix_succ P hk₁
    rw [show k - 1 + 1 = k by omega] at hLeft
    exact ⟨hk₀,hk₁,by omega⟩

theorem earliest_max_gap {n : ℕ} {P Q : Partition n} (h : StrictlyDominates P Q) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ rowPrefix Q k < rowPrefix P k ∧
      (rowPrefix P (k-1) - rowPrefix Q (k-1)) < rowPrefix P k - rowPrefix Q k ∧
      (rowPrefix P (k+1) - rowPrefix Q (k+1)) ≤ rowPrefix P k - rowPrefix Q k := by
  classical
  let gap (i : ℕ) := rowPrefix P i - rowPrefix Q i
  obtain ⟨m,hm,hMax⟩ := exists_max_image (range (n+1)) gap ⟨0,mem_range.mpr (by omega)⟩
  have hAt (i : ℕ) (hi : i ≤ n) : gap i ≤ gap m := hMax i (mem_range.mpr (by omega))
  have hEx : ∃ i : ℕ, i ≤ n ∧ gap i = gap m := ⟨m,by have := mem_range.mp hm; omega,rfl⟩
  let k := Nat.find hEx
  have hBest := Nat.find_spec hEx
  change k ≤ n ∧ gap k = gap m at hBest
  have hPosM : 0 < gap m := by
    by_contra! h₀
    apply h.1
    apply rowPrefix_injective
    intro i hi
    have h₁ := hAt i hi
    have h₂ := h.2 i hi
    dsimp [gap] at *
    omega
  have hPos : 0 < gap k := hBest.2 ▸ hPosM
  have hk₀ : 0 < k := by
    by_contra! hz
    have he : k = 0 := Nat.eq_zero_of_le_zero hz
    simp [gap,he] at hPos
  have hk₁ : k < n := by
    by_contra! hz
    have he : k = n := le_antisymm hBest.1 hz
    simp [gap,he] at hPos
  have hPrev : gap (k-1) < gap k := by
    have hl := hAt (k-1) (by omega)
    by_contra! he
    have hh : gap (k-1) = gap m := by omega
    exact Nat.find_min hEx (show k-1 < k by omega) ⟨by omega,hh⟩
  refine ⟨k,hk₀,hk₁,?_,hPrev,?_⟩
  · dsimp [gap] at hPos
    omega
  · exact (hAt (k+1) (by omega)).trans_eq hBest.2.symm

theorem gap_of_two_equal_rows {n a : ℕ} (Q : Partition n) (ha₀ : 0 < a) (ha₁ : a < n)
    {i j : Fin n} (hne : i ≠ j) (hi : Q.val i = a) (hj : Q.val j = a) :
    CanLower (transposePartition Q) a := by
  apply (canLower_iff_gap _ ha₀ ha₁).2
  change columnLength Q ⟨a,ha₁⟩ + 2 ≤ columnLength Q ⟨a-1,by omega⟩
  let S := univ.filter fun r : Fin n => a < Q.val r
  let T := univ.filter fun r : Fin n => a - 1 < Q.val r
  have hSub : insert i (insert j S) ⊆ T := by
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    rcases mem_insert.mp hr with rfl | hr
    · exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    exact mem_filter.mpr ⟨mem_univ _,by have hh := (mem_filter.mp hr).2; omega⟩
  have hiS : i ∉ insert j S := by simp [S,hne,hi]
  have hjS : j ∉ S := by simp [S,hj]
  have hCard := card_le_card hSub
  rw [card_insert_of_notMem hiS,card_insert_of_notMem hjS] at hCard
  exact hCard

theorem horizontal_at_one_end {n : ℕ} {P Q : Partition n} (h : StrictlyDominates P Q) :
    (∃ k, CanLower P k ∧ rowPrefix Q k < rowPrefix P k) ∨
      (∃ a, CanLower (transposePartition Q) a ∧
        rowPrefix (transposePartition P) a < rowPrefix (transposePartition Q) a) := by
  classical
  by_cases hTop : ∃ k, CanLower P k ∧ rowPrefix Q k < rowPrefix P k
  · exact Or.inl hTop
  right
  obtain ⟨k,hk₀,hk₁,hSlack,hPrev,hNext⟩ := earliest_max_gap h
  let i : Fin n := ⟨k-1,by omega⟩
  let j : Fin n := ⟨k,hk₁⟩
  have hPrevQP := h.2 (k-1) (by omega)
  have hNextQP := h.2 (k+1) (by omega)
  have hTopNo : ¬CanLower P k := fun hg => hTop ⟨k,hg,hSlack⟩
  have hTopGap : 2 * (rowPrefix P k : ℤ) ≤ (rowPrefix P (k-1) : ℤ) + rowPrefix P (k+1) + 1 := by
    have hh : ¬ ((rowPrefix P (k-1) : ℤ) + rowPrefix P (k+1) + 2 ≤ 2 * (rowPrefix P k : ℤ)) :=
      fun hh => hTopNo ⟨hk₀,hk₁,hh⟩
    omega
  have hL := rowPrefix_succ Q i.isLt
  change rowPrefix Q (k-1+1) = rowPrefix Q (k-1) + Q.val i at hL
  rw [show k - 1 + 1 = k by omega] at hL
  have hR := rowPrefix_succ Q j.isLt
  change rowPrefix Q (k+1) = rowPrefix Q k + Q.val j at hR
  have hAnti : Q.val j ≤ Q.val i := Q.property.1 (show i.val ≤ j.val by dsimp [i,j]; omega)
  have hEq : Q.val i = Q.val j := by omega
  let a := Q.val j
  have hAi : Q.val i = a := hEq
  have hAj : Q.val j = a := rfl
  have ha₀ : 0 < a := by
    by_contra! hh
    have hZero : Q.val j = 0 := Nat.eq_zero_of_le_zero hh
    have hFull := rowPrefix_eq_total_of_zero_part Q hZero
    have hBound := rowPrefix_le_total P k
    change rowPrefix Q k = n at hFull
    omega
  have ha₁ : a < n := by
    have hPart := rowPrefix_ge_part Q k i (by change k-1 < k; omega)
    have hBound := rowPrefix_le_total Q (k+1)
    omega
  have hne : i ≠ j := by
    intro he
    have hh := congrArg Fin.val he
    change k - 1 = k at hh
    omega
  have hLower := gap_of_two_equal_rows Q ha₀ ha₁ hne hAi hAj
  have hQ := conjugate_prefix_eq_at_cut Q ha₁.le hk₁.le
    (fun r hr => hAi ▸ Q.property.1 (show r.val ≤ i.val by change r.val ≤ k-1; omega))
    (fun r hr => hAj ▸ Q.property.1 (show j.val ≤ r.val from hr))
  have hP := conjugate_prefix_bound P ha₁.le hk₁.le
  exact ⟨a,hLower,by omega⟩


end OMA.S_mo_347261

namespace OMA.S_mo_347261

open Finset

theorem StepChain.toFin {α : Type*} {r : α → α → Prop} {L : ℕ} {P Q : α}
    (h : StepChain r L P Q) :
    ∃ c : Fin (L+1) → α, c 0 = P ∧ c (Fin.last L) = Q ∧
      ∀ i : Fin L, r (c i.castSucc) (c i.succ) := by
  induction h with
  | nil P =>
    exact ⟨fun _ => P,rfl,rfl,Fin.elim0⟩
  | @cons L P M Q hEdge _ ih =>
    obtain ⟨c,hc₀,hcN,hc⟩ := ih
    refine ⟨Fin.cases P c,rfl,?_,?_⟩
    · simpa only [← Fin.succ_last,Fin.cases_succ] using hcN
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change r P (c 0)
        simpa [hc₀] using hEdge
      · simpa only [← Fin.succ_castSucc,Fin.cases_succ] using hc j

theorem assemble_HV {n a b : ℕ} {P R Q : Partition n}
    (h : StepChain IsHStep a P R) (v : StepChain IsVStep b R Q) :
    ∃ K : ℕ, K = a + b ∧ ∃ d : Fin (K+1) → Partition n,
      d 0 = P ∧ d (Fin.last K) = Q ∧ IsHVChain d := by
  induction h with
  | nil R =>
    obtain ⟨c,hc₀,hcN,hc⟩ := v.toFin
    exact ⟨b,by simp,c,hc₀,hcN,0,Nat.zero_le _,by simpa using hc⟩
  | @cons a P M R hEdge _ ih =>
    obtain ⟨K,hK,c,hc₀,hcN,t,ht,hStep⟩ := ih v
    refine ⟨K+1,by omega,Fin.cases P c,rfl,?_,t+1,by omega,?_⟩
    · simpa only [← Fin.succ_last,Fin.cases_succ] using hcN
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change (if 0 < t+1 then IsHStep P (c 0) else IsVStep P (c 0))
        simpa [hc₀] using hEdge
      · simpa only [Fin.val_succ, Nat.add_lt_add_iff_right, ← Fin.succ_castSucc, Fin.cases_succ]
          using hStep j

def prefixScore {n : ℕ} (P : Partition n) : ℕ :=
  ∑ k ∈ range (n+1), rowPrefix P k

theorem prefixScore_le {n : ℕ} {P Q : Partition n} (h : Below Q P) :
    prefixScore Q ≤ prefixScore P :=
  sum_le_sum fun k hk => h k (by have := mem_range.mp hk; omega)

theorem prefixScore_lt {n : ℕ} {P Q : Partition n} (h : StrictlyDominates P Q) :
    prefixScore Q < prefixScore P := by
  classical
  have hex : ∃ k ≤ n, rowPrefix Q k < rowPrefix P k := by
    by_contra! he
    exact h.1 (below_antisymm (fun k hk => he k hk) h.2)
  obtain ⟨k,hk,hklt⟩ := hex
  apply sum_lt_sum
  · exact fun j hj => h.2 j (by have := mem_range.mp hj; omega)
  · exact ⟨k,mem_range.mpr (by omega),hklt⟩

theorem descend_eq_length_zero {n L : ℕ} {P Q : Partition n}
    (h : Descending L P Q) (he : P = Q) : L = 0 := by
  cases h with
  | nil => rfl
  | cons hEdge tail =>
    have hh := below_of_chain tail
    rw [← he] at hh
    exact (hEdge.1 (below_antisymm hh hEdge.2)).elim

theorem hvPaths {n : ℕ} (P Q : Partition n) (L : ℕ) (h : Descending L P Q) :
    ∃ (a b : ℕ) (R : Partition n), L ≤ a + b ∧
      StepChain IsHStep a P R ∧ StepChain IsVStep b R Q := by
  classical
  by_cases he : P = Q
  · have hL := descend_eq_length_zero h he
    subst Q
    exact ⟨0,0,P,by omega,.nil _,.nil _⟩
  have hPQ : StrictlyDominates P Q := ⟨he,below_of_chain h⟩
  rcases horizontal_at_one_end hPQ with ⟨k,hCan,hSlack⟩ | ⟨k,hCan,hSlack⟩
  · obtain ⟨S,hDrop⟩ := exists_prefixDrop hCan
    have hStep := isHStep_of_prefixDrop hCan.1 hCan.2.1 hDrop
    obtain ⟨M,hM,hChain⟩ := chain_remove_first_drop h hCan hSlack hDrop
    have hDecrease : prefixScore S - prefixScore Q < prefixScore P - prefixScore Q := by
      have h₁ := prefixScore_lt hStep.1.1
      have h₂ := prefixScore_le (below_of_chain hChain)
      omega
    obtain ⟨a,b,R,hLength,hHs,hVs⟩ := hvPaths S Q M hChain
    exact ⟨a+1,b,R,by omega,.cons hStep hHs,hVs⟩
  · obtain ⟨S,hDrop⟩ := exists_prefixDrop hCan
    have hStep := isHStep_of_prefixDrop hCan.1 hCan.2.1 hDrop
    have hDual : Descending L (transposePartition Q) (transposePartition P) :=
      h.reverse_map transposePartition (fun _ _ e => transpose_reverses_strict e)
    obtain ⟨M,hM,hChain⟩ := chain_remove_first_drop hDual hCan hSlack hDrop
    have hChain' : Descending M P (transposePartition S) := by
      simpa only [transpose_involutive] using
        hChain.reverse_map (s := StrictlyDominates) transposePartition (fun _ _ e => transpose_reverses_strict e)
    have hStep' : IsVStep (transposePartition S) Q := by
      simpa only [transpose_involutive] using transpose_hStep_vStep hStep
    have hDecrease : prefixScore P - prefixScore (transposePartition S) < prefixScore P - prefixScore Q := by
      have h₁ := prefixScore_lt hStep'.1.1
      have h₂ := prefixScore_le (below_of_chain hChain')
      omega
    obtain ⟨a,b,R,hLength,hHs,hVs⟩ := hvPaths P (transposePartition S) M hChain'
    exact ⟨a,b+1,R,by omega,hHs,hVs.snoc hStep'⟩
termination_by prefixScore P - prefixScore Q

theorem hv_chain_longer (n L : ℕ) (c : Fin (L+1) → Partition n)
    (h : ∀ i : Fin L, StrictlyDominates (c i.castSucc) (c i.succ)) :
    ∃ (K : ℕ) (d : Fin (K+1) → Partition n),
      L ≤ K ∧ d 0 = c 0 ∧ d (Fin.last K) = c (Fin.last L) ∧ IsHVChain d := by
  obtain ⟨a,b,R,hLength,hHs,hVs⟩ := hvPaths (c 0) (c (Fin.last L)) L (StepChain.fromFin c h)
  obtain ⟨K,rfl,d,hFirst,hLast,hHV⟩ := assemble_HV hHs hVs
  exact ⟨a+b,d,hLength,hFirst,hLast,hHV⟩


end OMA.S_mo_347261

namespace OMA.S_mo_347261

private def padded (xs : List ℕ) (i : Fin 14) : ℕ := (xs[i.val]?).getD 0

private def rowsA : Partition 14 := ⟨padded [5,4,3,2], by
  change ∀ i j : Fin 14, i ≤ j → _
  decide, by decide⟩

private def rowsB : Partition 14 := ⟨padded [4,4,4,2], by
  change ∀ i j : Fin 14, i ≤ j → _
  decide, by decide⟩

private def rowsC : Partition 14 := ⟨padded [4,4,3,3], by
  change ∀ i j : Fin 14, i ≤ j → _
  decide, by decide⟩

private def rowsD : Partition 14 := ⟨padded [4,4,3,2,1], by
  change ∀ i j : Fin 14, i ≤ j → _
  decide, by decide⟩

private theorem transpose_rowsA : transposePartition rowsA = rowsD := by
  apply Subtype.ext
  apply funext
  exact (show ∀ i : Fin 14, columnLength rowsA i = rowsD.val i by decide)

private theorem transpose_rowsB : transposePartition rowsB = rowsC := by
  apply Subtype.ext
  apply funext
  exact (show ∀ i : Fin 14, columnLength rowsB i = rowsC.val i by decide)

private theorem transpose_rowsC : transposePartition rowsC = rowsB := by
  rw [← transpose_rowsB, transpose_involutive]

private theorem transpose_rowsD : transposePartition rowsD = rowsA := by
  rw [← transpose_rowsA, transpose_involutive]

private theorem horizontal_rowsBC : IsHStep rowsB rowsC := by
  have h : ∀ j : Fin 15, (rowPrefix rowsC j.val : ℤ) = (rowPrefix rowsB j.val : ℤ) -
      (if j.val = 3 then 1 else 0) := by decide
  exact isHStep_of_prefixDrop (k := 3) (by decide) (by decide)
    (fun j hj => h ⟨j,by omega⟩)

private theorem horizontal_rowsCD : IsHStep rowsC rowsD := by
  have h : ∀ j : Fin 15, (rowPrefix rowsD j.val : ℤ) = (rowPrefix rowsC j.val : ℤ) -
      (if j.val = 4 then 1 else 0) := by decide
  exact isHStep_of_prefixDrop (k := 4) (by decide) (by decide)
    (fun j hj => h ⟨j,by omega⟩)

private theorem not_horizontal_rowsAB : ¬ IsHStep rowsA rowsB := by
  have h : ¬ ∃ i j : Fin 14, j.val = i.val + 1 ∧
      ∀ a : Fin 14, (rowsB.val a : ℤ) =
        (rowsA.val a : ℤ) - (if a = i then 1 else 0) + (if a = j then 1 else 0) := by decide
  exact fun hh => h hh.2

theorem transpose_vStep_hStep {n : ℕ} {P Q : Partition n} (h : IsVStep P Q) :
    IsHStep (transposePartition Q) (transposePartition P) := by
  obtain ⟨hc,i,j,hij,hRows⟩ := h
  refine ⟨transpose_reverses_covers hc,i,j,hij,?_⟩
  intro a
  simp only [transpose_value]
  rw [hRows]
  omega

theorem three_cover_example :
    ∃ a b c d : Partition 14,
      HasRows a [5,4,3,2] ∧ HasRows b [4,4,4,2] ∧
      HasRows c [4,4,3,3] ∧ HasRows d [4,4,3,2,1] ∧
      IsVStep a b ∧ ¬ IsHStep a b ∧ IsHStep b c ∧ IsVStep b c ∧
      IsHStep c d ∧ ¬ IsVStep c d := by
  refine ⟨rowsA,rowsB,rowsC,rowsD,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,
    ?_,not_horizontal_rowsAB,horizontal_rowsBC,?_,horizontal_rowsCD,?_⟩
  · simpa only [transpose_rowsD,transpose_rowsC] using transpose_hStep_vStep horizontal_rowsCD
  · simpa only [transpose_rowsC,transpose_rowsB] using transpose_hStep_vStep horizontal_rowsBC
  · intro he
    exact not_horizontal_rowsAB (by
      simpa only [transpose_rowsD,transpose_rowsC] using transpose_vStep_hStep he)


end OMA.S_mo_347261

theorem OMA.solution : type_of% @OMA.S_mo_347261.main :=
  ⟨OMA.S_mo_347261.hv_chain_longer, OMA.S_mo_347261.three_cover_example⟩
