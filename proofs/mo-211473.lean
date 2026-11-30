import OMAStatements.S_mo_211473

namespace BalancedPrefixProgress

open scoped BigOperators

abbrev Word (n : ℕ) := Fin n → Bool

def splitWord (a b : ℕ) : Word (a + b) ≃ Word a × Word b where
  toFun w := (fun i => w (Fin.castAdd b i), fun j => w (Fin.natAdd a j))
  invFun v := Fin.addCases v.1 v.2
  left_inv w := funext (Fin.addCases_castAdd_natAdd w)
  right_inv v := by obtain ⟨u, w⟩ := v; simp

noncomputable def events {n : ℕ} (E : Word n → Prop) : Finset (Word n) := by
  classical exact Finset.univ.filter E

@[simp] theorem mem_events {n : ℕ} (E : Word n → Prop) (w : Word n) :
    w ∈ events E ↔ E w := by
  classical
  simp [events]

noncomputable def eventCount {n : ℕ} (E : Word n → Prop) : ℕ := (events E).card

noncomputable def mass {n : ℕ} (E : Word n → Prop) : ℚ :=
  (eventCount E : ℚ) / (2 : ℚ) ^ n

theorem mass_nonneg {n : ℕ} (E : Word n → Prop) : 0 ≤ mass E := by
  unfold mass
  positivity

theorem mass_prod {a b : ℕ} (P : Word a → Prop) (Q : Word b → Prop) :
    mass (fun w => P ((splitWord a b w).1) ∧ Q ((splitWord a b w).2)) =
      mass P * mass Q := by
  classical
  let S : Finset (Word a) := events P
  let T : Finset (Word b) := events Q
  have count_prod :
      eventCount (fun w => P ((splitWord a b w).1) ∧ Q ((splitWord a b w).2)) =
        (eventCount P) * (eventCount Q) := by
    change (events _).card = S.card * T.card
    rw [← Finset.card_product]
    exact Finset.card_bijective (splitWord a b) (splitWord a b).bijective (by simp [S, T])
  rw [mass, count_prod, Nat.cast_mul, pow_add]
  exact (div_mul_div_comm _ _ _ _).symm

def onesBefore {n : ℕ} (w : Word n) (s : ℕ) : ℕ :=
  ∑ i : Fin n, if i.val < s ∧ w i = true then 1 else 0

def balanced {n : ℕ} (w : Word n) (s : ℕ) : Prop :=
  onesBefore w (2 * s) = s

theorem balanced_original {N : ℕ} (w : Word (2 * N)) (s : ℕ) :
    balanced w s ↔ OMA.S_mo_211473.BalancedAt w s := by
  unfold balanced onesBefore OMA.S_mo_211473.BalancedAt
  rw [Finset.sum_boole]
  rfl

theorem onesBefore_split {a b : ℕ} (w : Word (a + b)) (s : ℕ) :
    onesBefore w s =
      onesBefore ((splitWord a b w).1) s +
        onesBefore ((splitWord a b w).2) (s - a) := by
  unfold onesBefore
  rw [← Equiv.sum_comp (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b)), Fintype.sum_sum_type]
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, splitWord]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change (if a + j.val < s ∧ w (Fin.natAdd a j) = true then (1 : ℕ) else 0) =
    (if j.val < s - a ∧ w (Fin.natAdd a j) = true then 1 else 0)
  have h : a + j.val < s ↔ j.val < s - a := by omega
  exact if_congr (and_congr_left' h) rfl rfl

theorem onesBefore_zero {a : ℕ} (w : Word a) : onesBefore w 0 = 0 := by
  simp [onesBefore]

theorem onesBefore_pastEnd {a : ℕ} (w : Word a) {s : ℕ} (hs : a ≤ s) :
    onesBefore w s = onesBefore w a := by
  unfold onesBefore
  apply Finset.sum_congr rfl
  intro i _
  simp only [lt_of_lt_of_le i.isLt hs, i.isLt, true_and]

theorem mass_true (n : ℕ) : mass (fun _ : Word n => True) = 1 := by
  classical
  have h : events (fun _ : Word n => True) = Finset.univ := by ext w; simp
  simp [mass, eventCount, h]

theorem mass_disjoint_family {n : ℕ} {ι : Type} [Fintype ι]
    (P : ι → Word n → Prop)
    (disj : ∀ w i j, P i w → P j w → i = j) :
    mass (fun w => ∃ i, P i w) = ∑ i, mass (P i) := by
  classical
  have hcount :
      eventCount (fun w => ∃ i, P i w) = ∑ i, eventCount (P i) := by
    let E : ι → Finset (Word n) := fun i => events (P i)
    have hUnion :
        events (fun w => ∃ i, P i w) = Finset.univ.biUnion E := by
      ext w
      simp [E]
    unfold eventCount
    rw [hUnion, Finset.card_biUnion]
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr (fun w hi hj => hij
      (disj w i j ((mem_events _ _).mp hi) ((mem_events _ _).mp hj)))
  simp only [mass, hcount, Nat.cast_sum, Finset.sum_div]

theorem mass_compl {n : ℕ} (P : Word n → Prop) :
    mass P + mass (fun w => ¬ P w) = 1 := by
  classical
  have hUnion : events P ∪ events (fun w => ¬ P w) = Finset.univ := by
    ext w
    simp [em]
  have hdisj : Disjoint (events P) (events (fun w => ¬ P w)) :=
    Finset.disjoint_left.mpr (fun w h₁ h₂ => ((mem_events _ _).mp h₂) ((mem_events _ _).mp h₁))
  have hcount : eventCount P + eventCount (fun w => ¬ P w) = (Finset.univ : Finset (Word n)).card := by
    unfold eventCount
    rw [← Finset.card_union_of_disjoint hdisj, hUnion]
  unfold mass
  rw [← add_div, ← Nat.cast_add, hcount]
  simp

def First {n k : ℕ} (t : Fin k → ℕ) (i : Fin k) (w : Word n) : Prop :=
  balanced w (t i) ∧ ∀ j < i, ¬ balanced w (t j)

def Last {n k : ℕ} (t : Fin k → ℕ) (i : Fin k) (w : Word n) : Prop :=
  balanced w (t i) ∧ ∀ j > i, ¬ balanced w (t j)

theorem mass_first {n k : ℕ} (t : Fin k → ℕ) :
    mass (fun w : Word n => ∃ i, balanced w (t i)) = ∑ i, mass (First (n := n) t i) := by
  classical
  rw [← mass_disjoint_family (First (n := n) t)]
  · apply congrArg mass
    funext w
    apply propext
    constructor
    · rintro ⟨i, hi⟩
      let candidates : Finset (Fin k) := Finset.univ.filter fun j => balanced w (t j)
      have h : candidates.Nonempty := ⟨i, by simpa [candidates]⟩
      have hm := Finset.min'_mem candidates h
      refine ⟨candidates.min' h, (Finset.mem_filter.mp hm).2, ?_⟩
      intro j hj hbal
      exact (not_le_of_gt hj) (Finset.min'_le _ _ (by simp [candidates, hbal]))
    · exact fun ⟨i, h⟩ => ⟨i, h.1⟩
  · intro w i j hi hj
    rcases lt_trichotomy i j with a | a | a
    · exact (hj.2 i a hi.1).elim
    · exact a
    · exact (hi.2 j a hj.1).elim

theorem mass_last {n k : ℕ} (t : Fin k → ℕ) :
    mass (fun w : Word n => ∃ i, balanced w (t i)) = ∑ i, mass (Last (n := n) t i) := by
  classical
  rw [← mass_disjoint_family (Last (n := n) t)]
  · apply congrArg mass
    funext w
    apply propext
    constructor
    · rintro ⟨i, hi⟩
      let candidates : Finset (Fin k) := Finset.univ.filter fun j => balanced w (t j)
      have h : candidates.Nonempty := ⟨i, by simpa [candidates]⟩
      have hm := Finset.max'_mem candidates h
      refine ⟨candidates.max' h, (Finset.mem_filter.mp hm).2, ?_⟩
      intro j hj hbal
      exact (not_le_of_gt hj) (Finset.le_max' _ _ (by simp [candidates, hbal]))
    · exact fun ⟨i, h⟩ => ⟨i, h.1⟩
  · intro w i j hi hj
    rcases lt_trichotomy i j with a | a | a
    · exact (hi.2 j a hj.1).elim
    · exact a
    · exact (hj.2 i a hi.1).elim

def castWord {n m : ℕ} (h : n = m) : Word n ≃ Word m := by
  subst m
  exact Equiv.refl _

theorem mass_cast {n m : ℕ} (h : n = m) (P : Word m → Prop) :
    mass (fun w => P (castWord h w)) = mass P := by
  subst m
  rfl

theorem onesBefore_cast {n m : ℕ} (h : n = m) (w : Word n) (u : ℕ) :
    onesBefore (castWord h w) u = onesBefore w u := by
  subst m
  rfl

def splitAt {N s : ℕ} (hs : s ≤ N) :
    Word (2 * N) ≃ Word (2 * s) × Word (2 * (N - s)) :=
  (castWord (by omega : 2 * N = 2 * s + 2 * (N - s))).trans (splitWord _ _)

theorem mass_splitAt {N s : ℕ} (hs : s ≤ N)
    (P : Word (2 * s) → Prop) (Q : Word (2 * (N - s)) → Prop) :
    mass (fun w => P ((splitAt hs w).1) ∧ Q ((splitAt hs w).2)) = mass P * mass Q := by
  unfold splitAt
  simp only [Equiv.trans_apply]
  exact (mass_cast (by omega : 2 * N = 2 * s + 2 * (N - s))
    (fun u => P (splitWord _ _ u).1 ∧ Q (splitWord _ _ u).2)).trans (mass_prod P Q)

theorem onesBefore_splitAt {N s : ℕ} (hs : s ≤ N) (w : Word (2 * N)) (u : ℕ) :
    onesBefore w u =
      onesBefore ((splitAt hs w).1) u +
        onesBefore ((splitAt hs w).2) (u - 2 * s) := by
  let h : 2 * N = 2 * s + 2 * (N - s) := by omega
  calc
    onesBefore w u = onesBefore (castWord h w) u := (onesBefore_cast h w u).symm
    _ = _ := onesBefore_split _ _

theorem balanced_before {N s : ℕ} (hs : s ≤ N)
    (w : Word (2 * N)) {u : ℕ} (hu : u ≤ s) :
    balanced w u ↔ balanced (splitAt hs w).1 u := by
  unfold balanced
  rw [onesBefore_splitAt hs w, show 2 * u - 2 * s = 0 by omega, onesBefore_zero, add_zero]

theorem balanced_after {N s : ℕ} (hs : s ≤ N)
    (w : Word (2 * N)) (hb : balanced w s) {u : ℕ} (hu : s ≤ u) :
    balanced w u ↔ balanced (splitAt hs w).2 (u - s) := by
  have hb' := (balanced_before hs w (le_refl s)).mp hb
  unfold balanced at hb' ⊢
  rw [onesBefore_splitAt hs w, onesBefore_pastEnd _ (show 2 * s ≤ 2 * u by omega),
    hb', show 2 * u - 2 * s = 2 * (u - s) by omega]
  omega

def positions {n : ℕ} (w : Word n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => w i = true)

theorem balanced_card_positions (n : ℕ) (w : Word (2 * n)) :
    balanced w n ↔ (positions w).card = n := by
  unfold balanced onesBefore positions
  simp only [Finset.sum_boole, Fin.isLt, true_and, Nat.cast_id]

theorem eventCount_balanced (n : ℕ) :
    eventCount (fun w : Word (2 * n) => balanced w n) = Nat.centralBinom n := by
  classical
  calc
    eventCount (fun w : Word (2 * n) => balanced w n) =
        ((Finset.univ : Finset (Fin (2 * n))).powersetCard n).card := by
      unfold eventCount
      apply Finset.card_bij' (fun w _ => positions w) (fun xs _ i => decide (i ∈ xs))
      · intro w hw
        simp [Finset.mem_powersetCard, ← balanced_card_positions, (mem_events _ _).mp hw]
      · intro xs hx
        rw [mem_events, balanced_card_positions]
        have eq : positions (fun i => decide (i ∈ xs)) = xs := by
          ext i
          simp [positions]
        rw [eq]
        exact (Finset.mem_powersetCard.mp hx).2
      · intro w _
        funext i
        cases h : w i <;> simp [positions, h]
      · intro xs _ 
        ext i
        simp [positions]
    _ = Nat.centralBinom n := by
      simp [Finset.card_powersetCard, Nat.centralBinom_eq_two_mul_choose]

noncomputable def returnProb (n : ℕ) : ℚ :=
  (Nat.centralBinom n : ℚ) / (4 : ℚ) ^ n

theorem returnProb_zero : returnProb 0 = 1 := by simp [returnProb]

theorem returnProb_nonneg (n : ℕ) : 0 ≤ returnProb n := by unfold returnProb; positivity

theorem mass_balanced {N s : ℕ} (hs : s ≤ N) :
    mass (fun w : Word (2 * N) => balanced w s) = returnProb s := by
  have replaceEvent :
      (fun w : Word (2 * N) => balanced w s) =
        fun w => balanced (splitAt hs w).1 s ∧ True := by
    funext w
    apply propext
    simp only [and_true]
    exact balanced_before hs w (le_refl s)
  rw [replaceEvent, mass_splitAt hs (fun w => balanced w s) (fun _ => True),
    mass_true, mul_one, mass, eventCount_balanced]
  dsimp [returnProb]
  congr 1
  rw [pow_mul]
  norm_num

theorem returnProb_antitone : Antitone returnProb := by
  apply antitone_nat_of_succ_le
  intro n
  have rel : ((n : ℚ) + 1) * (Nat.centralBinom (n + 1) : ℚ) =
      2 * (2 * (n : ℚ) + 1) * (Nat.centralBinom n : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have cpos : 0 < (n : ℚ) + 1 := by positivity
  have h : (Nat.centralBinom (n + 1) : ℚ) ≤ 4 * (Nat.centralBinom n : ℚ) := by
    apply (mul_le_mul_iff_of_pos_left cpos).mp
    rw [rel]
    calc
      _ ≤ (4 * ((n : ℚ) + 1)) * (Nat.centralBinom n : ℚ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  unfold returnProb
  rw [pow_succ]
  calc
    _ ≤ 4 * (Nat.centralBinom n : ℚ) / (4 ^ n * 4) :=
      div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by ring

theorem first_before {N k : ℕ} {t : Fin k → ℕ} (ht : Monotone t)
    (i : Fin k) (hi : t i ≤ N) (w : Word (2 * N)) :
    First t i w ↔ First t i (splitAt hi w).1 := by
  unfold First
  constructor
  · rintro ⟨h, hprev⟩
    refine ⟨(balanced_before hi w le_rfl).mp h, ?_⟩
    intro j hj hb
    exact hprev j hj ((balanced_before hi w (ht hj.le)).mpr hb)
  · rintro ⟨h, hprev⟩
    refine ⟨(balanced_before hi w le_rfl).mpr h, ?_⟩
    intro j hj hb
    exact hprev j hj ((balanced_before hi w (ht hj.le)).mp hb)

theorem mass_first_before {N k : ℕ} {t : Fin k → ℕ} (ht : Monotone t)
    (i : Fin k) (hi : t i ≤ N) :
    mass (First (n := 2 * N) t i) = mass (First (n := 2 * t i) t i) := by
  have eq : First (n := 2 * N) t i =
      fun w => First t i (splitAt hi w).1 ∧ True := by
    funext w
    apply propext
    simp only [and_true]
    exact first_before ht i hi w
  rw [eq, mass_splitAt hi (First t i) (fun _ => True), mass_true, mul_one]

theorem mass_first_joint {N k : ℕ} {t : Fin k → ℕ} (ht : Monotone t)
    {i j : Fin k} (hij : i ≤ j) (hj : t j ≤ N) :
    mass (fun w : Word (2 * N) => First t i w ∧ balanced w (t j)) =
      mass (First (n := 2 * N) t i) * returnProb (t j - t i) := by
  have hi : t i ≤ N := (ht hij).trans hj
  have eventEq : (fun w : Word (2 * N) => First t i w ∧ balanced w (t j)) =
      (fun w => First t i (splitAt hi w).1 ∧ balanced (splitAt hi w).2 (t j - t i)) := by
    funext w
    apply propext
    constructor
    · rintro ⟨h, b⟩
      exact ⟨(first_before ht i hi w).mp h, (balanced_after hi w h.1 (ht hij)).mp b⟩
    · rintro ⟨h, b⟩
      have hx := (first_before ht i hi w).mpr h
      exact ⟨hx, (balanced_after hi w hx.1 (ht hij)).mpr b⟩
  rw [eventEq, mass_splitAt hi (First t i) (fun w => balanced w (t j - t i)),
    ← mass_first_before ht i hi, mass_balanced (show t j - t i ≤ N - t i by omega)]

noncomputable def avoids {k : ℕ} (N : ℕ) (t : Fin k → ℕ) (i : Fin k) : ℚ :=
  mass (fun w : Word (2 * (N - t i)) => ∀ j > i, ¬ balanced w (t j - t i))

theorem mass_last_joint {N k : ℕ} {t : Fin k → ℕ} (ht : Monotone t)
    (i : Fin k) (hi : t i ≤ N) :
    mass (Last (n := 2 * N) t i) = returnProb (t i) * avoids N t i := by
  have eventEq : Last (n := 2 * N) t i =
      (fun w => balanced (splitAt hi w).1 (t i) ∧
        ∀ j > i, ¬ balanced (splitAt hi w).2 (t j - t i)) := by
    funext w
    apply propext
    constructor
    · rintro ⟨b, h⟩
      refine ⟨(balanced_before hi w le_rfl).mp b, ?_⟩
      intro j hj hbal
      exact h j hj ((balanced_after hi w b (ht hj.le)).mpr hbal)
    · rintro ⟨b, h⟩
      have hb := (balanced_before hi w le_rfl).mpr b
      refine ⟨hb, ?_⟩
      intro j hj hbal
      exact h j hj ((balanced_after hi w hb (ht hj.le)).mp hbal)
  rw [eventEq, mass_splitAt hi (fun w => balanced w (t i))
    (fun w => ∀ j > i, ¬ balanced w (t j - t i)), mass_balanced (le_refl (t i))]
  rfl

theorem some_first {n k : ℕ} {t : Fin k → ℕ} {w : Word n}
    (h : ∃ i, balanced w (t i)) : ∃ i, First t i w := by
  classical
  let S := (Finset.univ : Finset (Fin k)).filter (fun j => balanced w (t j))
  obtain ⟨i, hi⟩ := h
  have hs : S.Nonempty := ⟨i, by simp [S, hi]⟩
  refine ⟨S.min' hs, (Finset.mem_filter.mp (Finset.min'_mem S hs)).2, ?_⟩
  intro j hj hb
  exact (not_le_of_gt hj) (Finset.min'_le _ _ (by simp [S, hb]))

theorem some_last {n k : ℕ} {t : Fin k → ℕ} {w : Word n}
    {i : Fin k} (hb : balanced w (t i)) :
    ∃ j, i ≤ j ∧ Last t j w := by
  classical
  let S := (Finset.univ : Finset (Fin k)).filter (fun j => balanced w (t j))
  have hi : i ∈ S := by simp [S, hb]
  have hs : S.Nonempty := ⟨i, hi⟩
  refine ⟨S.max' hs, Finset.le_max' _ _ hi,
    (Finset.mem_filter.mp (Finset.max'_mem S hs)).2, ?_⟩
  intro j hj hbal
  exact (not_le_of_gt hj) (Finset.le_max' _ _ (by simp [S, hbal]))

theorem first_unique {n k : ℕ} (t : Fin k → ℕ) (w : Word n) (i j : Fin k)
    (hi : First t i w) (hj : First t j w) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (hj.2 i h hi.1).elim
  · exact h
  · exact (hi.2 j h hj.1).elim

theorem last_unique {n k : ℕ} (t : Fin k → ℕ) (w : Word n) (i j : Fin k)
    (hi : Last t i w) (hj : Last t j w) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (hi.2 j h hj.1).elim
  · exact h
  · exact (hj.2 i h hi.1).elim

theorem mass_false (n : ℕ) : mass (fun _ : Word n => False) = 0 := by
  have h : events (fun _ : Word n => False) = ∅ := by classical ext w; simp
  simp [mass, eventCount, h]

noncomputable def kernel {k : ℕ} (t : Fin k → ℕ) (i j : Fin k) : ℚ :=
  if i ≤ j then returnProb (t j - t i) else 0

theorem first_identity {N k : ℕ} {t : Fin k → ℕ} (ht : Monotone t)
    (hN : ∀ i, t i ≤ N) (j : Fin k) :
    ∑ i, mass (First (n := 2 * N) t i) * kernel t i j = returnProb (t j) := by
  classical
  let E : Fin k → Word (2 * N) → Prop :=
    fun i w => First t i w ∧ balanced w (t j)
  have hpartition : (fun w : Word (2 * N) => balanced w (t j)) =
      fun w => ∃ i, E i w := by
    funext w
    apply propext
    constructor
    · intro hb
      obtain ⟨i, hi⟩ := some_first (t := t) ⟨j, hb⟩
      exact ⟨i, hi, hb⟩
    · rintro ⟨i, hi⟩
      exact hi.2
  have hterm : ∀ i, mass (E i) =
      mass (First (n := 2 * N) t i) * kernel t i j := by
    intro i
    by_cases hij : i ≤ j
    · exact (mass_first_joint ht hij (hN j)).trans (by simp [kernel, hij])
    · have hempty : E i = fun _ => False := by
        funext w
        apply propext
        exact iff_false_intro (fun hi => hi.1.2 j (lt_of_not_ge hij) hi.2)
      rw [hempty, mass_false]
      simp [kernel, hij]
  calc
    _ = ∑ i, mass (E i) := Finset.sum_congr rfl (fun i _ => (hterm i).symm)
    _ = mass (fun w : Word (2 * N) => balanced w (t j)) := by
      rw [hpartition]
      exact (mass_disjoint_family E (fun w i j hi hj => first_unique t w i j hi.1 hj.1)).symm
    _ = _ := mass_balanced (hN j)

theorem mass_avoid_congr {a b k : ℕ} (h : a = b) {i : Fin k} {u v : Fin k → ℕ}
    (eq : ∀ j > i, u j = v j) :
    mass (fun w : Word a => ∀ j > i, ¬ balanced w (u j)) =
      mass (fun w : Word b => ∀ j > i, ¬ balanced w (v j)) := by
  subst b
  apply congrArg mass
  funext w
  apply propext
  constructor
  · intro hx j hj
    rw [← eq j hj]
    exact hx j hj
  · intro hx j hj
    rw [eq j hj]
    exact hx j hj

theorem last_identity {N k : ℕ} {t : Fin k → ℕ} (ht : Monotone t)
    (hN : ∀ i, t i ≤ N) (i : Fin k) :
    ∑ j, kernel t i j * avoids N t j = 1 := by
  classical
  let shift : Fin k → ℕ := fun j => t j - t i
  let E : Fin k → Word (2 * (N - t i)) → Prop :=
    fun j w => i < j ∧ Last shift j w
  have hshift : Monotone shift := fun _ _ h => Nat.sub_le_sub_right (ht h) _
  have part : (fun w : Word (2 * (N - t i)) => ∃ j > i, balanced w (shift j)) =
      fun w => ∃ j, E j w := by
    funext w
    apply propext
    constructor
    · rintro ⟨j, hj, hb⟩
      obtain ⟨l, hle, hlast⟩ := some_last (t := shift) hb
      exact ⟨l, hj.trans_le hle, hlast⟩
    · rintro ⟨j, hj, h⟩
      exact ⟨j, hj, h.1⟩
  have hcompl : mass (fun w : Word (2 * (N - t i)) => ∃ j > i, balanced w (shift j)) +
      avoids N t i = 1 := by
    have eq : (fun w : Word (2 * (N - t i)) => ¬ ∃ j > i, balanced w (shift j)) =
        fun w => ∀ j > i, ¬ balanced w (shift j) := by
      funext w
      apply propext
      simp only [not_exists, not_and]
    simpa only [eq, avoids, shift] using
      mass_compl (fun w : Word (2 * (N - t i)) => ∃ j > i, balanced w (shift j))
  have hterm : ∀ j, kernel t i j * avoids N t j =
      (if j = i then avoids N t i else 0) + mass (E j) := by
    intro j
    rcases lt_trichotomy j i with hj | heq | hij
    · have hnone : E j = fun _ => False := by
        funext w
        exact propext (iff_false_intro (fun h => (not_lt_of_ge hj.le) h.1))
      simp [kernel, not_le_of_gt hj, ne_of_lt hj, hnone, mass_false]
    · subst j
      have hnone : E i = fun _ => False := by
        funext w
        exact propext (iff_false_intro (fun h => (lt_irrefl i) h.1))
      simp [kernel, hnone, mass_false, returnProb_zero]
    · have he : E j = Last (n := 2 * (N - t i)) shift j := by
        funext w
        exact propext (by simp [E, hij])
      have shiftBound : shift j ≤ N - t i := Nat.sub_le_sub_right (hN j) _
      have avoidShift : avoids (N - t i) shift j = avoids N t j := by
        unfold avoids
        apply mass_avoid_congr (by dsimp [shift]; have := ht hij.le; omega)
        intro l hl
        have h₁ := ht hij.le
        have h₂ := ht hl.le
        dsimp [shift]
        omega
      rw [if_neg (ne_of_gt hij), zero_add, he, mass_last_joint hshift j shiftBound, avoidShift]
      simp [kernel, hij.le, shift]
  calc
    _ = ∑ j, ((if j = i then avoids N t i else 0) + mass (E j)) :=
      Finset.sum_congr rfl (fun j _ => hterm j)
    _ = avoids N t i + ∑ j, mass (E j) := by
      rw [Finset.sum_add_distrib]
      simp
    _ = 1 := by
      rw [← mass_disjoint_family E (fun w j l hj hl => last_unique shift w j l hj.2 hl.2), ← part]
      exact (add_comm _ _).trans hcompl

theorem compareFirstLast {ι : Type} [Fintype ι]
    (oldAt newAt firstHit survive : ι → ℚ) (oldKernel newKernel : ι → ι → ℚ)
    (first_nonneg : ∀ i, 0 ≤ firstHit i)
    (survive_nonneg : ∀ i, 0 ≤ survive i)
    (newAt_le_old : ∀ j, newAt j ≤ oldAt j)
    (oldKernel_le_new : ∀ i j, oldKernel i j ≤ newKernel i j)
    (firstHit_identity : ∀ j, ∑ i, firstHit i * oldKernel i j = oldAt j)
    (lastHit_identity : ∀ i, ∑ j, newKernel i j * survive j = 1) :
    ∑ j, newAt j * survive j ≤ ∑ i, firstHit i := by
  calc
    ∑ j, newAt j * survive j ≤ ∑ j, oldAt j * survive j :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (newAt_le_old j) (survive_nonneg j)
    _ ≤ ∑ j, (∑ i, firstHit i * newKernel i j) * survive j := by
      apply Finset.sum_le_sum
      intro j _
      rw [← firstHit_identity j]
      apply mul_le_mul_of_nonneg_right _ (survive_nonneg j)
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (oldKernel_le_new i j) (first_nonneg i)
    _ = ∑ i, firstHit i := by
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, lastHit_identity, mul_one]

theorem compareSchedules {N k : ℕ} (t u : Fin k → ℕ)
    (ht : Monotone t) (hu : Monotone u)
    (tBound : ∀ i, t i ≤ N) (uBound : ∀ i, u i ≤ N)
    (later : ∀ i, t i ≤ u i) (closer : ∀ i j, i ≤ j → u j - u i ≤ t j - t i) :
    mass (fun w : Word (2 * N) => ∃ i, balanced w (u i)) ≤
      mass (fun w : Word (2 * N) => ∃ i, balanced w (t i)) := by
  calc
    _ = ∑ j, returnProb (u j) * avoids N u j := by
      rw [mass_last]
      exact Finset.sum_congr rfl (fun j _ => mass_last_joint hu j (uBound j))
    _ ≤ ∑ i, mass (First (n := 2 * N) t i) := by
      apply compareFirstLast
        (oldAt := fun i => returnProb (t i))
        (oldKernel := kernel t) (newKernel := kernel u)
      · exact fun i => mass_nonneg _
      · exact fun i => mass_nonneg _
      · exact fun i => returnProb_antitone (later i)
      · intro i j
        by_cases hij : i ≤ j
        · simpa only [kernel, if_pos hij] using returnProb_antitone (closer i j hij)
        · simp [kernel, hij]
      · exact first_identity ht tBound
      · exact last_identity hu uBound
    _ = _ := (mass_first t).symm

theorem strict_steps {k : ℕ} {t : Fin k → ℕ} (ht : StrictMono t)
    {i j : Fin k} (hij : i ≤ j) :
    t i + j.val ≤ t j + i.val := by
  have h : ∀ m : ℕ, i.val ≤ m → ∀ hm : m < k,
      t i + m ≤ t ⟨m, hm⟩ + i.val := by
    intro m hle
    induction m, hle using Nat.le_induction with
    | base =>
        intro hm
        exact le_rfl
    | succ m hle ih =>
        intro hm
        have prev : m < k := by omega
        have inc : t ⟨m, prev⟩ < t ⟨m + 1, hm⟩ := ht (show
          (⟨m, prev⟩ : Fin k) < ⟨m + 1, hm⟩ from Nat.lt_succ_self m)
        have bound := ih prev
        omega
  exact h j.val hij j.isLt

def terminalSchedule (N k : ℕ) (i : Fin k) : ℕ :=
  N + 1 - k + i.val

theorem terminal_mem {N k : ℕ} (hk : k ≤ N) (i : Fin k) :
    terminalSchedule N k i ∈ OMA.S_mo_211473.terminalTimes N k := by
  unfold terminalSchedule OMA.S_mo_211473.terminalTimes
  rw [Finset.mem_Icc]
  have := i.isLt
  omega

theorem terminal_surjective {N k : ℕ} (hk : k ≤ N)
    {s : ℕ} (hs : s ∈ OMA.S_mo_211473.terminalTimes N k) :
    ∃ i : Fin k, terminalSchedule N k i = s := by
  unfold OMA.S_mo_211473.terminalTimes at hs
  rw [Finset.mem_Icc] at hs
  refine ⟨⟨s - (N + 1 - k), by omega⟩, ?_⟩
  change N + 1 - k + (s - (N + 1 - k)) = s
  omega

theorem mass_samples {N : ℕ} (S : Finset ℕ) :
    mass (fun w : Word (2 * N) => ∃ i ∈ S, balanced w i) =
      (OMA.S_mo_211473.hitCount N S : ℚ) / (2 : ℚ) ^ (2 * N) := by
  classical
  have hc : eventCount (fun w : Word (2 * N) => ∃ i ∈ S, balanced w i) =
      OMA.S_mo_211473.hitCount N S := by
    unfold eventCount OMA.S_mo_211473.hitCount
    apply congrArg Finset.card
    ext w
    simp only [mem_events, Finset.mem_filter, Finset.mem_univ, true_and, balanced_original]
  simp only [mass, hc]

theorem terminal_minimizes {N k : ℕ} (hk : k ≤ N)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) (hcard : S.card = k) :
    OMA.S_mo_211473.hitCount N (OMA.S_mo_211473.terminalTimes N k) ≤
      OMA.S_mo_211473.hitCount N S := by
  let t : Fin k → ℕ := S.orderEmbOfFin hcard
  have ht : StrictMono t := (S.orderEmbOfFin hcard).strictMono
  let u : Fin k → ℕ := terminalSchedule N k
  have hu : Monotone u := fun _ _ hij => Nat.add_le_add_left hij _
  have tBound : ∀ i : Fin k, t i ≤ N := fun i =>
    (Finset.mem_Icc.mp (hS (S.orderEmbOfFin_mem hcard i))).2
  have uBound : ∀ i : Fin k, u i ≤ N := fun i => by
    have hi := terminal_mem hk i
    exact (Finset.mem_Icc.mp hi).2
  have later : ∀ i : Fin k, t i ≤ u i := by
    intro i
    have hi := i.isLt
    let j : Fin k := ⟨k - 1, by omega⟩
    have hij : i ≤ j := show i.val ≤ k - 1 by omega
    have h := strict_steps ht hij
    have hj := tBound j
    change t i + (k - 1) ≤ t j + i.val at h
    change t i ≤ N + 1 - k + i.val
    omega
  have closer : ∀ i j : Fin k, i ≤ j → u j - u i ≤ t j - t i := by
    intro i j hij
    have h := strict_steps ht hij
    change (N + 1 - k + j.val) - (N + 1 - k + i.val) ≤ t j - t i
    omega
  have hOld : (fun w : Word (2 * N) => ∃ i, balanced w (t i)) =
      fun w => ∃ s ∈ S, balanced w s := by
    funext w
    apply propext
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨t i, S.orderEmbOfFin_mem hcard i, hi⟩
    · rintro ⟨s, hs, hb⟩
      have hx : s ∈ Set.range t := by
        simpa [t, Finset.range_orderEmbOfFin] using hs
      obtain ⟨i, rfl⟩ := hx
      exact ⟨i, hb⟩
  have hNew : (fun w : Word (2 * N) => ∃ i, balanced w (u i)) =
      fun w => ∃ s ∈ OMA.S_mo_211473.terminalTimes N k, balanced w s := by
    funext w
    apply propext
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨u i, terminal_mem hk i, hi⟩
    · rintro ⟨s, hs, hb⟩
      obtain ⟨i, rfl⟩ := terminal_surjective hk hs
      exact ⟨i, hb⟩
  have inequality := compareSchedules t u ht.monotone hu tBound uBound later closer
  rw [hOld, hNew, mass_samples, mass_samples] at inequality
  exact_mod_cast (div_le_div_iff_of_pos_right (by positivity)).mp inequality

end BalancedPrefixProgress

theorem OMA.solution : type_of% @OMA.S_mo_211473.main := by
  intro t ht
  obtain ⟨N₀, h₀⟩ := exists_nat_ge (t ^ 2)
  refine ⟨N₀, ?_⟩
  intro N hN
  dsimp only
  have tBound : t ^ 2 ≤ (N : ℝ) := h₀.trans (by exact_mod_cast hN)
  have hN₀ : 0 ≤ (N : ℝ) := by positivity
  have hroot := (Real.le_sqrt ht.le hN₀).mpr tBound
  have hmul := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg (N : ℝ))
  have approx : t * Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    simpa [← pow_two, Real.sq_sqrt hN₀] using hmul
  have floorReal : (⌊t * Real.sqrt (N : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) :=
    (Nat.floor_le (mul_nonneg ht.le (Real.sqrt_nonneg _))).trans approx
  have hk : ⌊t * Real.sqrt (N : ℝ)⌋₊ ≤ N := by exact_mod_cast floorReal
  exact ⟨hk, fun S hS hcard => BalancedPrefixProgress.terminal_minimizes hk S hS hcard⟩
