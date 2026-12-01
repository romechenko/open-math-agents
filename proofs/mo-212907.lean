import OMAStatements.S_mo_212907
import Mathlib

-- Author: Romechenko
-- Problem: MathOverflow 212907
-- Source: https://mathoverflow.net/questions/212907/
-- The five-track construction is a bounded automaton group. Amenability
-- follows from the criterion of Juschenko, Nekrashevych and de la Salle
-- in the form used by Reinke (https://doi.org/10.1112/blms.13065).
-- General amenability lemmas and their definitions adapt the Apache-2.0
-- Formalpedia proofs of dbenbenn, attributed at their respective sections.

section

open Function
open scoped commutatorElement

namespace SelfWreathAutomata

abbrev TreePerm (X : Type) := Equiv.Perm (List X)

variable {X P : Type} [Group P]

/-- Act on the first letter by a fixed permutation. -/
def root : Equiv.Perm X →* TreePerm X where
  toFun p := {
    toFun := fun | [] => [] | x :: xs => p x :: xs
    invFun := fun | [] => [] | x :: xs => p.symm x :: xs
    left_inv := by intro xs; cases xs <;> simp
    right_inv := by intro xs; cases xs <;> simp
  }
  map_one' := by ext xs; cases xs <;> rfl
  map_mul' _ _ := by ext xs; cases xs <;> rfl

@[simp] theorem root_nil (p : Equiv.Perm X) : root p [] = [] := rfl
@[simp] theorem root_cons (p : Equiv.Perm X) (x : X) (xs : List X) :
    root p (x :: xs) = p x :: xs := rfl

/-- Apply an independent permutation to the tail below each first letter. -/
def pack : (X → TreePerm X) →* TreePerm X where
  toFun f := {
    toFun := fun | [] => [] | x :: xs => x :: f x xs
    invFun := fun | [] => [] | x :: xs => x :: (f x).symm xs
    left_inv := by intro xs; cases xs <;> simp
    right_inv := by intro xs; cases xs <;> simp
  }
  map_one' := by ext xs; cases xs <;> rfl
  map_mul' _ _ := by ext xs; cases xs <;> rfl

@[simp] theorem pack_nil (f : X → TreePerm X) : pack f [] = [] := rfl
@[simp] theorem pack_cons (f : X → TreePerm X) (x : X) (xs : List X) :
    pack f (x :: xs) = x :: f x xs := rfl

theorem pack_injective : Injective (pack (X := X)) := by
  intro f g h
  funext x
  apply Equiv.ext
  intro xs
  exact (List.cons.inj (congrArg (fun p : TreePerm X => p (x :: xs)) h)).2

theorem root_pack_conj (p : Equiv.Perm X) (f : X → TreePerm X) :
    root p * pack f * (root p)⁻¹ = pack (fun x => f (p.symm x)) := by
  ext xs
  cases xs with
  | nil => simp [← map_inv]
  | cons x xs => simp [Equiv.Perm.mul_apply, ← map_inv, Equiv.Perm.inv_def]

section Decidable

variable [DecidableEq X]

def single (x : X) : TreePerm X →* (X → TreePerm X) where
  toFun f y := if y = x then f else 1
  map_one' := by funext y; simp
  map_mul' _ _ := by funext y; by_cases h : y = x <;> simp [h]

def branch (x : X) : TreePerm X →* TreePerm X := pack.comp (single x)

theorem root_branch_conj (p : Equiv.Perm X) (x : X) (f : TreePerm X) :
    root p * branch x f * (root p)⁻¹ = branch (p x) f := by
  change root p * pack (single x f) * (root p)⁻¹ = pack (single (p x) f)
  rw [root_pack_conj]
  congr 1
  funext y
  simp [single, p.symm_apply_eq]

private def directedFun (a b : X) (p : Equiv.Perm X) : List X → List X
  | [] => []
  | x :: xs =>
    x :: if x = a then directedFun a b p xs else if x = b then root p xs else xs

private theorem directedFun_mul (a b : X) (p q : Equiv.Perm X) (xs : List X) :
    directedFun a b (p * q) xs = directedFun a b p (directedFun a b q xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases ha : x = a
    · simp [directedFun, ha, ih]
    · by_cases hb : x = b
      · subst x
        simp [directedFun, ha, Equiv.Perm.mul_apply]
      · simp [directedFun, ha, hb]

private theorem directedFun_one (a b : X) (xs : List X) :
    directedFun a b 1 xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases ha : x = a <;> simp [directedFun, ha, ih]

/-- A directed permutation with one recursive section and one rooted section. -/
def directed (a b : X) : Equiv.Perm X →* TreePerm X where
  toFun p := {
    toFun := directedFun a b p
    invFun := directedFun a b p⁻¹
    left_inv := fun xs => by rw [← directedFun_mul, inv_mul_cancel, directedFun_one]
    right_inv := fun xs => by rw [← directedFun_mul, mul_inv_cancel, directedFun_one]
  }
  map_one' := Equiv.ext (directedFun_one a b)
  map_mul' p q := Equiv.ext (directedFun_mul a b p q)

theorem directed_as_pack (a b : X) (p : Equiv.Perm X) :
    directed a b p = pack (fun x => if x = a then directed a b p
      else if x = b then root p else 1) := by
  apply Equiv.ext
  intro xs
  cases xs with
  | nil => rfl
  | cons x xs =>
    by_cases ha : x = a
    · simp [directed, directedFun, ha]
    · by_cases hb : x = b
      · subst x
        simp [directed, directedFun, ha]
      · simp [directed, directedFun, ha, hb]

/-- The section describes the induced permutation on tails below a prefix. -/
def IsSection (f : TreePerm X) (path : List X) (state : TreePerm X) : Prop :=
  ∀ tail : List X, f (path ++ tail) = f path ++ state tail

omit [DecidableEq X] in
theorem rooted_section_nonempty (p : Equiv.Perm X) (x : X) (xs : List X) :
    IsSection (root p) (x :: xs) 1 := by
  intro tail
  rfl

def directedState (a b : X) (p : Equiv.Perm X) : List X → TreePerm X
  | [] => directed a b p
  | x :: xs =>
    if x = a then directedState a b p xs else
      if x = b ∧ xs = [] then root p else 1

theorem directed_state_isSection (a b : X) (p : Equiv.Perm X) (path : List X) :
    IsSection (directed a b p) path (directedState a b p path) := by
  induction path with
  | nil =>
    intro tail
    rfl
  | cons x xs ih =>
    intro tail
    by_cases ha : x = a
    · simpa [directed, directedFun, directedState, ha] using
        congrArg (List.cons x) (ih tail)
    · by_cases hb : x = b
      · subst x
        cases xs with
        | nil => simp [directed, directedFun, directedState, ha]
        | cons y ys => simp [directed, directedFun, directedState, ha]
      · simp [directed, directedFun, directedState, ha, hb]

theorem directed_has_three_states (a b : X) (p : Equiv.Perm X) (path : List X) :
    directedState a b p path = directed a b p ∨
      directedState a b p path = root p ∨ directedState a b p path = 1 := by
  induction path with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    by_cases ha : x = a
    · simpa [directedState, ha] using ih
    · by_cases hb : x = b ∧ xs = []
      · exact Or.inr (Or.inl (by simp only [directedState, if_neg ha, if_pos hb]))
      · exact Or.inr (Or.inr (by simp only [directedState, if_neg ha, if_neg hb]))

/-- At each positive depth there are at most two prefixes with
possibly nonidentity sections. -/
theorem directed_state_support (a b : X) (p : Equiv.Perm X) (path : List X)
    (h : directedState a b p path ≠ 1) :
    path = List.replicate path.length a ∨
      ∃ n : ℕ, path = List.replicate n a ++ [b] := by
  induction path with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    by_cases ha : x = a
    · subst x
      rcases ih (by simpa [directedState] using h) with ht | ⟨n, ht⟩
      · have hcons := congrArg (List.cons a) ht
        exact Or.inl (by simpa only [List.length_cons, List.replicate_succ] using hcons)
      · have hcons := congrArg (List.cons a) ht
        exact Or.inr ⟨n + 1, by simpa only [List.replicate_succ, List.cons_append] using hcons⟩
    · have hb : x = b ∧ xs = [] := by
        by_contra hb
        exact h (by simp [directedState, ha, hb])
      obtain ⟨rfl, rfl⟩ := hb
      exact Or.inr ⟨0, rfl⟩

def rooted (ρ : P →* Equiv.Perm X) : P →* TreePerm X := root.comp ρ
def recursive (ρ : P →* Equiv.Perm X) (a b : X) : P →* TreePerm X :=
  (directed a b).comp ρ

def generated (ρ : P →* Equiv.Perm X) (a b : X) : Subgroup (TreePerm X) :=
  (rooted ρ).range ⊔ (recursive ρ a b).range

theorem rooted_mem (ρ : P →* Equiv.Perm X) (a b : X) (p : P) :
    rooted ρ p ∈ generated ρ a b :=
  (show (rooted ρ).range ≤ generated ρ a b from le_sup_left) ⟨p, rfl⟩

theorem recursive_mem (ρ : P →* Equiv.Perm X) (a b : X) (p : P) :
    recursive ρ a b p ∈ generated ρ a b :=
  (show (recursive ρ a b).range ≤ generated ρ a b from le_sup_right) ⟨p, rfl⟩

theorem generated_fg [Group.FG P] (ρ : P →* Equiv.Perm X) (a b : X) :
    Group.FG (generated ρ a b) := by
  rw [Group.fg_iff_subgroup_fg, generated]
  exact ((Group.fg_iff_subgroup_fg _).mp (Group.fg_range (rooted ρ))).sup
    ((Group.fg_iff_subgroup_fg _).mp (Group.fg_range (recursive ρ a b)))

/-- Conjugate the directed permutation to move its side section and cancel
the recursive section. -/
theorem side_difference (ρ : P →* Equiv.Perm X) {a b c : X} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (u p : P) (ha : ρ u a = a) (hb : ρ u b = c) :
    recursive ρ a b p *
      (rooted ρ u * recursive ρ a b p * (rooted ρ u)⁻¹)⁻¹ =
      branch b (rooted ρ p) * branch c (rooted ρ p)⁻¹ := by
  change directed a b (ρ p) *
    (root (ρ u) * directed a b (ρ p) * (root (ρ u))⁻¹)⁻¹ = _
  let k (x : X) := if x = a then directed a b (ρ p) else if x = b then rooted ρ p else 1
  have hd : directed a b (ρ p) = pack k := directed_as_pack a b (ρ p)
  rw [hd, root_pack_conj]
  change pack k * (pack (fun x => k ((ρ u).symm x)))⁻¹ =
    pack (single b (rooted ρ p)) * pack (single c (rooted ρ p)⁻¹)
  rw [← map_inv, ← map_mul, ← map_mul]
  congr 1
  funext x
  have hea : (ρ u).symm x = a ↔ x = a := by rw [(ρ u).symm_apply_eq, ha]
  have heb : (ρ u).symm x = b ↔ x = c := by rw [(ρ u).symm_apply_eq, hb]
  simp only [Pi.mul_apply, Pi.inv_apply, k, hea, heb]
  by_cases hxa : x = a
  · subst x
    simp [single, hab, hac]
  · by_cases hxb : x = b
    · subst x
      simp [single, hxa, hbc]
    · by_cases hxc : x = c
      · subst x
        simp [single, hxa, hxb]
      · simp [single, hxa, hxb, hxc]

private theorem commutator_of_two_differences {b c d : X}
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (r s : TreePerm X) :
    ⁅branch b r * branch c r⁻¹, branch b s * branch d s⁻¹⁆ = branch b ⁅r, s⁆ := by
  change ⁅pack (single b r) * pack (single c r⁻¹),
    pack (single b s) * pack (single d s⁻¹)⁆ = pack (single b ⁅r, s⁆)
  rw [← map_mul, ← map_mul, ← map_commutatorElement]
  congr 1
  funext x
  by_cases hxb : x = b
  · subst x
    simp [commutatorElement_def, single, hbc, hbd]
  · by_cases hxc : x = c
    · subst x
      simp [commutatorElement_def, single, hxb, hcd]
    · by_cases hxd : x = d
      · subst x
        simp [commutatorElement_def, single, hxb, hxc]
      · simp [commutatorElement_def, single, hxb, hxc, hxd]

theorem localizes_rooted (ρ : P →* Equiv.Perm X) {a b c d : X} (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (u v : P) (hua : ρ u a = a) (hub : ρ u b = c) (hva : ρ v a = a) (hvb : ρ v b = d)
    (hperfect : commutator P = ⊤) (p : P) :
    branch b (rooted ρ p) ∈ generated ρ a b := by
  let H := generated ρ a b
  have hdiff (r s : P) : recursive ρ a b s *
      (rooted ρ r * recursive ρ a b s * (rooted ρ r)⁻¹)⁻¹ ∈ H := by
    have hr : rooted ρ r ∈ H := rooted_mem ρ a b r
    have hs : recursive ρ a b s ∈ H := recursive_mem ρ a b s
    exact H.mul_mem hs (H.inv_mem (H.mul_mem (H.mul_mem hr hs) (H.inv_mem hr)))
  have hle : commutator P ≤ H.comap ((branch b).comp (rooted ρ)) := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨r, s, rfl⟩
    have h₁ := hdiff u r
    have h₂ := hdiff v s
    rw [side_difference ρ hab hac hbc u r hua hub] at h₁
    rw [side_difference ρ hab had hbd v s hva hvb] at h₂
    have hm := H.mul_mem (H.mul_mem (H.mul_mem h₁ h₂) (H.inv_mem h₁)) (H.inv_mem h₂)
    rw [← commutatorElement_def, commutator_of_two_differences hbc hbd hcd] at hm
    change branch b (rooted ρ ⁅r, s⁆) ∈ H
    simpa only [map_commutatorElement] using hm
  exact hle (hperfect ▸ Subgroup.mem_top p)

private theorem recursive_eq_branches (ρ : P →* Equiv.Perm X) {a b : X} (hab : a ≠ b)
    (p : P) : recursive ρ a b p =
      branch a (recursive ρ a b p) * branch b (rooted ρ p) := by
  change directed a b (ρ p) = pack (single a (recursive ρ a b p)) * pack (single b (rooted ρ p))
  rw [directed_as_pack a b (ρ p), ← map_mul]
  congr 1
  funext x
  by_cases hxa : x = a
  · subst x
    simp [single, hab, recursive]
  · by_cases hxb : x = b
    · subst x
      simp [single, hxa, rooted]
    · simp [single, hxa, hxb]

theorem localizes_generated (ρ : P →* Equiv.Perm X) {a b c d : X} (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (u v : P) (hua : ρ u a = a) (hub : ρ u b = c) (hva : ρ v a = a) (hvb : ρ v b = d)
    (hperfect : commutator P = ⊤) (htrans : ∀ x y, ∃ w, ρ w x = y) (x : X) :
    generated ρ a b ≤ (generated ρ a b).comap (branch x) := by
  let H := generated ρ a b
  have hroot (p : P) : branch b (rooted ρ p) ∈ H :=
    localizes_rooted ρ hab hac had hbc hbd hcd u v hua hub hva hvb hperfect p
  have hrec (p : P) : branch a (recursive ρ a b p) ∈ H := by
    have hm := H.mul_mem (recursive_mem ρ a b p) (H.inv_mem (hroot p))
    rw [recursive_eq_branches ρ hab p, mul_inv_cancel_right] at hm
    exact hm
  have transport {y : X} {f : TreePerm X} (hf : branch y f ∈ H) : branch x f ∈ H := by
    obtain ⟨w, hw⟩ := htrans y x
    have hr := rooted_mem ρ a b w
    have hm := H.mul_mem (H.mul_mem hr hf) (H.inv_mem hr)
    change root (ρ w) * branch y f * (root (ρ w))⁻¹ ∈ H at hm
    rw [root_branch_conj, hw] at hm
    exact hm
  apply sup_le
  · rintro _ ⟨p, rfl⟩
    exact transport (hroot p)
  · rintro _ ⟨p, rfl⟩
    exact transport (hrec p)

private theorem pack_mem_of_finset (H : Subgroup (TreePerm X))
    (s : Finset X) (f : X → TreePerm X) (hf : ∀ x ∉ s, f x = 1)
    (hmem : ∀ x, branch x (f x) ∈ H) : pack f ∈ H := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have he : f = 1 := funext fun x => hf x (by simp)
    rw [he, map_one]
    exact H.one_mem
  | insert a s ha ih =>
    let rest := Function.update f a 1
    have he : f = single a (f a) * rest := by
      funext x
      by_cases hx : x = a <;> simp [single, rest, hx]
    have hr : pack rest ∈ H := ih rest
      (fun x hx => by
        by_cases hxa : x = a
        · simp [rest, hxa]
        · simp only [rest, Function.update_of_ne hxa]
          exact hf x (by simpa [hxa] using hx))
      (fun x => by
        by_cases hxa : x = a
        · rw [hxa, show rest a = 1 by simp [rest], map_one]
          exact H.one_mem
        · simpa only [rest, Function.update_of_ne hxa] using hmem x)
    have hfactor : pack f = branch a (f a) * pack rest := by
      change pack f = pack (single a (f a)) * pack rest
      rw [← map_mul, ← he]
    rw [hfactor]
    exact H.mul_mem (hmem a) hr

private theorem pack_mem_of_finite (H : Subgroup (TreePerm X))
    (f : X → TreePerm X) (hf : HasFiniteMulSupport f)
    (hmem : ∀ x, branch x (f x) ∈ H) : pack f ∈ H := by
  classical
  exact pack_mem_of_finset H hf.toFinset f
    (fun x hx => by
      by_contra hn
      exact hx (hf.mem_toFinset.mpr hn)) hmem

abbrev ShiftIndex := Multiplicative ℤ
abbrev Wreath (H : Type) [Group H] := ↥(OMA.S_mo_212907.restrictedWreath H)

private noncomputable def spread {H : Subgroup (TreePerm X)} (e : ShiftIndex ↪ X) :
    (ShiftIndex → H) →* (X → TreePerm X) where
  toFun f := Function.extend e (fun i => (f i).val) 1
  map_one' := by
    funext x
    by_cases hx : x ∈ Set.range e
    · rcases hx with ⟨i, rfl⟩
      rw [e.injective.extend_apply]
      rfl
    · exact extend_apply' _ _ x hx
  map_mul' f g := by
    funext x
    by_cases hx : x ∈ Set.range e
    · rcases hx with ⟨i, rfl⟩
      simp only [e.injective.extend_apply, Pi.mul_apply, Subgroup.coe_mul]
    · change Function.extend e (fun i => ((f * g) i).val) 1 x =
        Function.extend e (fun i => (f i).val) 1 x * Function.extend e (fun i => (g i).val) 1 x
      simp only [extend_apply' _ _ x hx, Pi.one_apply, one_mul]

omit [DecidableEq X] in
private theorem spread_on {H : Subgroup (TreePerm X)} (e : ShiftIndex ↪ X)
    (f : ShiftIndex → H) (i : ShiftIndex) : spread e f (e i) = (f i).val :=
  e.injective.extend_apply (fun j => (f j).val) (1 : X → TreePerm X) i

omit [DecidableEq X] in
private theorem spread_away {H : Subgroup (TreePerm X)} (e : ShiftIndex ↪ X)
    (f : ShiftIndex → H) (x : X) (hx : x ∉ Set.range e) : spread e f x = 1 :=
  extend_apply' (fun j => (f j).val) (1 : X → TreePerm X) x hx

private theorem spread_finite {H : Subgroup (TreePerm X)} (e : ShiftIndex ↪ X)
    (f : ShiftIndex → H) (hf : HasFiniteMulSupport f) : HasFiniteMulSupport (spread e f) := by
  refine (hf.image e).subset ?_
  intro x hx
  by_cases he : x ∈ Set.range e
  · rcases he with ⟨i, rfl⟩
    refine ⟨i, ?_, rfl⟩
    intro hi
    apply hx
    rw [spread_on]
    simp [hi]
  · exact (hx (spread_away e f x he)).elim

private theorem spread_mem {H : Subgroup (TreePerm X)} (e : ShiftIndex ↪ X)
    (f : ShiftIndex → H) (x : X) : spread e f x ∈ H := by
  by_cases he : x ∈ Set.range e
  · rcases he with ⟨i, rfl⟩
    rw [spread_on]
    exact (f i).property
  · rw [spread_away e f x he]
    exact H.one_mem

private theorem conjugate_spread {H : Subgroup (TreePerm X)} (e : ShiftIndex ↪ X)
    (α : ShiftIndex →* Equiv.Perm X) (htrack : ∀ i j, α i (e j) = e (i * j))
    (i : ShiftIndex) (f : ShiftIndex → H) :
    root (α i) * pack (spread e f) * (root (α i))⁻¹ =
      pack (spread e (fun j => f (i⁻¹ * j))) := by
  rw [root_pack_conj]
  congr 1
  funext x
  by_cases he : x ∈ Set.range e
  · rcases he with ⟨j, rfl⟩
    have hs : (α i).symm (e j) = e (i⁻¹ * j) := by
      rw [(α i).symm_apply_eq, htrack]
      simp
    rw [hs, spread_on, spread_on]
  · have hs : (α i).symm x ∉ Set.range e := by
      rintro ⟨j, hj⟩
      apply he
      exact ⟨i * j, (htrack i j).symm.trans ((α i).symm_apply_eq.mp hj.symm).symm⟩
    rw [spread_away e f _ hs, spread_away e _ _ he]

private noncomputable def wreathToPerm {H : Subgroup (TreePerm X)} (e : ShiftIndex ↪ X)
    (α : ShiftIndex →* Equiv.Perm X) (htrack : ∀ i j, α i (e j) = e (i * j)) :
    Wreath H →* TreePerm X where
  toFun a := pack (spread e a.val.left) * root (α a.val.right)
  map_one' := by change pack (spread e 1) * root (α 1) = 1; simp
  map_mul' a b := by
    change pack (spread e (a.val.left * fun j => b.val.left (a.val.right⁻¹ * j))) *
      root (α (a.val.right * b.val.right)) = _
    simp only [map_mul]
    rw [← conjugate_spread e α htrack]
    group

private theorem wreathToPerm_injective {H : Subgroup (TreePerm X)} (e : ShiftIndex ↪ X)
    (α : ShiftIndex →* Equiv.Perm X) (htrack : ∀ i j, α i (e j) = e (i * j)) :
    Injective (wreathToPerm e α htrack (H := H)) := by
  intro a b he
  change pack (spread e a.val.left) * root (α a.val.right) =
    pack (spread e b.val.left) * root (α b.val.right) at he
  have hright : a.val.right = b.val.right := by
    have hx := (List.cons.inj (congrArg (fun p : TreePerm X => p [e 1]) he)).1
    change α a.val.right (e 1) = α b.val.right (e 1) at hx
    rw [htrack, htrack, mul_one, mul_one] at hx
    exact e.injective hx
  refine Subtype.ext (RegularWreathProduct.ext ?_ hright)
  rw [hright] at he
  have hleft := pack_injective (mul_right_cancel he)
  funext i
  apply Subtype.ext
  simpa only [spread_on] using congrFun hleft (e i)

/-- A first-level integer orbit and localized copies give an embedding
of the entire restricted wreath product into the group. -/
theorem embeds_wreath (H : Subgroup (TreePerm X))
    (hloc : ∀ x : X, H ≤ H.comap (branch x)) (e : ShiftIndex ↪ X)
    (α : ShiftIndex →* Equiv.Perm X) (htrack : ∀ i j, α i (e j) = e (i * j))
    (hroot : ∀ i, root (α i) ∈ H) :
    ∃ F : Wreath H →* H, Injective F := by
  let F := wreathToPerm e α htrack (H := H)
  have hm (a : Wreath H) : F a ∈ H := by
    have hbase : HasFiniteMulSupport a.val.left := a.property
    exact H.mul_mem (pack_mem_of_finite H _ (spread_finite e _ hbase)
      (fun x => hloc x (spread_mem e _ x))) (hroot a.val.right)
  exact ⟨F.codRestrict H hm, fun _ _ he => wreathToPerm_injective e α htrack (congrArg Subtype.val he)⟩

end Decidable

namespace FiveTracks

abbrev Track := Fin 5
abbrev Alphabet := Track × ℤ
abbrev EvenPerm := alternatingGroup Track

/-- A vector acts by translating the integer coordinate separately on each track. -/
def translation : Multiplicative (Track → ℤ) →* Equiv.Perm Alphabet where
  toFun m := {
    toFun x := (x.1, x.2 + m.toAdd x.1)
    invFun x := (x.1, x.2 - m.toAdd x.1)
    left_inv := by intro x; simp
    right_inv := by intro x; simp
  }
  map_one' := by
    apply Equiv.ext
    intro x
    change (x.1, x.2 + 0) = x
    simp
  map_mul' m n := by
    apply Equiv.ext
    intro x
    change (x.1, x.2 + (m.toAdd x.1 + n.toAdd x.1)) =
      (x.1, x.2 + n.toAdd x.1 + m.toAdd x.1)
    congr 1
    omega

def trackPermutation : EvenPerm →* Equiv.Perm Alphabet where
  toFun σ := Equiv.prodCongr σ.val (Equiv.refl ℤ)
  map_one' := by apply Equiv.ext; intro x; rfl
  map_mul' p q := by apply Equiv.ext; intro x; rfl

@[simp] theorem trackPermutation_apply (σ : EvenPerm) (x : Alphabet) :
    trackPermutation σ x = (σ.val x.1, x.2) := rfl

def direction (i j : Track) (k : Track) : ℤ :=
  (if k = i then 1 else 0) - (if k = j then 1 else 0)

def elementaryTranslation (i j : Track) : Equiv.Perm Alphabet :=
  translation (Multiplicative.ofAdd (direction i j))

def generators : Set (Equiv.Perm Alphabet) :=
  Set.range trackPermutation ∪ Set.range (fun ij : Track × Track =>
    elementaryTranslation ij.1 ij.2)

def AlphabetGroup : Subgroup (Equiv.Perm Alphabet) := Subgroup.closure generators

theorem alphabet_fg : Group.FG AlphabetGroup := by
  apply (Group.fg_iff_subgroup_fg _).mpr
  exact (Subgroup.fg_iff _).mpr ⟨generators, rfl, (Set.finite_range _).union (Set.finite_range _)⟩

def trackInGroup : EvenPerm →* AlphabetGroup :=
  trackPermutation.codRestrict AlphabetGroup fun σ =>
    Subgroup.subset_closure (Or.inl ⟨σ, rfl⟩)

def translationInGroup (i j : Track) : AlphabetGroup :=
  ⟨elementaryTranslation i j, Subgroup.subset_closure (Or.inr ⟨(i, j), rfl⟩)⟩

def evenCycle (i j k : Track) (hij : i ≠ j) (hik : i ≠ k) : EvenPerm :=
  ⟨Equiv.swap i k * Equiv.swap i j, by
    change Equiv.Perm.sign (Equiv.swap i k * Equiv.swap i j) = 1
    rw [map_mul, Equiv.Perm.sign_swap hik, Equiv.Perm.sign_swap hij]
    simp⟩

theorem evenCycle_sends {i j k : Track} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : (evenCycle i j k hij hik).val i = j := by
  change Equiv.swap i k (Equiv.swap i j i) = j
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hij.symm hjk]

theorem evenCycle_fixes {i j k l : Track} (hij : i ≠ j) (hik : i ≠ k)
    (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k) :
    (evenCycle i j k hij hik).val l = l := by
  change Equiv.swap i k (Equiv.swap i j l) = l
  rw [Equiv.swap_apply_of_ne_of_ne hli hlj, Equiv.swap_apply_of_ne_of_ne hli hlk]

private theorem spare_tracks (i j : Track) : ∃ k l : Track,
    k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  revert i j
  decide

private theorem permute_direction (σ : EvenPerm) (i j : Track) :
    trackPermutation σ * elementaryTranslation i j * (trackPermutation σ)⁻¹ =
      elementaryTranslation (σ.val i) (σ.val j) := by
  apply Equiv.ext
  intro x
  change (σ.val (σ.val.symm x.1), x.2 + direction i j (σ.val.symm x.1)) =
    (x.1, x.2 + direction (σ.val i) (σ.val j) x.1)
  simp only [Equiv.apply_symm_apply, direction, σ.val.symm_apply_eq]

private theorem translation_commutator {i j k : Track} (σ : EvenPerm)
    (hk : σ.val k = k) (hi : σ.val i = j) :
    ⁅trackPermutation σ, elementaryTranslation k i⁆ = elementaryTranslation i j := by
  rw [commutatorElement_def, permute_direction, hk, hi]
  change translation (Multiplicative.ofAdd (direction k j)) *
    (translation (Multiplicative.ofAdd (direction k i)))⁻¹ = _
  rw [← map_inv, ← map_mul]
  congr 1
  change direction k j + -direction k i = direction i j
  funext x
  simp only [Pi.add_apply, Pi.neg_apply, direction]
  ring

theorem alphabet_perfect : commutator AlphabetGroup = ⊤ := by
  apply top_unique
  -- It suffices to check the specified generators in the ambient permutation group.
  have hclosed : AlphabetGroup ≤ (commutator AlphabetGroup).map AlphabetGroup.subtype := by
    change Subgroup.closure generators ≤ _
    rw [Subgroup.closure_le]
    rintro _ (⟨σ, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · have halt : commutator EvenPerm = ⊤ :=
        commutator_alternatingGroup_eq_top (by simp : 5 ≤ Nat.card Track)
      have hmap := map_derivedSeries_le_derivedSeries trackInGroup 1
      simp only [derivedSeries_one, halt] at hmap
      exact ⟨trackInGroup σ, hmap ⟨σ, Subgroup.mem_top _, rfl⟩, rfl⟩
    · obtain ⟨k, l, hki, hkj, hli, hlj, hlk⟩ := spare_tracks i j
      by_cases hij : i = j
      · subst j
        have hzero : direction i i = 0 := by funext t; simp [direction]
        simp [elementaryTranslation, hzero]
      · let σ := evenCycle i j l hij hli.symm
        have hk : σ.val k = k := evenCycle_fixes hij hli.symm hki hkj hlk.symm
        have hi : σ.val i = j := evenCycle_sends hij hli.symm hlj.symm
        let u := trackInGroup σ
        let v := translationInGroup k i
        refine ⟨⁅u, v⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), ?_⟩
        exact translation_commutator σ hk hi
  intro p hp
  obtain ⟨q, hq, he⟩ := hclosed p.property
  exact (Subtype.ext he : q = p) ▸ hq

theorem alphabet_transitive (x y : Alphabet) :
    ∃ g : AlphabetGroup, g.val x = y := by
  obtain ⟨i, n⟩ := x
  obtain ⟨j, m⟩ := y
  obtain ⟨k, l, hki, hkj, _, _, _⟩ := spare_tracks i j
  obtain ⟨σ, hσ⟩ : ∃ σ : EvenPerm, σ.val i = j := by
    by_cases hij : i = j
    · exact ⟨1, hij⟩
    · exact ⟨evenCycle i j k hij hki.symm, evenCycle_sends hij hki.symm hkj.symm⟩
  refine ⟨translationInGroup j k ^ (m - n) * trackInGroup σ, ?_⟩
  change (translation (Multiplicative.ofAdd (direction j k)) ^ (m - n)) (σ.val i, n) = (j, m)
  rw [hσ, ← map_zpow]
  change (j, n + ((m - n) • direction j k) j) = (j, m)
  simp [direction, hkj.symm]

/-- The explicit finitely generated candidate on the five-track alphabet. -/
def Candidate : Subgroup (TreePerm Alphabet) :=
  generated AlphabetGroup.subtype ((0 : Track), (0 : ℤ)) (1, 0)

theorem candidate_fg : Group.FG Candidate :=
  @generated_fg _ _ _ _ alphabet_fg AlphabetGroup.subtype _ _

private def integerTrack : ShiftIndex ↪ Alphabet :=
  ⟨fun i => (0, i.toAdd), fun _ _ h => congrArg Prod.snd h⟩

private def shiftInGroup : ShiftIndex →* AlphabetGroup :=
  zpowersHom AlphabetGroup (translationInGroup 0 1)

private theorem shift_on_track (i j : ShiftIndex) :
    (AlphabetGroup.subtype.comp shiftInGroup) i (integerTrack j) = integerTrack (i * j) := by
  change (translation (Multiplicative.ofAdd (direction 0 1)) ^ i.toAdd) (0, j.toAdd) =
    (0, i.toAdd + j.toAdd)
  rw [← map_zpow]
  change (0, j.toAdd + (i.toAdd • direction 0 1) 0) = (0, i.toAdd + j.toAdd)
  simp [direction, add_comm]

theorem candidate_localizes (x : Alphabet) : Candidate ≤ Candidate.comap (branch x) := by
  let u := trackInGroup (evenCycle 1 2 4 (by decide) (by decide))
  let v := trackInGroup (evenCycle 1 3 4 (by decide) (by decide))
  exact localizes_generated AlphabetGroup.subtype
    (a := ((0 : Track), (0 : ℤ))) (b := (1, 0)) (c := (2, 0)) (d := (3, 0))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    u v (by decide) (by decide) (by decide) (by decide)
    alphabet_perfect alphabet_transitive x

theorem candidate_embeds_wreath : ∃ F : Wreath Candidate →* Candidate, Injective F :=
  embeds_wreath Candidate candidate_localizes integerTrack
    (AlphabetGroup.subtype.comp shiftInGroup) shift_on_track
    (fun i => rooted_mem AlphabetGroup.subtype _ _ (shiftInGroup i))

/-- The sole remaining formal assumption is amenability of the explicit group. -/
theorem candidate_solution_of_amenability (h : OMA.S_mo_212907.IsAmenable Candidate) :
    type_of% @OMA.S_mo_212907.main :=
  ⟨Candidate, inferInstance, candidate_fg, h, candidate_embeds_wreath⟩

end FiveTracks

end SelfWreathAutomata

end

section

namespace SelfWreathAutomata

open Function
open scoped Topology

section FiniteWords

variable {X : Type}

/-- The tree permutations preserve lengths and all prefix maps. -/
def IsTreePermutation (f : TreePerm X) : Prop :=
  (∀ w : List X, (f w).length = w.length) ∧
  ∀ (n : ℕ) (w : List X), f (w.take n) = (f w).take n

def treeSubgroup (X : Type) : Subgroup (TreePerm X) where
  carrier := {f | IsTreePermutation f}
  one_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
  mul_mem' {f g} hf hg := by
    refine ⟨fun w => (hf.1 (g w)).trans (hg.1 w), fun n w => ?_⟩
    change f (g (w.take n)) = (f (g w)).take n
    rw [hg.2, hf.2]
  inv_mem' {f} hf := by
    refine ⟨fun w => ?_, fun n w => ?_⟩
    · change (f.symm w).length = w.length
      rw [← hf.1 (f.symm w), Equiv.apply_symm_apply]
    · change f.symm (w.take n) = (f.symm w).take n
      apply f.injective
      rw [f.apply_symm_apply, hf.2, f.apply_symm_apply]

theorem root_mem_treeSubgroup (p : Equiv.Perm X) : root p ∈ treeSubgroup X := by
  constructor
  · intro w
    cases w <;> rfl
  · intro n w
    cases n <;> cases w <;> rfl

theorem directed_mem_treeSubgroup [DecidableEq X] (a b : X) (p : Equiv.Perm X) :
    directed a b p ∈ treeSubgroup X := by
  constructor
  · intro w
    induction w with
    | nil => rfl
    | cons x w ih =>
      rw [directed_as_pack]
      simp only [pack_cons, List.length_cons, Nat.add_right_cancel_iff]
      by_cases hx : x = a
      · simpa [hx] using ih
      · by_cases hb : x = b
        · simp only [if_neg hx, if_pos hb]
          exact (root_mem_treeSubgroup p).1 w
        · simp [hx, hb]
  · intro n w
    induction w generalizing n with
    | nil => cases n <;> rfl
    | cons x w ih =>
      cases n with
      | zero => rfl
      | succ n =>
        rw [directed_as_pack]
        simp only [List.take_succ_cons, pack_cons, List.cons.injEq, true_and]
        by_cases hx : x = a
        · simpa [hx] using ih n
        · by_cases hb : x = b
          · simp only [if_neg hx, if_pos hb]
            exact (root_mem_treeSubgroup p).2 n w
          · simp [hx, hb]

theorem generated_le_treeSubgroup [DecidableEq X] {P : Type} [Group P]
    (ρ : P →* Equiv.Perm X) (a b : X) : generated ρ a b ≤ treeSubgroup X := by
  apply sup_le
  · rintro _ ⟨p, rfl⟩
    exact root_mem_treeSubgroup (ρ p)
  · rintro _ ⟨p, rfl⟩
    exact directed_mem_treeSubgroup a b (ρ p)

end FiniteWords

section Boundary

variable {X : Type}

abbrev Boundary (X : Type) := ℕ → X

def wordPrefix (w : Boundary X) (n : ℕ) : List X :=
  List.ofFn (fun i : Fin n => w i.val)

@[simp] theorem prefix_length (w : Boundary X) (n : ℕ) : (wordPrefix w n).length = n := by
  simp [wordPrefix]

@[simp] theorem prefix_get (w : Boundary X) {n i : ℕ} (hi : i < (wordPrefix w n).length) :
    (wordPrefix w n)[i] = w i := by
  simp [wordPrefix]

theorem take_prefix (w : Boundary X) {n m : ℕ} (h : n ≤ m) :
    (wordPrefix w m).take n = wordPrefix w n := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i hi₁ hi₂
    rw [List.getElem_take]
    simp

/-- The (i)-th output letter is read from the action on the prefix of length (i+1). -/
def boundaryMap (f : treeSubgroup X) (w : Boundary X) (i : ℕ) : X :=
  (f.val (wordPrefix w (i + 1)))[i]'(by rw [f.property.1, prefix_length]; omega)

theorem prefix_boundaryMap (f : treeSubgroup X) (w : Boundary X) (n : ℕ) :
    wordPrefix (boundaryMap f w) n = f.val (wordPrefix w n) := by
  apply List.ext_getElem
  · simp [f.property.1]
  · intro i hi₁ hi₂
    simp only [prefix_get]
    have hin : i + 1 ≤ n := by simpa using hi₁
    have ht : (f.val (wordPrefix w n)).take (i + 1) = f.val (wordPrefix w (i + 1)) := by
      rw [← f.property.2, take_prefix w hin]
    have hi : i < ((f.val (wordPrefix w n)).take (i + 1)).length := by
      simp [f.property.1, Nat.min_eq_left hin]
    have hget := List.getElem_of_eq ht hi
    simpa only [List.getElem_take, boundaryMap] using hget.symm

theorem prefix_ext {u v : Boundary X} (h : ∀ n, wordPrefix u n = wordPrefix v n) : u = v := by
  funext i
  have he := List.getElem_of_eq (h (i + 1)) (i := i)
    (by rw [prefix_length]; omega)
  simpa using he

theorem boundaryMap_one (w : Boundary X) : boundaryMap (1 : treeSubgroup X) w = w := by
  apply prefix_ext
  intro n
  rw [prefix_boundaryMap]
  rfl

theorem boundaryMap_mul (f g : treeSubgroup X) (w : Boundary X) :
    boundaryMap (f * g) w = boundaryMap f (boundaryMap g w) := by
  apply prefix_ext
  intro n
  simp only [prefix_boundaryMap]
  rfl

variable [TopologicalSpace X] [DiscreteTopology X]

theorem continuous_boundaryMap (f : treeSubgroup X) : Continuous (boundaryMap f) := by
  apply continuous_pi
  intro i
  let read : (Fin (i + 1) → X) → X := fun w =>
    (f.val (List.ofFn w))[i]'(by rw [f.property.1, List.length_ofFn]; omega)
  have hread : Continuous read := continuous_of_discreteTopology
  have htake : Continuous (fun w : Boundary X => fun j : Fin (i + 1) => w j.val) :=
    continuous_pi fun j => continuous_apply j.val
  exact hread.comp htake

def boundaryAction : treeSubgroup X →* (Boundary X ≃ₜ Boundary X) where
  toFun f := {
    toFun := boundaryMap f
    invFun := boundaryMap f⁻¹
    left_inv := fun w => by rw [← boundaryMap_mul, inv_mul_cancel, boundaryMap_one]
    right_inv := fun w => by rw [← boundaryMap_mul, mul_inv_cancel, boundaryMap_one]
    continuous_toFun := continuous_boundaryMap f
    continuous_invFun := continuous_boundaryMap f⁻¹
  }
  map_one' := Homeomorph.ext boundaryMap_one
  map_mul' f g := Homeomorph.ext (boundaryMap_mul f g)

theorem boundaryAction_injective (a : X) : Injective (boundaryAction (X := X)) := by
  intro f g hfg
  apply Subtype.ext
  apply Equiv.ext
  intro w
  let z : Boundary X := fun i => w[i]?.getD a
  have hz : wordPrefix z w.length = w := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp [z, List.getElem?_eq_getElem hi₂]
  have he := congrArg (fun h : Boundary X ≃ₜ Boundary X => wordPrefix (h z) w.length) hfg
  change wordPrefix (boundaryMap f z) w.length = wordPrefix (boundaryMap g z) w.length at he
  rwa [prefix_boundaryMap, prefix_boundaryMap, hz] at he

end Boundary

end SelfWreathAutomata

end

section

namespace SelfWreathAutomata

open scoped Topology

variable {X : Type}

theorem IsSection.unique {f : TreePerm X} {path : List X} {s t : TreePerm X}
    (hs : IsSection f path s) (ht : IsSection f path t) : s = t := by
  apply Equiv.ext
  intro tail
  exact List.append_cancel_left ((hs tail).symm.trans (ht tail))

theorem IsSection.one (path : List X) : IsSection (1 : TreePerm X) path 1 := by
  intro tail
  rfl

theorem IsSection.mul {f g s t : TreePerm X} {path : List X}
    (hf : IsSection f (g path) s) (hg : IsSection g path t) :
    IsSection (f * g) path (s * t) := by
  intro tail
  change f (g (path ++ tail)) = f (g path) ++ s (t tail)
  rw [hg, hf]

theorem IsSection.inv {f s : TreePerm X} {path : List X}
    (hf : IsSection f path s) : IsSection f⁻¹ (f path) s⁻¹ := by
  intro tail
  change f.symm (f path ++ tail) = f.symm (f path) ++ s.symm tail
  apply f.injective
  rw [f.apply_symm_apply, f.symm_apply_apply, hf, s.apply_symm_apply]

theorem IsSection.append {f s t : TreePerm X} {u v : List X}
    (hf : IsSection f u s) (hs : IsSection s v t) : IsSection f (u ++ v) t := by
  intro tail
  rw [List.append_assoc, hf, hs, hf, List.append_assoc]

def skipLetters (w : Boundary X) (n : ℕ) : Boundary X := fun i => w (n + i)

theorem wordPrefix_add (w : Boundary X) (n m : ℕ) :
    wordPrefix w (n + m) = wordPrefix w n ++ wordPrefix (skipLetters w n) m := by
  simp [wordPrefix, List.ofFn_add, skipLetters]

theorem section_on_suffix {f s : treeSubgroup X} {w : Boundary X} {n : ℕ}
    (h : IsSection f.val (wordPrefix w n) s.val) :
    skipLetters (boundaryMap f w) n = boundaryMap s (skipLetters w n) := by
  apply prefix_ext
  intro m
  have he := prefix_boundaryMap f w (n + m)
  rw [wordPrefix_add, wordPrefix_add, h, prefix_boundaryMap] at he
  rw [prefix_boundaryMap]
  exact List.append_cancel_left he

theorem IsSection.tail_fixed {f : treeSubgroup X} {w : Boundary X} {n : ℕ}
    (h : IsSection f.val (wordPrefix w n) 1) :
    skipLetters (boundaryMap f w) n = skipLetters w n := by
  rw [section_on_suffix (s := 1) h, boundaryMap_one]

variable [TopologicalSpace X] [DiscreteTopology X]

theorem wordPrefix_eventuallyEq (w : Boundary X) (n : ℕ) :
    ∀ᶠ z in 𝓝 w, wordPrefix z n = wordPrefix w n := by
  let r : Boundary X → Fin n → X := fun z i => z i.val
  have hc : Continuous r := continuous_pi fun i => continuous_apply i.val
  have h : {r w} ∈ 𝓝 (r w) :=
    (isOpen_discrete _).mem_nhds (Set.mem_singleton (r w))
  filter_upwards [(hc.tendsto w).eventually h] with z hz
  exact congrArg List.ofFn (show r z = r w from hz)

/-- A trivial section gives a neighborhood on which the map fixes all later letters. -/
theorem IsSection.eventually_tail_fixed {f : treeSubgroup X} {w : Boundary X} {n : ℕ}
    (h : IsSection f.val (wordPrefix w n) 1) :
    ∀ᶠ z in 𝓝 w, skipLetters (boundaryMap f z) n = skipLetters z n := by
  filter_upwards [wordPrefix_eventuallyEq w n] with z hz
  exact IsSection.tail_fixed (hz.symm ▸ h)

end SelfWreathAutomata

end

section

namespace SelfWreathAutomata

open Function

variable {X P : Type} [DecidableEq X] [Group P]

theorem generated_induction {ρ : P →* Equiv.Perm X} {a b : X}
    {M : generated ρ a b → Prop}
    (hroot : ∀ p, M ⟨rooted ρ p, rooted_mem ρ a b p⟩)
    (hdir : ∀ p, M ⟨recursive ρ a b p, recursive_mem ρ a b p⟩)
    (hone : M 1) (hmul : ∀ g h, M g → M h → M (g * h))
    (hinv : ∀ g, M g → M g⁻¹) (g : generated ρ a b) : M g := by
  let H := generated ρ a b
  let K : Subgroup H := {
    carrier := {g | M g}
    one_mem' := hone
    mul_mem' := hmul _ _
    inv_mem' := hinv _
  }
  have hk : H ≤ K.map H.subtype := by
    apply sup_le
    · rintro _ ⟨p, rfl⟩
      exact ⟨_, hroot p, rfl⟩
    · rintro _ ⟨p, rfl⟩
      exact ⟨_, hdir p, rfl⟩
  obtain ⟨q, hq, he⟩ := hk g.property
  have h : q = g := Subtype.ext he
  exact h ▸ hq

/-- Every section is again an element of the same automaton group. -/
theorem generated_sections {ρ : P →* Equiv.Perm X} {a b : X} (g : generated ρ a b) :
    ∀ u : List X, ∃ s : generated ρ a b, IsSection g.val u s.val := by
  apply generated_induction (M := fun f =>
    ∀ u : List X, ∃ s : generated ρ a b, IsSection f.val u s.val) _ _ _ _ _ g
  · intro p u
    cases u with
    | nil => exact ⟨⟨_, rooted_mem ρ a b p⟩, fun _ => rfl⟩
    | cons x xs => exact ⟨1, rooted_section_nonempty (ρ p) x xs⟩
  · intro p u
    have hs := directed_state_isSection a b (ρ p) u
    rcases directed_has_three_states a b (ρ p) u with hs' | hs' | hs'
    · rw [hs'] at hs
      exact ⟨⟨_, recursive_mem ρ a b p⟩, hs⟩
    · rw [hs'] at hs
      exact ⟨⟨_, rooted_mem ρ a b p⟩, hs⟩
    · rw [hs'] at hs
      exact ⟨1, hs⟩
  · exact fun u => ⟨1, IsSection.one u⟩
  · intro f h hf hh u
    obtain ⟨s, hs⟩ := hf (h.val u)
    obtain ⟨t, ht⟩ := hh u
    exact ⟨s * t, hs.mul ht⟩
  · intro f hf u
    obtain ⟨s, hs⟩ := hf (f.val.symm u)
    refine ⟨s⁻¹, ?_⟩
    have he := hs.inv
    rwa [Equiv.apply_symm_apply] at he

noncomputable def generatedSection {ρ : P →* Equiv.Perm X} {a b : X}
    (g : generated ρ a b) (u : List X) : generated ρ a b :=
  (generated_sections g u).choose

theorem generatedSection_spec {ρ : P →* Equiv.Perm X} {a b : X}
    (g : generated ρ a b) (u : List X) :
    IsSection g.val u (generatedSection g u).val :=
  (generated_sections g u).choose_spec

theorem generatedSection_eq_iff {ρ : P →* Equiv.Perm X} {a b : X}
    (g : generated ρ a b) (u : List X) (s : generated ρ a b) :
    generatedSection g u = s ↔ IsSection g.val u s.val :=
  ⟨fun h => h ▸ generatedSection_spec g u, fun h =>
    Subtype.ext ((generatedSection_spec g u).unique h)⟩

theorem generatedSection_mul {ρ : P →* Equiv.Perm X} {a b : X}
    (g h : generated ρ a b) (u : List X) :
    generatedSection (g * h) u = generatedSection g (h.val u) * generatedSection h u :=
  (generatedSection_eq_iff _ _ _).mpr ((generatedSection_spec g (h.val u)).mul (generatedSection_spec h u))

theorem generatedSection_append {ρ : P →* Equiv.Perm X} {a b : X}
    (g : generated ρ a b) (u v : List X) :
    generatedSection g (u ++ v) = generatedSection (generatedSection g u) v :=
  (generatedSection_eq_iff _ _ _).mpr
    ((generatedSection_spec g u).append (generatedSection_spec (generatedSection g u) v))

@[simp] theorem generatedSection_one {ρ : P →* Equiv.Perm X} {a b : X} (u : List X) :
    generatedSection (1 : generated ρ a b) u = 1 :=
  (generatedSection_eq_iff _ _ _).mpr (IsSection.one u)

end SelfWreathAutomata

end

section

namespace SelfWreathAutomata

open Function

variable {X P : Type} [DecidableEq X] [Group P]
variable {ρ : P →* Equiv.Perm X} {a b : X}

abbrev Word (X : Type) (n : ℕ) := {u : List X // u.length = n}

def wordCons {n : ℕ} (x : X) (u : Word X n) : Word X (n + 1) :=
  ⟨x :: u.val, by simp [u.property]⟩

def wordConsEquiv (X : Type) (n : ℕ) : X × Word X n ≃ Word X (n + 1) where
  toFun p := wordCons p.1 p.2
  invFun w := by
    rcases w with ⟨u, hu⟩
    cases u with
    | nil => simp at hu
    | cons x us => exact (x, ⟨us, by simpa using hu⟩)
  left_inv := by rintro ⟨x, u, hu⟩; rfl
  right_inv := by
    rintro ⟨u, hu⟩
    cases u with
    | nil => simp at hu
    | cons x us => rfl

instance wordMulAction (ρ : P →* Equiv.Perm X) (a b : X) (n : ℕ) :
    MulAction (generated ρ a b) (Word X n) where
  smul g u := ⟨g.val u.val,
    ((generated_le_treeSubgroup ρ a b g.property).1 u.val).trans u.property⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

def rootedGenerator (ρ : P →* Equiv.Perm X) (a b : X) (p : P) : generated ρ a b :=
  ⟨rooted ρ p, rooted_mem ρ a b p⟩

def directedGenerator (ρ : P →* Equiv.Perm X) (a b : X) (p : P) : generated ρ a b :=
  ⟨recursive ρ a b p, recursive_mem ρ a b p⟩

theorem rooted_wordCons {n : ℕ} (p : P) (x : X) (u : Word X n) :
    rootedGenerator ρ a b p • wordCons x u = wordCons (ρ p x) u := rfl

theorem directed_wordCons {n : ℕ} (p : P) (x : X) (u : Word X n) :
    directedGenerator ρ a b p • wordCons x u =
      if x = a then wordCons x (directedGenerator ρ a b p • u)
      else if x = b then wordCons x (rootedGenerator ρ a b p • u) else wordCons x u := by
  by_cases hxa : x = a
  · rw [if_pos hxa]
    apply Subtype.ext
    change directed a b (ρ p) (x :: u.val) = x :: directed a b (ρ p) u.val
    conv_lhs => rw [directed_as_pack, pack_cons, if_pos hxa]
  · rw [if_neg hxa]
    by_cases hxb : x = b
    · rw [if_pos hxb]
      apply Subtype.ext
      change directed a b (ρ p) (x :: u.val) = x :: root (ρ p) u.val
      rw [directed_as_pack, pack_cons, if_neg hxa, if_pos hxb]
    · rw [if_neg hxb]
      apply Subtype.ext
      change directed a b (ρ p) (x :: u.val) = x :: u.val
      rw [directed_as_pack, pack_cons, if_neg hxa, if_neg hxb]
      rfl

def generatorSet (ρ : P →* Equiv.Perm X) (a b : X) : Set (generated ρ a b) :=
  Set.range (rootedGenerator ρ a b) ∪ Set.range (directedGenerator ρ a b)

theorem closure_generatorSet (ρ : P →* Equiv.Perm X) (a b : X) :
    Subgroup.closure (generatorSet ρ a b) = ⊤ := by
  apply top_unique
  intro g _
  exact generated_induction (M := fun h => h ∈ Subgroup.closure (generatorSet ρ a b))
    (fun p => Subgroup.subset_closure (Or.inl ⟨p, rfl⟩))
    (fun p => Subgroup.subset_closure (Or.inr ⟨p, rfl⟩))
    (Subgroup.one_mem _) (fun _ _ => Subgroup.mul_mem _) (fun _ => Subgroup.inv_mem _) g

end SelfWreathAutomata

end

section

-- Prove2me | Definitions.hex_6b.hex_1b.Def_HomeomorphAction
-- name    : HomeomorphAction
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-10-06T10:43:45.064788+00:00
-- url     : https://prove2.me/theorems/6b1b59b6-feec-409b-ae29-db476c157c19
-- title:
--   Homeomorphism groups act on their spaces — f • x = f x
-- statement:
--   `HomeomorphAction.applyMulAction` makes the group of homeomorphisms of a topological space $X$ (`X ≃ₜ X`, with composition as multiplication) act on $X$ by evaluation: $f \cdot x = f(x)$.
--
--   Every subgroup of `OnePoint ℝ ≃ₜ OnePoint ℝ`, the homeomorphisms of the projective line $\mathbf P^1 = \mathbb R \cup \{\infty\}$, then acts on $\mathbf P^1$ by restricting this action. This is how the statements of the package act with Monod's groups $H$ (`Monod.Hpp`) and $H(\mathbb Z)$ (`Monod.H ⊥`) and their subgroups, as in Juschenko, Matte Bon, Monod and de la Salle (§6, p. 22), where these groups act on the line by evaluation.
-- source:
--   Standalone definition: the action of the homeomorphism group of a space on the space, f • x = f x, used for the action of subgroups of Monod's groups on P¹ in Juschenko, K., Matte Bon, N., Monod, N. and de la Salle, M., Extensive amenability and an application to interval exchanges, Ergodic Theory Dynam. Systems 38 (2018) 195–219, https://doi.org/10.1017/etds.2016.32 (arXiv:1503.04977v1, whose page numbers are used), p. 22, §6


/-!
# The action of homeomorphisms on their space

The homeomorphism group of a topological space acts on the space by evaluation.
-/

/-- The action of the homeomorphism group of a topological space `X` on `X`: `f • x = f x`. -/
instance HomeomorphAction.applyMulAction {X : Type*} [TopologicalSpace X] :
    MulAction (X ≃ₜ X) X where
  smul f x := f x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

end

section

-- Prove2me | Definitions.hex_8c.hex_4f.Def_GermGroupoid
-- name    : GermGroupoid
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-10-06T17:06:08.253979+00:00
-- url     : https://prove2.me/theorems/8c4f9e4d-0d76-4923-b830-f48a5978384e
-- title:
--   Groupoids of germs — germs in a pseudogroup, the topological full group, the group of germs at a point
-- statement:
--   Germs of homeomorphisms of a topological space $X$, after Juschenko, Nekrashevych and de la Salle (§1, p. 2, and §3.1, p. 6).
--
--   A groupoid of germs of homeomorphisms of $X$ is given by a pseudogroup $\mathcal H$: a Mathlib `StructureGroupoid X`, a set of homeomorphisms between open subsets of $X$ (`OpenPartialHomeomorph X X`) that contains the identity and is closed under composition, inverses, and gluing of local pieces. Its germs are the germs of its members. The groupoids of germs represented this way are the open ones in the topology of JNdlS §3.1 (“The groupoid of germs has a natural topology defined by the basis of open sets of the form $\{(g, x) : x \in U\}$”), since with the germ of a member at $x$ it contains the germs of that member at the nearby points.
--
--   - `GermMem 𝓗 f x`: the germ of the homeomorphism $f$ of $X$ at $x$ belongs to $\mathcal H$, that is, some member $e$ of $\mathcal H$ is defined at $x$ and agrees with $f$ on a neighbourhood of $x$. JNdlS p. 6: “Let $G$ be a group acting faithfully by homeomorphisms on a topological space $\mathcal X$. A germ of the action is an equivalence class of pairs $(g, x) \in G \times X$, where two germs $(g_1, x_1)$ and $(g_2, x_2)$ are equal if and only if $x_1 = x_2$, and there exists a neighborhood $U$ of $x_1$ such that $g_1|_U = g_2|_U$.”
--   - `fullGroup 𝓗`, the topological full group $[[\mathcal H]]$: the homeomorphisms of $X$ all of whose germs belong to $\mathcal H$, as a subgroup of `X ≃ₜ X`. JNdlS p. 6: “The topological full group of a groupoid of germs $\mathcal G$, denoted $[[\mathcal G]]$ is the set of all homeomorphisms $F : X \to X$ such that all germs of $F$ belong to $\mathcal G$.”
--   - `germKernel G x` and `GermGroup G x`, for a group $G$ of homeomorphisms of $X$ (a subgroup of `X ≃ₜ X`): the elements of the stabilizer of $x$ that act trivially on a neighbourhood of $x$, a normal subgroup of the stabilizer, and the quotient, the group of germs of $G$ at $x$. JNdlS p. 2: “If $G$ is a group acting by homeomorphisms on a topological space $\mathcal X$, then by $[[G]]$ we denote the full topological group of the action, […]. For $x \in \mathcal X$ the group of germs of $G$ at $x$ is the quotient of the stabilizer of $x$ by the subgroup of elements acting trivially on a neighborhood of $x$.” On p. 6 this is the isotropy group $\mathcal G_x$ of the groupoid of germs of $G$.
--
--   Homeomorphisms act on $X$ by evaluation (`HomeomorphAction.applyMulAction`), and a subgroup $G$ acts through it.
-- source:
--   Juschenko, K., Nekrashevych, V. and de la Salle, M., Extensions of amenable groups by recurrent groupoids, Invent. Math. 206 (2016) 837–867, https://doi.org/10.1007/s00222-016-0664-6 (arXiv:1305.2637v2, whose page numbers are used), §1, p. 2, and §3.1, p. 6 (germs, groupoids of germs, the topological full group, the group of germs at a point)


/-!
# Groupoids of germs and topological full groups

K. Juschenko, V. Nekrashevych and M. de la Salle, *Extensions of amenable groups by recurrent
groupoids*, Invent. Math. 206 (2016) 837–867 (arXiv:1305.2637v2, whose page numbers are used),
§3.1, p. 6; K. Juschenko, N. Matte Bon, N. Monod and M. de la Salle, *Extensive amenability and
an application to interval exchanges*, Ergodic Theory Dynam. Systems 38 (2018) 195–219
(arXiv:1503.04977v1), p. 23.

A groupoid of germs of homeomorphisms of `X` is given by a pseudogroup: a Mathlib
`StructureGroupoid X`, a set of homeomorphisms between open subsets of `X` closed under
composition, inverses and gluing. Its germs are the germs of its members.
-/

namespace GermGroupoid

open Topology

variable {X : Type*} [TopologicalSpace X]

/-- JNdlS §3.1: the germ of the homeomorphism `f` at `x` belongs to the groupoid of germs of the
pseudogroup `𝓗`: near `x`, `f` agrees with a member of `𝓗` whose domain contains `x`. -/
def GermMem (𝓗 : StructureGroupoid X) (f : X ≃ₜ X) (x : X) : Prop :=
  ∃ e ∈ 𝓗, x ∈ e.source ∧ ∀ᶠ y in 𝓝 x, f y = e y

/-- JNdlS §3.1, p. 6: the topological full group `[[𝓗]]`, the homeomorphisms of `X` all of whose
germs belong to `𝓗`. -/
def fullGroup (𝓗 : StructureGroupoid X) : Subgroup (X ≃ₜ X) where
  carrier := {f | ∀ x, GermMem 𝓗 f x}
  one_mem' x := ⟨OpenPartialHomeomorph.refl X, 𝓗.id_mem, by simp,
    Filter.Eventually.of_forall fun _ => rfl⟩
  mul_mem' {f g} hf hg x := by
    obtain ⟨e₂, he₂, hx₂, hg₂⟩ := hg x
    obtain ⟨e₁, he₁, hx₁, hf₁⟩ := hf (g x)
    have hgx : g x = e₂ x := hg₂.self_of_nhds
    refine ⟨e₂.trans e₁, 𝓗.trans he₂ he₁, ?_, ?_⟩
    · simp only [OpenPartialHomeomorph.trans_source, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨hx₂, hgx ▸ hx₁⟩
    · have hcont : Filter.Tendsto g (𝓝 x) (𝓝 (g x)) := g.continuous.tendsto x
      filter_upwards [hg₂, hcont.eventually hf₁] with y hy hfy
      change f (g y) = e₁ (e₂ y)
      rw [hfy, hy]
  inv_mem' {f} hf x := by
    obtain ⟨e, he, hxe, hfe⟩ := hf (f.symm x)
    have hfx : f (f.symm x) = e (f.symm x) := hfe.self_of_nhds
    simp only [Homeomorph.apply_symm_apply] at hfx
    refine ⟨e.symm, 𝓗.symm he, ?_, ?_⟩
    · simp only [OpenPartialHomeomorph.symm_source]
      rw [hfx]
      exact e.map_source hxe
    · have hU : {y | f y = e y} ∩ e.source ∈ 𝓝 (f.symm x) :=
        Filter.inter_mem hfe (e.open_source.mem_nhds hxe)
      have hV : f '' ({y | f y = e y} ∩ e.source) ∈ 𝓝 x := by
        have := f.isOpenMap.image_mem_nhds hU
        simpa using this
      filter_upwards [hV] with z hz
      obtain ⟨y, ⟨hy, hys⟩, rfl⟩ := hz
      show f.symm (f y) = e.symm (f y)
      rw [Homeomorph.symm_apply_apply, show f y = e y from hy, e.left_inv hys]

/-- The elements of `G` fixing `x` that act trivially on a neighbourhood of `x`. -/
def germKernel (G : Subgroup (X ≃ₜ X)) (x : X) : Subgroup (MulAction.stabilizer G x) where
  carrier := {g | ∀ᶠ y in 𝓝 x, ((g : G) : X ≃ₜ X) y = y}
  one_mem' := Filter.Eventually.of_forall fun _ => rfl
  mul_mem' {a b} ha hb := by
    have hb' : Filter.Tendsto ((b : G) : X ≃ₜ X) (𝓝 x) (𝓝 x) := by
      have h := ((b : G) : X ≃ₜ X).continuous.tendsto x
      have hbx : ((b : G) : X ≃ₜ X) x = x := b.2
      rwa [hbx] at h
    filter_upwards [hb, hb'.eventually ha] with y hy hay
    show ((a : G) : X ≃ₜ X) (((b : G) : X ≃ₜ X) y) = y
    rw [hy, show ((a : G) : X ≃ₜ X) y = y by rw [← hy]; exact hay]
  inv_mem' {a} ha := by
    filter_upwards [ha] with y hy
    show ((a : G) : X ≃ₜ X).symm y = y
    conv_lhs => rw [← hy]
    exact ((a : G) : X ≃ₜ X).symm_apply_apply y

instance (G : Subgroup (X ≃ₜ X)) (x : X) : (germKernel G x).Normal := by
  refine ⟨fun n hn g => ?_⟩
  have hgx : ((g : G) : X ≃ₜ X) x = x := g.2
  have hg : Filter.Tendsto ((g : G) : X ≃ₜ X).symm (𝓝 x) (𝓝 x) := by
    have h := ((g : G) : X ≃ₜ X).symm.continuous.tendsto x
    have : ((g : G) : X ≃ₜ X).symm x = x :=
      (((g : G) : X ≃ₜ X).symm_apply_eq).2 hgx.symm
    rwa [this] at h
  have hn' : ∀ᶠ y in 𝓝 x, ((n : G) : X ≃ₜ X) y = y := hn
  show ∀ᶠ y in 𝓝 x, ((g * n * g⁻¹ : MulAction.stabilizer G x) : X ≃ₜ X) y = y
  filter_upwards [hg.eventually hn'] with y hy
  change ((g : G) : X ≃ₜ X) (((n : G) : X ≃ₜ X) (((g : G) : X ≃ₜ X).symm y)) = y
  rw [hy, Homeomorph.apply_symm_apply]

/-- JNdlS §1, p. 2, and §3.1, p. 6: the group of germs of `G` at `x` (the isotropy group of the
groupoid of germs of `G` at `x`): the stabilizer of `x` in `G` modulo the elements acting
trivially on a neighbourhood of `x`. -/
abbrev GermGroup (G : Subgroup (X ≃ₜ X)) (x : X) : Type _ :=
  MulAction.stabilizer G x ⧸ germKernel G x

end GermGroupoid

end

section

namespace SelfWreathAutomata

open Set Filter OpenPartialHomeomorph
open scoped Topology

variable {W X : Type*} [TopologicalSpace W]

/-- A map has a tail-preserving germ if some neighborhood admits a common
depth beyond which every letter is preserved. -/
def PreservesTailNear (letters : W → ℕ → X) (f : W → W) (x : W) : Prop :=
  ∃ n : ℕ, ∀ᶠ z in 𝓝 x, ∀ i ≥ n, letters (f z) i = letters z i

private theorem preservesTailNear_congr (letters : W → ℕ → X)
    {f g : W → W} {x : W} (h : f =ᶠ[𝓝 x] g) :
    PreservesTailNear letters f x ↔ PreservesTailNear letters g x := by
  refine ⟨fun ⟨n, hn⟩ => ⟨n, ?_⟩, fun ⟨n, hn⟩ => ⟨n, ?_⟩⟩
  · filter_upwards [hn, h] with z hz heq i hi
    rw [← heq]
    exact hz i hi
  · filter_upwards [hn, h] with z hz heq i hi
    rw [heq]
    exact hz i hi

def tailGroupoid (letters : W → ℕ → X) : StructureGroupoid W where
  members := {e | ∀ x ∈ e.source, PreservesTailNear letters e x}
  trans' e e' he he' := by
    intro x hx
    have hx' : x ∈ e.source ∧ e x ∈ e'.source := by
      simpa only [trans_source, mem_inter_iff, mem_preimage] using hx
    obtain ⟨n, hn⟩ := he x hx'.1
    obtain ⟨m, hm⟩ := he' (e x) hx'.2
    refine ⟨max n m, ?_⟩
    filter_upwards [hn, (e.continuousAt hx'.1).eventually hm] with z hz hz' i hi
    exact (hz' i ((le_max_right _ _).trans hi)).trans (hz i ((le_max_left _ _).trans hi))
  symm' e he := by
    intro x hx
    have hx' : x ∈ e.target := hx
    obtain ⟨n, hn⟩ := he (e.symm x) (e.map_target hx')
    refine ⟨n, ?_⟩
    filter_upwards [(e.continuousAt_symm hx').eventually hn, e.open_target.mem_nhds hx'] with z hz hzt i hi
    have h := hz i hi
    rw [e.right_inv hzt] at h
    exact h.symm
  id_mem' := by
    intro x _
    exact ⟨0, Eventually.of_forall fun _ _ _ => rfl⟩
  locality' e he := by
    intro x hx
    obtain ⟨s, hs, hxs, hmem⟩ := he x hx
    apply hmem x
    rw [e.restr_source' s hs]
    exact ⟨hx, hxs⟩
  mem_of_eqOnSource' e e' he heq := by
    intro x hx
    have heq' : e'.source = e.source ∧ EqOn e' e e'.source := heq
    have hx' : x ∈ e.source := heq'.1 ▸ hx
    have hsource : ∀ᶠ z in 𝓝 x, z ∈ e'.source := e'.open_source.mem_nhds hx
    exact (preservesTailNear_congr letters (hsource.mono fun _ hz => heq'.2 hz)).mpr (he x hx')

theorem tail_germ_iff (letters : W → ℕ → X) (f : W ≃ₜ W) (x : W) :
    GermGroupoid.GermMem (tailGroupoid letters) f x ↔ PreservesTailNear letters f x := by
  constructor
  · rintro ⟨e, he, hx, heq⟩
    exact (preservesTailNear_congr letters heq).mpr (he x hx)
  · rintro ⟨n, hn⟩
    obtain ⟨s, hs, hsopen, hxs⟩ := mem_nhds_iff.mp hn
    let e := f.toOpenPartialHomeomorph.restr s
    have hes : e.source = s := by
      rw [f.toOpenPartialHomeomorph.restr_source' s hsopen]
      simp
    refine ⟨e, ?_, hes.symm ▸ hxs, Eventually.of_forall fun _ => rfl⟩
    intro y hys
    rw [hes] at hys
    have hnear : ∀ᶠ z in 𝓝 y, z ∈ s := hsopen.mem_nhds hys
    exact ⟨n, hnear.mono hs⟩

end SelfWreathAutomata

end

section

namespace SelfWreathAutomata

open scoped Topology

variable {X : Type} [DecidableEq X]

/-- A directed generator has trivial section two levels below any non-spine letter. -/
theorem directed_section_off_spine (a b : X) (p : Equiv.Perm X) {w : Boundary X}
    {i : ℕ} (hi : w i ≠ a) :
    IsSection (directed a b p) (wordPrefix w (i + 2)) 1 := by
  have he : directedState a b p (wordPrefix w (i + 2)) = 1 := by
    by_contra hn
    have hget : i < (wordPrefix w (i + 2)).length := by simp
    rcases directed_state_support a b p _ hn with h | ⟨n, h⟩
    · have hx := List.getElem_of_eq h hget
      exact hi (by simpa only [prefix_get, List.getElem_replicate] using hx)
    · have hlen := congrArg List.length h
      simp only [prefix_length, List.length_append, List.length_replicate, List.length_singleton] at hlen
      have hni : i < (List.replicate n a).length := by simp; omega
      have hx := List.getElem_of_eq h hget
      exact hi (by simpa only [prefix_get, List.getElem_append_left hni, List.getElem_replicate] using hx)
  rw [← he]
  exact directed_state_isSection a b p _

@[simp] theorem directed_fixes_spine_prefix (a b : X) (p : Equiv.Perm X) (n : ℕ) :
    directed a b p (List.replicate n a) = List.replicate n a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, directed_as_pack, pack_cons, if_pos rfl]
    rw [ih]

theorem directed_fixes_spine (a b : X) (p : Equiv.Perm X) :
    boundaryMap ⟨directed a b p, directed_mem_treeSubgroup a b p⟩ (fun _ => a) = fun _ => a := by
  have hp (n : ℕ) : wordPrefix (fun _ => a) n = List.replicate n a := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp
  apply prefix_ext
  intro n
  rw [prefix_boundaryMap, hp, Subtype.coe_mk, directed_fixes_spine_prefix]

theorem directed_changes_finitely_many_letters (a b : X) (p : Equiv.Perm X) (w : Boundary X) :
    ∃ n, skipLetters (boundaryMap ⟨directed a b p, directed_mem_treeSubgroup a b p⟩ w) n =
      skipLetters w n := by
  by_cases hw : w = fun _ => a
  · exact ⟨0, by rw [hw, directed_fixes_spine]⟩
  · have hi : ∃ i, w i ≠ a := by
      contrapose! hw
      exact funext hw
    obtain ⟨i, hi⟩ := hi
    exact ⟨i + 2, (directed_section_off_spine a b p hi).tail_fixed⟩

variable [TopologicalSpace X] [DiscreteTopology X]

theorem directed_preservesTailNear_off_spine (a b : X) (p : Equiv.Perm X) {w : Boundary X}
    (hw : w ≠ fun _ => a) :
    PreservesTailNear (fun z : Boundary X => z)
      (boundaryMap ⟨directed a b p, directed_mem_treeSubgroup a b p⟩) w := by
  have hi : ∃ i, w i ≠ a := by
    contrapose! hw
    exact funext hw
  obtain ⟨i, hi⟩ := hi
  refine ⟨i + 2, ?_⟩
  have hsec := (directed_section_off_spine a b p hi).eventually_tail_fixed
    (f := ⟨directed a b p, directed_mem_treeSubgroup a b p⟩)
  filter_upwards [hsec] with z hz j hj
  have he := congrFun hz (j - (i + 2))
  simpa only [skipLetters, Nat.add_sub_of_le hj] using he

end SelfWreathAutomata

end

section

namespace SelfWreathAutomata

open Set Filter
open scoped Topology

section CoordinateMaps

variable {W X : Type*} [TopologicalSpace W]
variable (letters : W → ℕ → X)

private theorem preservesTailNear_comp {f g : W ≃ₜ W} {x : W}
    (hf : PreservesTailNear letters f (g x)) (hg : PreservesTailNear letters g x) :
    PreservesTailNear letters (f * g : W ≃ₜ W) x := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  refine ⟨max n m, ?_⟩
  filter_upwards [g.continuous.continuousAt.eventually hn, hm] with z hf' hg' i hi
  exact (hf' i ((le_max_left _ _).trans hi)).trans (hg' i ((le_max_right _ _).trans hi))

private theorem preservesTailNear_inv {f : W ≃ₜ W} {x : W}
    (h : PreservesTailNear letters f (f.symm x)) : PreservesTailNear letters f.symm x := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  filter_upwards [f.symm.continuous.continuousAt.eventually hn] with z hz i hi
  have h := hz i hi
  rw [f.apply_symm_apply] at h
  exact h.symm

/-- Homeomorphisms with finitely many germs that fail to preserve tails. -/
def finiteTailSingular (letters : W → ℕ → X) : Subgroup (W ≃ₜ W) where
  carrier := {f | {x | ¬ PreservesTailNear letters f x}.Finite}
  one_mem' := by
    have h : {x | ¬ PreservesTailNear letters (1 : W ≃ₜ W) x} = ∅ := by
      ext x
      exact iff_false_intro fun hx => hx ⟨0, Eventually.of_forall fun _ _ _ => rfl⟩
    change {x | ¬ PreservesTailNear letters (1 : W ≃ₜ W) x}.Finite
    rw [h]
    exact finite_empty
  mul_mem' {f g} hf hg := by
    apply ((hf.preimage g.injective.injOn).union hg).subset
    intro x
    contrapose!
    simp only [mem_union, mem_preimage, mem_ofPred_eq, not_or, not_not]
    exact fun h => preservesTailNear_comp letters h.1 h.2
  inv_mem' {f} hf := by
    apply (hf.preimage f.symm.injective.injOn).subset
    intro x
    contrapose!
    simp only [mem_preimage, mem_ofPred_eq, not_not]
    exact preservesTailNear_inv letters

theorem finite_germs_of_mem_finiteTailSingular {f : W ≃ₜ W}
    (hf : f ∈ finiteTailSingular letters) :
    {x | ¬ GermGroupoid.GermMem (tailGroupoid letters) f x}.Finite := by
  rw [show {x | ¬ GermGroupoid.GermMem (tailGroupoid letters) f x} =
    {x | ¬ PreservesTailNear letters f x} by ext x; rw [mem_ofPred_eq, mem_ofPred_eq, tail_germ_iff]]
  exact hf

end CoordinateMaps

section Specialization

variable {X : Type} [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X]

omit [DecidableEq X] in
theorem rooted_mem_finiteTailSingular (p : Equiv.Perm X) :
    boundaryAction ⟨root p, root_mem_treeSubgroup p⟩ ∈ finiteTailSingular (id : Boundary X → _) := by
  have h : ∀ w : Boundary X, PreservesTailNear (id : Boundary X → _)
      (boundaryAction ⟨root p, root_mem_treeSubgroup p⟩) w := by
    intro w
    have he : wordPrefix w 1 = [w 0] := by simp [wordPrefix, List.ofFn_succ]
    have hs : IsSection (root p) (wordPrefix w 1) 1 := by
      rw [he]
      exact rooted_section_nonempty p (w 0) []
    have htail := hs.eventually_tail_fixed (f := ⟨root p, root_mem_treeSubgroup p⟩)
    refine ⟨1, ?_⟩
    filter_upwards [htail] with z hz i hi
    have heq := congrFun hz (i - 1)
    change boundaryMap ⟨root p, root_mem_treeSubgroup p⟩ z i = z i
    simpa only [skipLetters, Nat.add_sub_of_le hi] using heq
  have heq : {w | ¬ PreservesTailNear (id : Boundary X → _)
      (boundaryAction ⟨root p, root_mem_treeSubgroup p⟩) w} = ∅ := by
    ext w
    exact iff_false_intro fun hw => hw (h w)
  change {w | ¬ PreservesTailNear (id : Boundary X → _)
      (boundaryAction ⟨root p, root_mem_treeSubgroup p⟩) w}.Finite
  rw [heq]
  exact finite_empty

theorem directed_mem_finiteTailSingular (a b : X) (p : Equiv.Perm X) :
    boundaryAction ⟨directed a b p, directed_mem_treeSubgroup a b p⟩ ∈
      finiteTailSingular (id : Boundary X → _) := by
  change {w | ¬ PreservesTailNear (id : Boundary X → _)
    (boundaryAction ⟨directed a b p, directed_mem_treeSubgroup a b p⟩) w}.Finite
  refine (finite_singleton (fun _ : ℕ => a)).subset ?_
  intro w hw
  by_contra h
  exact hw (directed_preservesTailNear_off_spine a b p h)

/-- The faithful boundary representation of a group generated by rooted and directed copies. -/
def generatedBoundary {P : Type} [Group P] (ρ : P →* Equiv.Perm X) (a b : X) :
    generated ρ a b →* (Boundary X ≃ₜ Boundary X) :=
  boundaryAction.comp (Subgroup.inclusion (generated_le_treeSubgroup ρ a b))

theorem generatedBoundary_injective {P : Type} [Group P] (ρ : P →* Equiv.Perm X) (a b : X) :
    Function.Injective (generatedBoundary ρ a b) :=
  (boundaryAction_injective a).comp (Subgroup.inclusion_injective _)

theorem generatedBoundary_finite_singular {P : Type} [Group P] (ρ : P →* Equiv.Perm X) (a b : X) :
    ∀ g ∈ (generatedBoundary ρ a b).range,
      {w | ¬ GermGroupoid.GermMem (tailGroupoid (id : Boundary X → _)) g w}.Finite := by
  let F := finiteTailSingular (id : Boundary X → _)
  let K := (F.comap boundaryAction).map (treeSubgroup X).subtype
  have hK : generated ρ a b ≤ K := by
    apply sup_le
    · rintro _ ⟨p, rfl⟩
      exact ⟨⟨root (ρ p), root_mem_treeSubgroup (ρ p)⟩, rooted_mem_finiteTailSingular (ρ p), rfl⟩
    · rintro _ ⟨p, rfl⟩
      exact ⟨⟨directed a b (ρ p), directed_mem_treeSubgroup a b (ρ p)⟩,
        directed_mem_finiteTailSingular a b (ρ p), rfl⟩
  rintro _ ⟨g, rfl⟩
  obtain ⟨k, hk, he⟩ := hK g.property
  have heq : Subgroup.inclusion (generated_le_treeSubgroup ρ a b) g = k :=
    Subtype.ext he.symm
  apply finite_germs_of_mem_finiteTailSingular
  change boundaryAction (Subgroup.inclusion (generated_le_treeSubgroup ρ a b) g) ∈ F
  rw [heq]
  exact hk

end Specialization

end SelfWreathAutomata

end

section

namespace SelfWreathAutomata

open Set Filter
open scoped Topology

variable {X : Type}

/-- Words satisfying this relation differ at only finitely many positions. -/
def SameTail (u v : Boundary X) : Prop := ∃ n : ℕ, ∀ i ≥ n, u i = v i

theorem sameTail_refl (u : Boundary X) : SameTail u u := ⟨0, fun _ _ => rfl⟩

theorem SameTail.symm {u v : Boundary X} (h : SameTail u v) : SameTail v u :=
  ⟨h.choose, fun i hi => (h.choose_spec i hi).symm⟩

theorem SameTail.trans {u v w : Boundary X} (hu : SameTail u v) (hv : SameTail v w) :
    SameTail u w := by
  obtain ⟨n, hn⟩ := hu
  obtain ⟨m, hm⟩ := hv
  exact ⟨max n m, fun i hi =>
    (hn i ((le_max_left _ _).trans hi)).trans (hm i ((le_max_right _ _).trans hi))⟩

abbrev ConstantTail (a : X) := {w : Boundary X // SameTail w (fun _ => a)}

variable [TopologicalSpace X]

/-- Homeomorphisms that preserve the cofinality class of each word. -/
def tailClassPreserving (X : Type) [TopologicalSpace X] : Subgroup (Boundary X ≃ₜ Boundary X) where
  carrier := {f | ∀ w, SameTail (f w) w}
  one_mem' := sameTail_refl
  mul_mem' {f g} hf hg := fun w => (hf (g w)).trans (hg w)
  inv_mem' {f} hf := by
    intro w
    have hw := hf (f.symm w)
    rw [f.apply_symm_apply] at hw
    exact hw.symm

def restrictConstantTail (a : X) : tailClassPreserving X →* (ConstantTail a ≃ₜ ConstantTail a) where
  toFun f := {
    toFun := fun w => ⟨f.val w.val, (f.property w.val).trans w.property⟩
    invFun := fun w => ⟨f.val.symm w.val, ((f⁻¹ : tailClassPreserving X).property w.val).trans w.property⟩
    left_inv := fun w => Subtype.ext (f.val.symm_apply_apply w.val)
    right_inv := fun w => Subtype.ext (f.val.apply_symm_apply w.val)
    continuous_toFun := (f.val.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (f.val.symm.continuous.comp continuous_subtype_val).subtype_mk _
  }
  map_one' := Homeomorph.ext fun _ => rfl
  map_mul' _ _ := Homeomorph.ext fun _ => rfl

omit [TopologicalSpace X] in
private theorem sameTail_of_skipLetters {u v : Boundary X} {n : ℕ}
    (h : skipLetters u n = skipLetters v n) : SameTail u v := by
  refine ⟨n, fun i hi => ?_⟩
  have he := congrFun h (i - n)
  simpa only [skipLetters, Nat.add_sub_of_le hi] using he

variable [DecidableEq X] [DiscreteTopology X]

omit [DecidableEq X] in
private theorem rooted_tailClassPreserving (p : Equiv.Perm X) :
    boundaryAction ⟨root p, root_mem_treeSubgroup p⟩ ∈ tailClassPreserving X := by
  intro w
  have he : wordPrefix w 1 = [w 0] := by simp [wordPrefix, List.ofFn_succ]
  have hs : IsSection (root p) (wordPrefix w 1) 1 := by
    rw [he]
    exact rooted_section_nonempty p (w 0) []
  exact sameTail_of_skipLetters (hs.tail_fixed (f := ⟨root p, root_mem_treeSubgroup p⟩))

private theorem directed_tailClassPreserving (a b : X) (p : Equiv.Perm X) :
    boundaryAction ⟨directed a b p, directed_mem_treeSubgroup a b p⟩ ∈ tailClassPreserving X := by
  intro w
  obtain ⟨_, h⟩ := directed_changes_finitely_many_letters a b p w
  exact sameTail_of_skipLetters h

private theorem generatedBoundary_tailClassPreserving {P : Type} [Group P]
    (ρ : P →* Equiv.Perm X) (a b : X) (g : generated ρ a b) :
    generatedBoundary ρ a b g ∈ tailClassPreserving X := by
  let F := tailClassPreserving X
  let K := (F.comap boundaryAction).map (treeSubgroup X).subtype
  have hK : generated ρ a b ≤ K := by
    apply sup_le
    · rintro _ ⟨p, rfl⟩
      exact ⟨⟨root (ρ p), root_mem_treeSubgroup (ρ p)⟩, rooted_tailClassPreserving (ρ p), rfl⟩
    · rintro _ ⟨p, rfl⟩
      exact ⟨⟨directed a b (ρ p), directed_mem_treeSubgroup a b (ρ p)⟩,
        directed_tailClassPreserving a b (ρ p), rfl⟩
  obtain ⟨k, hk, he⟩ := hK g.property
  have heq : Subgroup.inclusion (generated_le_treeSubgroup ρ a b) g = k := Subtype.ext he.symm
  change boundaryAction (Subgroup.inclusion (generated_le_treeSubgroup ρ a b) g) ∈ F
  rw [heq]
  exact hk

def generatedConstantTail {P : Type} [Group P] (ρ : P →* Equiv.Perm X) (a b : X) :
    generated ρ a b →* (ConstantTail a ≃ₜ ConstantTail a) :=
  (restrictConstantTail a).comp ((generatedBoundary ρ a b).codRestrict (tailClassPreserving X)
    (generatedBoundary_tailClassPreserving ρ a b))

theorem generatedConstantTail_injective {P : Type} [Group P]
    (ρ : P →* Equiv.Perm X) (a b : X) : Function.Injective (generatedConstantTail ρ a b) := by
  intro f g hfg
  apply Subtype.ext
  apply Equiv.ext
  intro w
  let z : ConstantTail a := ⟨fun i => w[i]?.getD a, w.length, fun i hi => by
    simp [List.getElem?_eq_none hi]⟩
  have hz : wordPrefix z.val w.length = w := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp [z, List.getElem?_eq_getElem hi₂]
  have he := congrArg (fun h : ConstantTail a ≃ₜ ConstantTail a => wordPrefix (h z).val w.length) hfg
  change wordPrefix (boundaryMap ⟨f.val, generated_le_treeSubgroup ρ a b f.property⟩ z.val) w.length =
    wordPrefix (boundaryMap ⟨g.val, generated_le_treeSubgroup ρ a b g.property⟩ z.val) w.length at he
  rw [prefix_boundaryMap, prefix_boundaryMap, hz] at he
  exact he

theorem generatedConstantTail_finite_singular {P : Type} [Group P]
    (ρ : P →* Equiv.Perm X) (a b : X) :
    ∀ g ∈ (generatedConstantTail ρ a b).range,
      {w | ¬ GermGroupoid.GermMem (tailGroupoid (Subtype.val : ConstantTail a → _)) g w}.Finite := by
  rintro _ ⟨g, rfl⟩
  have hfull := generatedBoundary_finite_singular ρ a b _
    ⟨g, rfl⟩
  apply (hfull.preimage (Subtype.val_injective.injOn)).subset
  intro w
  contrapose!
  simp only [mem_ofPred_eq, mem_preimage, not_not, tail_germ_iff]
  rintro ⟨n, hn⟩
  exact ⟨n, (continuous_subtype_val.continuousAt (x := w)).eventually hn⟩

end SelfWreathAutomata

end

section

namespace SelfWreathAutomata

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [DiscreteTopology X]

theorem wordPrefix_generatedConstantTail
    {a : X} [DecidableEq X] {P : Type} [Group P] {ρ : P →* Equiv.Perm X} {b : X}
    (g : generated ρ a b) (z : ConstantTail a) (n : ℕ) :
    wordPrefix (generatedConstantTail ρ a b g z).val n = g.val (wordPrefix z.val n) :=
  prefix_boundaryMap (Subgroup.inclusion (generated_le_treeSubgroup ρ a b) g) z.val n

/-- Extend any finite prefix to an eventually constant word. -/
def extendWord (a : X) (u : List X) : ConstantTail a :=
  ⟨fun i => u[i]?.getD a, u.length, fun i hi => by simp [List.getElem?_eq_none hi]⟩

omit [TopologicalSpace X] [DiscreteTopology X] in
@[simp] theorem wordPrefix_extendWord (a : X) (u : List X) :
    wordPrefix (extendWord a u).val u.length = u := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [extendWord, List.getElem?_eq_getElem h₂]

omit [TopologicalSpace X] [DiscreteTopology X] in
private theorem wordPrefix_append_extendWord (a : X) (u v : List X) :
    wordPrefix (extendWord a (u ++ v)).val u.length = u := by
  have h := take_prefix (extendWord a (u ++ v)).val
    (n := u.length) (m := (u ++ v).length) (by simp)
  rw [wordPrefix_extendWord, List.take_left] at h
  exact h.symm

omit [DiscreteTopology X] in
/-- Every neighborhood of an eventually constant word contains a prefix cylinder. -/
theorem exists_prefix_cylinder {a : X} {w : ConstantTail a} {C : Set (ConstantTail a)}
    (hC : C ∈ 𝓝 w) :
    ∃ n : ℕ, ∀ z : ConstantTail a, wordPrefix z.val n = wordPrefix w.val n → z ∈ C := by
  classical
  obtain ⟨U, hU, hUopen, hw⟩ := mem_nhds_iff.mp hC
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hUopen
  obtain ⟨I, s, hIs, hsub⟩ := isOpen_pi_iff.mp hV w.val hw
  refine ⟨I.sup (fun i => i + 1), fun z hz => hU (hsub ?_)⟩
  intro i hi
  have hlt : i < (wordPrefix z.val (I.sup (fun j => j + 1))).length := by
    rw [prefix_length]
    exact Finset.le_sup (f := fun j => j + 1) hi
  have h := List.getElem_of_eq hz hlt
  simp only [prefix_get] at h
  rw [h]
  exact (hIs i hi).2

theorem prefix_cylinder_eventually {a : X} (w : ConstantTail a) (n : ℕ) :
    ∀ᶠ z in 𝓝 w, wordPrefix z.val n = wordPrefix w.val n :=
  continuous_subtype_val.continuousAt.eventually (wordPrefix_eventuallyEq w.val n)

private theorem section_trivial_of_tail_in_cylinder
    {a : X} [DecidableEq X] {P : Type} [Group P] {ρ : P →* Equiv.Perm X} {b : X}
    (g : generated ρ a b) (u : List X) {s : TreePerm X} (hs : IsSection g.val u s)
    (hf : ∀ z : ConstantTail a, wordPrefix z.val u.length = u →
      ∀ i ≥ u.length, (generatedConstantTail ρ a b g z).val i = z.val i) :
    s = 1 := by
  apply Equiv.ext
  intro v
  let z := extendWord a (u ++ v)
  let gz := generatedConstantTail ρ a b g z
  have hz : wordPrefix z.val u.length = u := wordPrefix_append_extendWord a u v
  have htail : skipLetters gz.val u.length = skipLetters z.val u.length :=
    funext fun i => hf z hz (u.length + i) (Nat.le_add_right _ _)
  have hprefix : wordPrefix z.val (u.length + v.length) = u ++ v := by
    change wordPrefix (extendWord a (u ++ v)).val (u.length + v.length) = _
    simpa only [List.length_append] using wordPrefix_extendWord a (u ++ v)
  have hens : wordPrefix (skipLetters z.val u.length) v.length = v := by
    have he := wordPrefix_add z.val u.length v.length
    rw [hz, hprefix] at he
    exact (List.append_cancel_left he).symm
  have hfin : wordPrefix gz.val (u.length + v.length) = g.val (u ++ v) :=
    (wordPrefix_generatedConstantTail g z _).trans (congrArg g.val hprefix)
  rw [wordPrefix_add, htail, hens, hs] at hfin
  have hgprefix := wordPrefix_generatedConstantTail g z u.length
  rw [hz] at hgprefix
  rw [hgprefix] at hfin
  exact (List.append_cancel_left hfin).symm

theorem tailNear_iff_trivial_section
    {a : X} [DecidableEq X] {P : Type} [Group P] {ρ : P →* Equiv.Perm X} {b : X}
    (g : generated ρ a b) (w : ConstantTail a)
    (hsections : ∀ n, ∃ s, IsSection g.val (wordPrefix w.val n) s) :
    PreservesTailNear (Subtype.val : ConstantTail a → _) (generatedConstantTail ρ a b g) w ↔
      ∃ n, IsSection g.val (wordPrefix w.val n) 1 := by
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨n, hn⟩ := exists_prefix_cylinder (C :=
      {z | ∀ i ≥ m, (generatedConstantTail ρ a b g z).val i = z.val i}) hm
    let d := max n m
    obtain ⟨s, hs⟩ := hsections d
    refine ⟨d, ?_⟩
    have hunit : s = 1 := section_trivial_of_tail_in_cylinder g (wordPrefix w.val d) hs <| by
      intro z hz i hi
      simp only [prefix_length] at hz hi
      have hprefix : wordPrefix z.val n = wordPrefix w.val n := by
        rw [← take_prefix z.val (le_max_left n m), ← take_prefix w.val (le_max_left n m), hz]
      exact hn z hprefix i ((le_max_right n m).trans hi)
    rwa [hunit] at hs
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    filter_upwards [prefix_cylinder_eventually w n] with z hz i hi
    have hsec : IsSection g.val (wordPrefix z.val n) 1 := hz.symm ▸ hn
    have he := hsec.tail_fixed
      (f := Subgroup.inclusion (generated_le_treeSubgroup ρ a b) g)
    change boundaryMap (Subgroup.inclusion (generated_le_treeSubgroup ρ a b) g) z.val i = z.val i
    simpa only [skipLetters, Nat.add_sub_of_le hi] using congrFun he (i - n)

theorem trivial_section_fixes_near_fixed_point
    {a : X} [DecidableEq X] {P : Type} [Group P] {ρ : P →* Equiv.Perm X} {b : X}
    {g : generated ρ a b} {w : ConstantTail a} (hfix : generatedConstantTail ρ a b g w = w)
    {n : ℕ} (hsec : IsSection g.val (wordPrefix w.val n) 1) :
    ∀ᶠ z in 𝓝 w, generatedConstantTail ρ a b g z = z := by
  filter_upwards [prefix_cylinder_eventually w n] with z hz
  apply Subtype.ext
  apply prefix_ext
  intro k
  let gz := generatedConstantTail ρ a b g z
  have hfix' := wordPrefix_generatedConstantTail g w n
  rw [hfix] at hfix'
  have hlong : wordPrefix gz.val (n + k) = wordPrefix z.val (n + k) := by
    change wordPrefix (generatedConstantTail ρ a b g z).val (n + k) = _
    rw [wordPrefix_generatedConstantTail, wordPrefix_add, hz, hsec, ← hfix']
    rfl
  rw [← take_prefix gz.val (m := n + k) (by omega), ← take_prefix z.val (m := n + k) (by omega), hlong]

end SelfWreathAutomata

end

section

namespace SelfWreathAutomata

open Filter
open scoped Topology

variable {X : Type} [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X]
variable {P : Type} [Group P]

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] in
theorem wordPrefix_constant (x : X) (n : ℕ) :
    wordPrefix (fun _ => x) n = List.replicate n x := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

omit [TopologicalSpace X] [DiscreteTopology X] in
private theorem directed_state_on_spine (a b : X) (p : Equiv.Perm X) (n : ℕ) :
    directedState a b p (List.replicate n a) = directed a b p := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, directedState] using ih

omit [TopologicalSpace X] [DiscreteTopology X] in
private theorem directed_eventually_section (a b : X) (p : Equiv.Perm X) (w : Boundary X) :
    (∀ᶠ n in atTop, IsSection (directed a b p) (wordPrefix w n) (directed a b p)) ∨
      (∀ᶠ n in atTop, IsSection (directed a b p) (wordPrefix w n) 1) := by
  by_cases hw : w = fun _ => a
  · left
    apply Eventually.of_forall
    intro n
    have hs := directed_state_isSection a b p (wordPrefix w n)
    rw [hw, wordPrefix_constant, directed_state_on_spine] at hs
    rwa [hw, wordPrefix_constant]
  · right
    have hi : ∃ i, w i ≠ a := by
      contrapose! hw
      exact funext hw
    obtain ⟨i, hi⟩ := hi
    filter_upwards [eventually_ge_atTop (i + 2)] with n hn
    have he : directedState a b p (wordPrefix w n) = 1 := by
      by_contra hne
      have hget : i < (wordPrefix w n).length := by rw [prefix_length]; omega
      rcases directed_state_support a b p _ hne with h | ⟨j, h⟩
      · have hx := List.getElem_of_eq h hget
        exact hi (by simpa only [prefix_get, List.getElem_replicate] using hx)
      · have hlen := congrArg List.length h
        simp only [prefix_length, List.length_append, List.length_replicate, List.length_singleton] at hlen
        have hij : i < (List.replicate j a).length := by simp; omega
        have hx := List.getElem_of_eq h hget
        exact hi (by simpa only [prefix_get, List.getElem_append_left hij, List.getElem_replicate] using hx)
    rw [← he]
    exact directed_state_isSection a b p _

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] in
private theorem root_eventually_section (p : Equiv.Perm X) (w : Boundary X) :
    ∀ᶠ n in atTop, IsSection (root p) (wordPrefix w n) 1 := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  cases h : wordPrefix w n with
  | nil =>
    have hlen := prefix_length w n
    rw [h] at hlen
    simp only [List.length_nil] at hlen
    omega
  | cons x xs => exact rooted_section_nonempty p x xs

/-- At a fixed eventually constant word, sufficiently deep sections agree and
belong to the directed copy of the alphabet group. -/
theorem eventually_section_recursive_range
    (ρ : P →* Equiv.Perm X) (a b : X) (f : generated ρ a b) (w : ConstantTail a) :
    ∃ s : (recursive ρ a b).range,
      ∀ᶠ n in atTop, IsSection f.val (wordPrefix w.val n) s.val := by
  let D := (recursive ρ a b).range
  let Q := generated ρ a b
  let K : Subgroup Q := {
    carrier := {g | ∀ z : ConstantTail a, ∃ s : D,
      ∀ᶠ n in atTop, IsSection g.val (wordPrefix z.val n) s.val}
    one_mem' := fun z => ⟨1, Eventually.of_forall fun n => IsSection.one (wordPrefix z.val n)⟩
    mul_mem' := by
      intro g h hg hh z
      let hz := generatedConstantTail ρ a b h z
      obtain ⟨s, hs⟩ := hg hz
      obtain ⟨t, ht⟩ := hh z
      refine ⟨s * t, ?_⟩
      filter_upwards [hs, ht] with n hsn htn
      have hprefix : wordPrefix hz.val n = h.val (wordPrefix z.val n) :=
        prefix_boundaryMap (Subgroup.inclusion (generated_le_treeSubgroup ρ a b) h) z.val n
      rw [hprefix] at hsn
      exact hsn.mul htn
    inv_mem' := by
      intro g hg z
      let gz := (generatedConstantTail ρ a b g).symm z
      obtain ⟨s, hs⟩ := hg gz
      refine ⟨s⁻¹, ?_⟩
      filter_upwards [hs] with n hsn
      have hprefix : g.val (wordPrefix gz.val n) = wordPrefix z.val n := by
        rw [← wordPrefix_generatedConstantTail g gz n]
        simp [gz]
      have hi := hsn.inv
      rwa [hprefix] at hi
  }
  have hK : Q ≤ K.map Q.subtype := by
    apply sup_le
    · rintro _ ⟨p, rfl⟩
      refine ⟨⟨rooted ρ p, rooted_mem ρ a b p⟩, fun z => ?_, rfl⟩
      exact ⟨1, root_eventually_section (ρ p) z.val⟩
    · rintro _ ⟨p, rfl⟩
      refine ⟨⟨recursive ρ a b p, recursive_mem ρ a b p⟩, fun z => ?_, rfl⟩
      rcases directed_eventually_section a b (ρ p) z.val with hp | hp
      · exact ⟨⟨recursive ρ a b p, ⟨p, rfl⟩⟩, hp⟩
      · exact ⟨1, hp⟩
  obtain ⟨g, hg, he⟩ := hK f.property
  have he' : g = f := Subtype.ext he
  subst g
  exact hg w

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] in
theorem eventually_section_unique {f : TreePerm X} {w : Boundary X} {s t : TreePerm X}
    (hs : ∀ᶠ n in atTop, IsSection f (wordPrefix w n) s)
    (ht : ∀ᶠ n in atTop, IsSection f (wordPrefix w n) t) : s = t := by
  obtain ⟨n, hsn, htn⟩ := (hs.and ht).exists
  exact hsn.unique htn

end SelfWreathAutomata

end

section

-- Prove2me | Definitions.hex_66.hex_ed.Def_Garrido_Amenability
-- name    : Garrido_Amenability
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-09-23T19:06:18.971412+00:00
-- url     : https://prove2.me/theorems/66ed88ff-6df9-4c35-af46-fb50c2a87c1f
-- title:
--   Amenability, invariant means, and the invariant extension property
-- statement:
--   Eight notions: the first two for a function on the subsets of a set, the other six
--   for a discrete group $G$.
--
--   **IsFinitelyAdditiveMeasure $m$.** A function $m : \mathcal{P}(X) \to [0,\infty]$ on *every*
--   subset of a type $X$ with $m(\emptyset) = 0$ and $m(s \cup t) = m(s) + m(t)$ whenever
--   $s \cap t = \emptyset$. This is the “finitely additive measure” the source speaks of throughout;
--   the source never defines the term, and $m(\emptyset) = 0$ is the standard axiom of a measure. Once
--   some set has finite nonzero measure it follows from additivity anyway, so it matters only in
--   degenerate cases.
--
--   **IsInvariant $G$ $m$.** The source uses “$G$-invariant” without a defining sentence (p. 4: “a
--   finitely additive $G$-invariant measure on $\mathcal{P}(X)$”), and spells out “left-invariant” only
--   inside Definition 1.12, quoted under IsAmenable. For $G$ acting on $X$ and
--   $m : \mathcal{P}(X) \to [0,\infty]$: $m(gs) = m(s)$ for every $g \in G$ and every $s \subseteq X$.
--   This is the source's “$G$-invariant”; for $G$ acting on itself by left multiplication it is
--   “left-invariant”.
--
--   **IsAmenable $G$.** p. 4 (Definition 1.12): “Let $G$ be a discrete (resp. locally compact) group.
--   A *measure on $G$* is a finitely additive measure $\mu$ on $\mathcal{P}(G)$ (respectively,
--   $\mathcal{B}(G)$, the Borel sets of $G$), with $\mu(G) = 1$ and which is left-invariant; that is,
--   $\mu(gA) = \mu(A)$ for every $g \in G$ and $A \subseteq G$. We say that $G$ is *amenable* (or
--   *‘mittelbar’* in the original German) if it has such a measure.” The bundle takes the discrete
--   clause: there is a finitely additive measure $m$ on $\mathcal{P}(G)$ with $m(G) = 1$ and
--   left-invariant ($m(gs) = m(s)$ for all $g \in G$). Only **finite** additivity is required, and $m$
--   is defined on *every* subset. The codomain is the extended nonnegative reals rather than the
--   source's $[0,1]$; this is equivalent, since finite additivity with $m(G)=1$ forces $m(s) \le 1$
--   for every $s$, and it matches the conclusion of Mathlib's `IsFoelner.amenable`, which writes the
--   additivity out rather than naming it; that theorem supplies $m(\emptyset) = 0$ through
--   $m(G) = 1$.
--
--   **lshift.** p. 4 (Definition 1.13, item 3): “$\int {}_gf \,\mathrm{d}\mu = \int f \,\mathrm{d}\mu$
--   for every $g \in G$ and $f \in L^\infty(G)$ where ${}_gf(h) := f(g^{-1}h)$.” Left translation on
--   $\ell^\infty(G)$: $({}_g f)(h) = f(g^{-1}h)$. Well-defined because $h \mapsto g^{-1}h$ is a
--   bijection, so the range of $|f|$ is unchanged.
--
--   **IsInvariantMean $G$ $m$.** p. 4 (Definition 1.13): “Let $G$ be a locally compact group equipped
--   with the Haar measure $\mu$. Recall that $L^\infty(G)$ is the set of (equivalence classes of)
--   essentially bounded measurable functions $f : G \to \mathbb{R}$ where a function is essentially
--   bounded if it is bounded outside a set of zero measure. If $G$ is discrete, $\mu$ is just the
--   counting measure and $L^\infty(G)$ becomes $\ell^\infty(G)$. Construct an integral on
--   $(G, \mathcal{B}(G), \mu)$, so $\int f \,\mathrm{d}\mu$ defines a linear functional on
--   $L^\infty(G)$ such that 1. $\int f \,\mathrm{d}\mu \ge 0$ if $f(g) \ge 0$ for all $g \in G$; 2.
--   $\int \mathbf{1}_G \,\mathrm{d}\mu = 1$ where $\mathbf{1}_G$ denotes the indicator function on
--   $G$; 3. $\int {}_gf \,\mathrm{d}\mu = \int f \,\mathrm{d}\mu$ for every $g \in G$ and
--   $f \in L^\infty(G)$ where ${}_gf(h) := f(g^{-1}h)$. Such a linear functional is a
--   *left-invariant mean on $G$*.” For a linear functional $m$ on $\ell^\infty(G)$: $m$ is positive
--   (if $f \ge 0$ pointwise then $m(f) \ge 0$), normalised (if $f$ is constantly $1$ then
--   $m(f) = 1$), and left-invariant ($m({}_g f) = m(f)$). Means are taken on
--   $\ell^\infty(G)$ — the *bounded* functions — not on all of $G \to \mathbb{R}$; normalisation
--   is phrased via constantly-$1$ functions rather than a multiplicative unit.
--
--   **HasInvariantMean $G$.** There is a linear functional $m$ on $\ell^\infty(G)$ that is a
--   left-invariant mean in the sense just defined — the source's “there is a left-invariant mean
--   on $G$” (p. 7, Theorem 2.7, item 2).
--
--   **HasInvariantExtensionProperty $G$.** p. 7 (Theorem 2.6, Invariant Extension Theorem): “Recall
--   Carathéodory’s Extension Theorem: If $\mathcal{R}$ is a subring of the boolean algebra
--   $\mathcal{A}$ and $\mu$ is a measure on $\mathcal{R}$, then $\mu$ can be extended to a measure
--   $\bar\mu$ on $\mathcal{A}$. If $G$ is an amenable group of automorphisms of $\mathcal{A}$ and
--   $\mathcal{R}$, $\mu$ are $G$-invariant, then $\bar\mu$ can be chosen to be $G$-invariant.” The
--   property itself has no defining sentence: p. 7 (Theorem 2.7, item 4) says only “$G$ satisfies the
--   Invariant Extension Theorem.” This definition stands in for that phrase. For every $G$-set $X$
--   **in any universe at or above $G$'s**, every
--   $G$-invariant family $R$ of subsets of $X$, every $G$-invariant $\mu$ on $R$, and every finitely
--   additive measure $\nu$ on $\mathcal{P}(X)$ extending $\mu$, there is a finitely additive measure
--   $\bar\mu$ on $\mathcal{P}(X)$ that extends $\mu$ and is $G$-invariant.
--
--   So the property quantifies over actions of $G$ on sets $X$, with the source's boolean algebra
--   $\mathcal{A}$ always all subsets of $X$; $R$ is an arbitrary family, not assumed to be a ring; and
--   the unrestricted extension $\nu$ is supplied as a *hypothesis*. The formal Theorem 2.6 and the
--   “(1) implies (4)” direction of Theorem 2.7 therefore cover power-set algebras only. The source
--   recalls Carathéodory's finitely additive extension theorem rather than proving it, and this
--   definition does the same, so the content is that amenability upgrades an arbitrary extension to
--   an invariant one. That recalled step, for a power set (a finitely additive measure on a ring of
--   subsets of $X$ extends to a finitely additive measure on all subsets of $X$), is the published
--   theorem
--   [`FinitelyAdditive.exists_extension_of_isSetRing`](https://prove2.me/theorems/f5d887ac-da22-470b-b85e-ffb4d158b540).
--   The theorems at the generality printed are published on their own, over the
--   [boolean-algebra definitions](https://prove2.me/theorems/fb7629dc-807c-4475-8fd7-4eadd64b7a70):
--   Theorem 2.6 for every boolean algebra,
--   [`Garrido.satisfiesInvariantExtensionTheorem_of_isAmenable`](https://prove2.me/theorems/fd60b45e-ed19-46cb-8614-20884bd62a75);
--   Theorem 2.7 with clause 4 at that generality,
--   [`Garrido.isAmenable_tfae_satisfiesInvariantExtensionTheorem`](https://prove2.me/theorems/068e952b-c377-4dce-a540-c47dde437fcc);
--   the recalled extension for a subring of any boolean algebra,
--   [`Garrido.exists_extension_of_isBooleanSubring`](https://prove2.me/theorems/f9d14432-d2b7-4276-8506-0a8c037323f0);
--   and Theorem 2.6 for power sets with no extension supplied,
--   [`Garrido.exists_invariant_extension_of_isSetRing`](https://prove2.me/theorems/d22d7370-b961-4f77-ac1b-80b4cef68870).
--
--   $X$ ranges over the universe `max u v`, for $G$ in universe `u` and `v` arbitrary, deliberately.
--   The source's property is about every $G$-set, and every $G$-set can be lifted into such a
--   universe. Theorem 2.7's “(4) implies (1)” direction instantiates the property at a copy of $G$
--   itself, which a universe below $G$'s would not contain. A universe independent of $G$'s would
--   make that direction false: a sufficiently large simple group containing a free subgroup acts
--   trivially on every set of a smaller universe, and so satisfies the property there, without
--   being amenable.
--
--   Two degenerate cases are worth naming. The conclusion imposes no normalisation on $\bar\mu$ and
--   ties it to $\nu$ only through $R$, so instances with $R = \emptyset$, or with $\mu$ identically
--   zero on $R$, are satisfied by the zero function. The property is nonetheless not vacuous, and
--   is exactly what Theorem 2.7 needs: taken at $X = G$ with
--   $R = \{\emptyset, G\}$, $\mu(\emptyset) = 0$ and $\mu(G) = 1$ — hypotheses a Dirac measure
--   satisfies — any $\bar\mu$ it returns has $\bar\mu(G) = 1$ and so witnesses amenability.
--
--   Throughout this bundle “invariant” means **left**-invariant; no name says so.
--
--   **IsSupramenable $G$.** p. 11 (Definition 3.9): “A group $G$ is *supramenable* if for every
--   $\varnothing \neq A \subseteq G$ there is a finitely additive left-invariant measure
--   $\mu : \mathcal{P}(G) \to [0, 1]$ such that $\mu(A) = 1$.” For every nonempty
--   $A \subseteq G$ there is a finitely additive left-invariant measure $m$ on $\mathcal{P}(G)$ with
--   $m(A) = 1$. Note this does not require $m(G) = 1$. Its values lie in $[0, \infty]$, not the
--   printed $[0, 1]$: with the printed codomain only the trivial group qualifies (take $A = \{1\}$;
--   invariance gives every singleton measure $1$, so two distinct elements would give a set of
--   measure $2$; published and proved as
--   [`GarridoPrinted.supramenable_iff_subsingleton`](https://prove2.me/theorems/ea6361ba-eaff-4873-ac72-c09a0dc0ad6e)),
--   and the proof of Theorem 3.10 obtains $m$ from Tarski's theorem, whose measures
--   take values in $[0, \infty]$.
-- source:
--   A. Garrido, "An introduction to amenable groups", lecture notes, Oxford Advanced Class in Algebra, Michaelmas 2013 (PDF, Feb 2015), p. 4, 7, 11, Definitions 1.12 and 1.13, Theorem 2.6, Definition 3.9; https://web.archive.org/web/20260805000803/https://www.math.uni-duesseldorf.de/~garrido/amenable.pdf. Definition 3.9's supramenability is attributed in the source to Rosenblatt without a reference. It is defined, for an action on an arbitrary set, in J. M. Rosenblatt, "Invariant measures and growth conditions", Trans. Amer. Math. Soc. 193 (1974), 33–53, p. 33; https://doi.org/10.1090/S0002-9947-1974-0342955-9


namespace Garrido

open scoped ENNReal Pointwise

universe u v

def IsFinitelyAdditiveMeasure {X : Type*} (m : Set X → ℝ≥0∞) : Prop :=
  m ∅ = 0 ∧ ∀ s t : Set X, Disjoint s t → m (s ∪ t) = m s + m t

def IsInvariant (G : Type*) {X : Type*} [SMul G X] (m : Set X → ℝ≥0∞) : Prop :=
  ∀ (g : G) (s : Set X), m (g • s) = m s

def IsAmenable (G : Type*) [Group G] : Prop :=
  ∃ m : Set G → ℝ≥0∞,
    IsFinitelyAdditiveMeasure m ∧
    m Set.univ = 1 ∧
    IsInvariant G m

noncomputable def lshift {G : Type*} [Group G] (g : G) (f : lp (fun _ : G => ℝ) ∞) :
    lp (fun _ : G => ℝ) ∞ :=
  ⟨fun h => (f : G → ℝ) (g⁻¹ * h), by
    have hf : BddAbove (Set.range fun i => ‖(f : G → ℝ) i‖) := memℓp_infty_iff.1 f.2
    refine memℓp_infty_iff.2 ?_
    have hrange : (Set.range fun h => ‖(f : G → ℝ) (g⁻¹ * h)‖)
        = Set.range fun h => ‖(f : G → ℝ) h‖ :=
      (Equiv.mulLeft g⁻¹).surjective.range_comp (fun h => ‖(f : G → ℝ) h‖)
    rw [hrange]
    exact hf⟩

def IsInvariantMean (G : Type*) [Group G] (m : lp (fun _ : G => ℝ) ∞ →ₗ[ℝ] ℝ) : Prop :=
  (∀ f : lp (fun _ : G => ℝ) ∞, (∀ g : G, 0 ≤ (f : G → ℝ) g) → 0 ≤ m f) ∧
  (∀ f : lp (fun _ : G => ℝ) ∞, (∀ g : G, (f : G → ℝ) g = 1) → m f = 1) ∧
  (∀ (g : G) (f : lp (fun _ : G => ℝ) ∞), m (lshift g f) = m f)

def HasInvariantMean (G : Type*) [Group G] : Prop :=
  ∃ m : lp (fun _ : G => ℝ) ∞ →ₗ[ℝ] ℝ, IsInvariantMean G m

def HasInvariantExtensionProperty (G : Type u) [Group G] : Prop :=
  ∀ (X : Type (max u v)) [MulAction G X] (R : Set (Set X)) (μ ν : Set X → ℝ≥0∞),
    (∀ (g : G) (s : Set X), s ∈ R → g • s ∈ R) →
    (∀ (g : G) (s : Set X), s ∈ R → μ (g • s) = μ s) →
    (∀ s ∈ R, ν s = μ s) →
    IsFinitelyAdditiveMeasure ν →
    ∃ μbar : Set X → ℝ≥0∞,
      IsFinitelyAdditiveMeasure μbar ∧
      (∀ s ∈ R, μbar s = μ s) ∧
      IsInvariant G μbar

def IsSupramenable (G : Type*) [Group G] : Prop :=
  ∀ A : Set G, A.Nonempty →
    ∃ m : Set G → ℝ≥0∞,
      IsFinitelyAdditiveMeasure m ∧
      m A = 1 ∧
      IsInvariant G m

end Garrido

end

section

-- Prove2me | Definitions.hex_11.hex_05.Def_Garrido_Foelner
-- name    : Garrido_Foelner
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-09-23T19:06:35.126279+00:00
-- url     : https://prove2.me/theorems/11052593-b704-4eb8-8a31-0a763ed8edbd
-- title:
--   The Følner condition and Følner sequences
-- statement:
--   Two notions for a discrete group $G$.
--
--   **`SatisfiesFoelnerCondition G` (Definition 3.1).** p. 8: “A discrete group $G$ satisfies the *Følner condition* if for every finite subset $A \subseteq G$ and every $\varepsilon > 0$ there exists a finite nonempty subset $F \subseteq G$ such that for each $a \in A$ we have $\frac{|aF \,\triangle\, F|}{|F|} \le \varepsilon$.” `SatisfiesFoelnerCondition G` is this condition, with $\varepsilon$ real and $\triangle$ the symmetric difference. Note the inequality is non-strict, matching the
--   source, and that $A$ is permitted to be empty, in which case the condition on $F$ is vacuous
--   and any finite nonempty $F$ serves.
--
--   **`HasFoelnerSequence G` (Definition 3.3).** p. 8: “For a discrete and countable (resp. locally compact) group $G$, a *Følner sequence* is a sequence $\{F_n\}$ of nonempty finite (resp. compact) subsets of $G$ such that $\frac{|gF_n \,\triangle\, F_n|}{|F_n|} \to 0$ (resp. $\frac{\mu(gF_n \,\triangle\, F_n)}{\mu(F_n)} \to 0$) for every $g \in G$.” `HasFoelnerSequence G` says that a Følner sequence in the discrete sense exists: a sequence $F : \mathbb{N} \to \mathcal{P}(G)$ with every
--   $F_n$ finite and nonempty, such that for every $g \in G$ the ratio $|gF_n \,\triangle\, F_n| / |F_n|$ tends to $0$ as $n \to \infty$. The predicate is stated for every group, the countability being supplied where it is used (Lemma 3.4 assumes $G$ countable, and Example 3.5 concerns $\mathbb{Z}$).
--
--   Note what the second definition does **not** require, following the source exactly: the $F_n$
--   need not be nested, their sizes need not tend to infinity, and they need not exhaust $G$. Some
--   texts build one or more of these into "Følner sequence"; Definition 3.3 asks only for finite,
--   nonempty sets whose translation ratios vanish. The sequence is also chosen before $g$, so only
--   the rate of convergence may depend on $g$.
--
--   In both definitions $aF$ and $gF_n$ are the **left** translates $\{ax : x \in F\}$, matching the
--   source. Cardinalities are `Set.ncard`, so no `DecidableEq` instance enters; on a finite set this
--   is the ordinary cardinality, and it is $0$ on an infinite one, which the finiteness hypotheses
--   exclude. The quotient is real division and $|F| \ge 1$, so no division-by-zero junk value
--   arises. This is the discrete, countably-indexed form; for uncountable groups the source only names
--   Følner nets (“we define a *Følner net* in the obvious way”), and they are not formalised here.
-- source:
--   A. Garrido, "An introduction to amenable groups", lecture notes, Oxford Advanced Class in Algebra, Michaelmas 2013 (PDF, Feb 2015), p. 8, Definitions 3.1 and 3.3. The source's locally compact clause of Definition 3.1 reads "A is a compact subgroup", where a compact subset is meant; only the discrete case is formalised here; https://web.archive.org/web/20260805000803/https://www.math.uni-duesseldorf.de/~garrido/amenable.pdf


namespace Garrido

open scoped Pointwise symmDiff

def SatisfiesFoelnerCondition (G : Type*) [Group G] : Prop :=
  ∀ A : Set G, A.Finite → ∀ ε : ℝ, 0 < ε →
    ∃ F : Set G, F.Finite ∧ F.Nonempty ∧
      ∀ a ∈ A, (((a • F) ∆ F).ncard : ℝ) / (F.ncard : ℝ) ≤ ε

def HasFoelnerSequence (G : Type*) [Group G] : Prop :=
  ∃ F : ℕ → Set G, (∀ n, (F n).Finite ∧ (F n).Nonempty) ∧
    ∀ g : G, Filter.Tendsto
      (fun n => (((g • F n) ∆ F n).ncard : ℝ) / ((F n).ncard : ℝ))
      Filter.atTop (nhds 0)

end Garrido

end

section

-- Adapted from accepted Formalpedia proofs by dbenbenn under Apache-2.0.
-- Export https://github.com/prove2me/formalpedia/tree/bfb169a94baad8aa54c6c24a4a08ba0ddc55f7ee
-- https://prove2.me/submissions/8eb19cc0-7906-4434-a920-becbc95977f1
-- https://prove2.me/submissions/cf8cec11-2f2b-4845-8c7d-46f91e494c87
-- https://prove2.me/submissions/73decedd-0477-45a5-a4ea-3412eb1e27e5
-- https://prove2.me/submissions/b1149389-d94f-4c3c-9b9e-8301aa6b30a8

namespace Garrido.Lib

open scoped ENNReal Pointwise Topology
open Set Filter Garrido

universe u v


theorem clo_preimage_smul {G K : Type*} [Group G] [Group K] (f : G → K) (k : K) (g : G)
    (hf : ∀ x, f (g * x) = k * f x) (A : Set K) :
    f ⁻¹' (k • A) = g • (f ⁻¹' A) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
  have : f x = k * f (g⁻¹ * x) := by rw [← hf, mul_inv_cancel_left]
  rw [this, inv_mul_cancel_left]

theorem clo_isAmenable_of_push {G K : Type*} [Group G] [Group K] (hG : IsAmenable G)
    (f : G → K) (hf : ∀ k : K, ∃ g : G, ∀ x, f (g * x) = k * f x) : IsAmenable K := by
  obtain ⟨m, ⟨h0, hadd⟩, h1, hinv⟩ := hG
  refine ⟨fun A => m (f ⁻¹' A), ⟨by simpa using h0, fun s t hst => ?_⟩, by simpa using h1, ?_⟩
  · simp only [Set.preimage_union]
    exact hadd _ _ (hst.preimage f)
  · intro k A
    obtain ⟨g, hg⟩ := hf k
    simp only
    rw [clo_preimage_smul f k g hg A]
    exact hinv g _

/-! ### Example 2.1 -/

/-! ### Proposition 2.2(1) -/

/-- The `H`-component of `g` with respect to the right transversal `Quotient.out`:
`g = clo_comp H g * rep(Hg)`. -/
noncomputable def clo_comp {G : Type*} [Group G] (H : Subgroup G) (g : G) : H :=
  ⟨g * (Quotient.out (Quotient.mk (QuotientGroup.rightRel H) g))⁻¹, by
    have := Quotient.mk_out (s := QuotientGroup.rightRel H) g
    rw [QuotientGroup.rightRel_apply] at this
    exact this⟩

theorem clo_comp_mul {G : Type*} [Group G] (H : Subgroup G) (h : H) (x : G) :
    clo_comp H ((h : G) * x) = h * clo_comp H x := by
  have hq : Quotient.mk (QuotientGroup.rightRel H) ((h : G) * x)
      = Quotient.mk (QuotientGroup.rightRel H) x := by
    apply Quotient.sound
    refine QuotientGroup.rightRel_apply.mpr ?_
    simp
  apply Subtype.ext
  simp only [clo_comp, Subgroup.coe_mul, hq, mul_assoc]

theorem isAmenable_subgroup' {G : Type*} [Group G] (hG : IsAmenable G) (H : Subgroup G) :
    IsAmenable H :=
  clo_isAmenable_of_push hG (clo_comp H) fun h => ⟨h, clo_comp_mul H h⟩

section Integral

variable {X : Type*} (m : Set X → ℝ≥0∞)

/-- Finite additivity over the fibres of a map. -/
theorem mean_fam_fiber (hm : IsFinitelyAdditiveMeasure m) {α : Type*} [DecidableEq α]
    (π : X → α) (T : Finset α) :
    m (π ⁻¹' (T : Set α)) = ∑ a ∈ T, m (π ⁻¹' {a}) := by
  induction T using Finset.induction_on with
  | empty => simp [hm.1]
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, ← ih, Finset.coe_insert, Set.insert_eq, Set.preimage_union]
    apply hm.2
    exact Disjoint.preimage π (Set.disjoint_singleton_left.2 (by simpa using ha))

theorem mean_mono (hm : IsFinitelyAdditiveMeasure m) {s t : Set X} (h : s ⊆ t) : m s ≤ m t := by
  have : t = s ∪ (t \ s) := (Set.union_sdiff_cancel h).symm
  rw [this, hm.2 _ _ Set.disjoint_sdiff_right]
  exact le_self_add

theorem mean_ne_top (hm : IsFinitelyAdditiveMeasure m) (h1 : m univ = 1) (s : Set X) :
    m s ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [h1]; exact ENNReal.one_ne_top) (mean_mono m hm (subset_univ s))

/-- The integral of a finitely valued function. -/
noncomputable def meanI (s : X → ℝ) : ℝ := ∑ᶠ v : ℝ, v * (m (s ⁻¹' {v})).toReal

variable {m}

theorem meanI_factor (hm : IsFinitelyAdditiveMeasure m) (h1 : m univ = 1)
    {α : Type*} [DecidableEq α] (π : X → α) (T : Finset α) (hT : ∀ x, π x ∈ T) (ψ : α → ℝ) :
    meanI m (ψ ∘ π) = ∑ a ∈ T, ψ a * (m (π ⁻¹' {a})).toReal := by
  classical
  rw [meanI, finsum_eq_sum_of_support_subset _ (s := T.image ψ) ?_]
  · have e : ∀ v, (ψ ∘ π) ⁻¹' {v} = π ⁻¹' ((T.filter (fun a => ψ a = v) : Finset α) : Set α) := by
      intro v; ext x; simp [hT x]
    simp_rw [e, mean_fam_fiber m hm, ENNReal.toReal_sum (fun a _ => mean_ne_top m hm h1 _),
      Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := ψ) (t := T.image ψ)
      (fun a ha => Finset.mem_image_of_mem ψ ha)]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.1 ha).2]
  · intro v hv
    rw [Function.mem_support] at hv
    by_contra h
    apply hv
    have : (ψ ∘ π) ⁻¹' {v} = ∅ := by
      ext x
      simp only [mem_preimage, Function.comp_apply, mem_singleton_iff, mem_empty_iff_false,
        iff_false]
      intro hx
      exact h (by simpa using ⟨π x, hT x, hx⟩)
    simp [this, hm.1]

theorem meanI_eq_sum (hm : IsFinitelyAdditiveMeasure m) (h1 : m univ = 1)
    (s : X → ℝ) (T : Finset ℝ) (hT : ∀ x, s x ∈ T) :
    meanI m s = ∑ v ∈ T, v * (m (s ⁻¹' {v})).toReal :=
  meanI_factor hm h1 s T hT id

theorem mean_range_pair {s t : X → ℝ} (hs : (range s).Finite) (ht : (range t).Finite) :
    (range fun x => (s x, t x)).Finite :=
  (hs.prod ht).subset (by rintro _ ⟨x, rfl⟩; exact ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩)

theorem mean_range_map {s : X → ℝ} (hs : (range s).Finite) (φ : ℝ → ℝ) :
    (range fun x => φ (s x)).Finite :=
  (hs.image φ).subset (by rintro _ ⟨x, rfl⟩; exact ⟨s x, ⟨x, rfl⟩, rfl⟩)

theorem mean_range_add {s t : X → ℝ} (hs : (range s).Finite) (ht : (range t).Finite) :
    (range fun x => s x + t x).Finite :=
  ((mean_range_pair hs ht).image (fun p => p.1 + p.2)).subset
    (by rintro _ ⟨x, rfl⟩; exact ⟨(s x, t x), ⟨x, rfl⟩, rfl⟩)

theorem mean_range_const (c : ℝ) : (range fun _ : X => c).Finite :=
  (Set.finite_singleton c).subset Set.range_const_subset

theorem meanI_add (hm : IsFinitelyAdditiveMeasure m) (h1 : m univ = 1) {s t : X → ℝ}
    (hs : (range s).Finite) (ht : (range t).Finite) :
    meanI m (fun x => s x + t x) = meanI m s + meanI m t := by
  classical
  let π : X → ℝ × ℝ := fun x => (s x, t x)
  have hT : ∀ x, π x ∈ hs.toFinset ×ˢ ht.toFinset := fun x => by simp [π]
  have e1 := meanI_factor hm h1 π _ hT Prod.fst
  have e2 := meanI_factor hm h1 π _ hT Prod.snd
  have e3 := meanI_factor hm h1 π _ hT (fun p => p.1 + p.2)
  simp only [Function.comp_def, π] at e1 e2 e3
  rw [e1, e2, e3, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => add_mul _ _ _

theorem meanI_map (hm : IsFinitelyAdditiveMeasure m) (h1 : m univ = 1) {s : X → ℝ}
    (hs : (range s).Finite) (c : ℝ) : meanI m (fun x => c * s x) = c * meanI m s := by
  classical
  have hT : ∀ x, s x ∈ hs.toFinset := fun x => by simp
  have e1 := meanI_factor hm h1 s _ hT (fun v => c * v)
  have e2 := meanI_eq_sum hm h1 s _ hT
  simp only [Function.comp_def] at e1
  rw [e1, e2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _

theorem meanI_const (hm : IsFinitelyAdditiveMeasure m) (h1 : m univ = 1) (c : ℝ) :
    meanI m (fun _ : X => c) = c := by
  have e := meanI_factor hm h1 (fun _ : X => ()) Finset.univ (fun _ => Finset.mem_univ _)
    (fun _ => c)
  simp only [Function.comp_def] at e
  rw [e]
  simp [h1]

theorem meanI_mono (hm : IsFinitelyAdditiveMeasure m) (h1 : m univ = 1) {s t : X → ℝ}
    (hs : (range s).Finite) (ht : (range t).Finite) (hst : ∀ x, s x ≤ t x) :
    meanI m s ≤ meanI m t := by
  classical
  let π : X → ℝ × ℝ := fun x => (s x, t x)
  have hπ := mean_range_pair hs ht
  have hT : ∀ x, π x ∈ hπ.toFinset := fun x => (Set.Finite.mem_toFinset hπ).2 ⟨x, rfl⟩
  have e1 := meanI_factor hm h1 π _ hT Prod.fst
  have e2 := meanI_factor hm h1 π _ hT Prod.snd
  simp only [Function.comp_def, π] at e1 e2
  rw [e1, e2]
  refine Finset.sum_le_sum fun a ha => ?_
  obtain ⟨x, rfl⟩ := (Set.Finite.mem_toFinset hπ).1 ha
  exact mul_le_mul_of_nonneg_right (hst x) ENNReal.toReal_nonneg

theorem meanI_smul_inv {G : Type*} [Group G] {m : Set G → ℝ≥0∞} (hinv : IsInvariant G m)
    (s : G → ℝ) (g : G) : meanI m (fun x => s (g⁻¹ * x)) = meanI m s := by
  unfold meanI
  congr 1
  funext v
  have : (fun x => s (g⁻¹ * x)) ⁻¹' {v} = g • (s ⁻¹' {v}) := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    rfl
  rw [this, hinv]

/-! ### The upper integral on `ℓ∞` -/

private abbrev MeanBoundedLp (Y : Type*) := lp (fun _ : Y => ℝ) ∞

variable (m) in
/-- Upper Darboux integral of a bounded function. -/
noncomputable def meanP (f : MeanBoundedLp X) : ℝ :=
  sInf {r | ∃ s : X → ℝ, (range s).Finite ∧ (∀ x, (f : X → ℝ) x ≤ s x) ∧ meanI m s = r}

theorem mean_abs_le (f : MeanBoundedLp X) (x : X) : |(f : X → ℝ) x| ≤ ‖f‖ := by
  have := lp.norm_apply_le_norm ENNReal.top_ne_zero f x
  simpa [Real.norm_eq_abs] using this

theorem meanP_le (hm : IsFinitelyAdditiveMeasure m) (h1 : m univ = 1) {f : MeanBoundedLp X} {s : X → ℝ}
    (hs : (range s).Finite) (hfs : ∀ x, (f : X → ℝ) x ≤ s x) : meanP m f ≤ meanI m s := by
  refine csInf_le ⟨-‖f‖, ?_⟩ ⟨s, hs, hfs, rfl⟩
  rintro _ ⟨t, ht, hft, rfl⟩
  rw [← meanI_const hm h1 (-‖f‖)]
  exact meanI_mono hm h1 (mean_range_const _) ht
    (fun x => le_trans (neg_le_of_abs_le (mean_abs_le f x)) (hft x))

theorem le_meanP {f : MeanBoundedLp X} {r : ℝ}
    (h : ∀ s : X → ℝ, (range s).Finite → (∀ x, (f : X → ℝ) x ≤ s x) → r ≤ meanI m s) :
    r ≤ meanP m f := by
  refine le_csInf ⟨_, fun _ => ‖f‖, mean_range_const _,
    fun x => le_trans (le_abs_self _) (mean_abs_le f x), rfl⟩ ?_
  rintro _ ⟨s, hs, hfs, rfl⟩
  exact h s hs hfs

/-- Approximation from above by a finitely valued function, within `ε`. -/
theorem mean_approx (f : MeanBoundedLp X) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : X → ℝ, (range s).Finite ∧ (∀ x, (f : X → ℝ) x ≤ s x) ∧
      ∀ x, s x ≤ (f : X → ℝ) x + ε := by
  refine ⟨fun x => ε * ⌈(f : X → ℝ) x / ε⌉, ?_, fun x => ?_, fun x => ?_⟩
  · refine ((Set.finite_Icc ⌈-‖f‖ / ε⌉ ⌈‖f‖ / ε⌉).image (fun k : ℤ => ε * k)).subset ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨_, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, rfl⟩
    · exact div_le_div_of_nonneg_right (neg_le_of_abs_le (mean_abs_le f x)) hε.le
    · exact div_le_div_of_nonneg_right (le_trans (le_abs_self _) (mean_abs_le f x)) hε.le
  · have := Int.le_ceil ((f : X → ℝ) x / ε)
    calc (f : X → ℝ) x = ε * ((f : X → ℝ) x / ε) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this hε.le
  · have := Int.ceil_lt_add_one ((f : X → ℝ) x / ε)
    calc ε * (⌈(f : X → ℝ) x / ε⌉ : ℝ) ≤ ε * ((f : X → ℝ) x / ε + 1) :=
          mul_le_mul_of_nonneg_left this.le hε.le
      _ = (f : X → ℝ) x + ε := by field_simp

/-- A finitely valued function as an element of `ℓ∞`. -/
noncomputable def meanOfFin (s : X → ℝ) (hs : (range s).Finite) : MeanBoundedLp X :=
  ⟨s, memℓp_infty_iff.2 (by
    have : (range fun i => ‖s i‖) = (fun v => ‖v‖) '' range s := by
      rw [← Set.range_comp]; rfl
    rw [this]
    exact (hs.image _).bddAbove)⟩

@[simp] theorem meanOfFin_apply (s : X → ℝ) (hs : (range s).Finite) (x : X) :
    (meanOfFin s hs : X → ℝ) x = s x := rfl

theorem meanP_ofFin (hm : IsFinitelyAdditiveMeasure m) (h1 : m univ = 1) (s : X → ℝ)
    (hs : (range s).Finite) : meanP m (meanOfFin s hs) = meanI m s :=
  le_antisymm (meanP_le hm h1 hs fun _ => le_rfl)
    (le_meanP fun t ht hst => meanI_mono (t := t) hm h1 hs ht hst)

theorem meanP_smul_le (hm : IsFinitelyAdditiveMeasure m) (h1 : m univ = 1) {c : ℝ} (hc : 0 < c)
    (f : MeanBoundedLp X) : meanP m (c • f) ≤ c * meanP m f := by
  have : meanP m (c • f) / c ≤ meanP m f := by
    refine le_meanP fun s hs hfs => ?_
    rw [div_le_iff₀ hc]
    calc meanP m (c • f) ≤ meanI m (fun x => c * s x) :=
          meanP_le hm h1 (mean_range_map hs _) (fun x => by
            simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
            exact mul_le_mul_of_nonneg_left (hfs x) hc.le)
      _ = meanI m s * c := by rw [meanI_map hm h1 hs, mul_comm]
  rwa [div_le_iff₀ hc, mul_comm] at this

theorem meanP_smul (hm : IsFinitelyAdditiveMeasure m) (h1 : m univ = 1) {c : ℝ} (hc : 0 < c)
    (f : MeanBoundedLp X) : meanP m (c • f) = c * meanP m f := by
  refine le_antisymm (meanP_smul_le hm h1 hc f) ?_
  have := meanP_smul_le hm h1 (inv_pos.2 hc) (c • f)
  rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this
  calc c * meanP m f ≤ c * (c⁻¹ * meanP m (c • f)) := mul_le_mul_of_nonneg_left this hc.le
    _ = _ := by field_simp

theorem meanP_add_le (hm : IsFinitelyAdditiveMeasure m) (h1 : m univ = 1) (f g : MeanBoundedLp X) :
    meanP m (f + g) ≤ meanP m f + meanP m g := by
  have h2 : meanP m (f + g) - meanP m f ≤ meanP m g := by
    refine le_meanP fun t ht hgt => ?_
    have : meanP m (f + g) - meanI m t ≤ meanP m f := by
      refine le_meanP fun s hs hfs => ?_
      have := meanP_le hm h1 (f := f + g) (mean_range_add hs ht)
        (fun x => by simp only [lp.coeFn_add, Pi.add_apply]; exact add_le_add (hfs x) (hgt x))
      rw [meanI_add hm h1 hs ht] at this
      linarith
    linarith
  linarith

theorem meanP_zero (hm : IsFinitelyAdditiveMeasure m) (h1 : m univ = 1) :
    meanP m (0 : MeanBoundedLp X) = 0 := by
  refine le_antisymm ?_ ?_
  · calc meanP m (0 : MeanBoundedLp X) ≤ meanI m (fun _ => 0) :=
          meanP_le hm h1 (mean_range_const _) (fun x => by simp)
      _ = 0 := meanI_const hm h1 0
  · refine le_meanP fun s hs hfs => ?_
    rw [← meanI_const hm h1 (0 : ℝ) (X := X)]
    exact meanI_mono hm h1 (mean_range_const _) hs (fun x => by simpa using hfs x)

/-- The upper integral is linear (Hahn–Banach plus uniform approximation). -/
theorem mean_exists_linear (hm : IsFinitelyAdditiveMeasure m) (h1 : m univ = 1) :
    ∃ L : (MeanBoundedLp X) →ₗ[ℝ] ℝ, ∀ f, L f = meanP m f := by
  obtain ⟨L, -, hL⟩ := exists_extension_of_le_sublinear
    ({ domain := ⊥, toFun := 0 } : (MeanBoundedLp X) →ₗ.[ℝ] ℝ) (meanP m)
    (fun c hc f => meanP_smul hm h1 hc f) (meanP_add_le hm h1)
    (fun x => by
      have hx : (x : MeanBoundedLp X) = 0 := (Submodule.mem_bot ℝ).1 x.2
      simp [hx, meanP_zero hm h1])
  refine ⟨L, fun f => le_antisymm (hL f) ?_⟩
  -- `L` agrees with `meanI` on finitely valued functions.
  have hLs : ∀ s hs, L (meanOfFin s hs) = meanI m s := by
    intro s hs
    refine le_antisymm ((hL _).trans (meanP_ofFin hm h1 s hs).le) ?_
    have hns := mean_range_map hs (fun v => -1 * v)
    have e : -(meanOfFin s hs) = meanOfFin (fun x => -1 * s x) hns := by
      ext x; simp
    have := hL (-(meanOfFin s hs))
    rw [map_neg, e, meanP_ofFin hm h1 _ hns, meanI_map hm h1 hs] at this
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs, hfs, hsf⟩ := mean_approx f hε
  have hs' := mean_range_map hs (fun v => v + -ε)
  have h3 : meanI m (fun x => s x + -ε) = meanI m s - ε := by
    rw [meanI_add hm h1 hs (mean_range_const _), meanI_const hm h1]; ring
  have h4 : L (meanOfFin _ hs') ≤ L f := by
    have := hL (meanOfFin _ hs' - f)
    have h0 : meanP m (meanOfFin _ hs' - f) ≤ 0 := by
      calc meanP m (meanOfFin _ hs' - f) ≤ meanI m (fun _ => 0) :=
            meanP_le hm h1 (mean_range_const _) (fun x => by
              simp only [lp.coeFn_sub, Pi.sub_apply, meanOfFin_apply]; linarith [hsf x])
        _ = 0 := meanI_const hm h1 0
    rw [map_sub] at this
    linarith
  rw [hLs] at h4
  calc meanP m f ≤ meanI m s := meanP_le hm h1 hs hfs
    _ ≤ L f + ε := by linarith

/-- **The integral** `∫ · dm` of a bounded function against a finitely additive probability
measure. -/
noncomputable def mean_integral (m : Set X → ℝ≥0∞) (hm : IsFinitelyAdditiveMeasure m)
    (h1 : m univ = 1) : (MeanBoundedLp X) →ₗ[ℝ] ℝ where
  toFun := meanP m
  map_add' f g := by
    obtain ⟨L, hL⟩ := mean_exists_linear hm h1
    rw [← hL, ← hL, ← hL, map_add]
  map_smul' c f := by
    obtain ⟨L, hL⟩ := mean_exists_linear hm h1
    rw [← hL, ← hL, map_smul]; rfl

theorem mean_integral_apply (hm : IsFinitelyAdditiveMeasure m) (h1 : m univ = 1) (f : MeanBoundedLp X) :
    mean_integral m hm h1 f = meanP m f := rfl

theorem mean_integral_nonneg (hm : IsFinitelyAdditiveMeasure m) (h1 : m univ = 1) (f : MeanBoundedLp X)
    (hf : ∀ x, 0 ≤ (f : X → ℝ) x) : 0 ≤ mean_integral m hm h1 f := by
  refine le_meanP fun s hs hfs => ?_
  rw [← meanI_const hm h1 (0 : ℝ) (X := X)]
  exact meanI_mono hm h1 (mean_range_const _) hs (fun x => (hf x).trans (hfs x))

theorem mean_integral_eq_const (hm : IsFinitelyAdditiveMeasure m) (h1 : m univ = 1) (f : MeanBoundedLp X)
    (c : ℝ) (hf : ∀ x, (f : X → ℝ) x = c) : mean_integral m hm h1 f = c := by
  have : f = meanOfFin (fun _ => c) (mean_range_const c) := by ext x; simp [hf]
  rw [this, mean_integral_apply, meanP_ofFin hm h1, meanI_const hm h1]

theorem mean_integral_one (hm : IsFinitelyAdditiveMeasure m) (h1 : m univ = 1) (f : MeanBoundedLp X)
    (hf : ∀ x, (f : X → ℝ) x = 1) : mean_integral m hm h1 f = 1 :=
  mean_integral_eq_const hm h1 f 1 hf

theorem mean_range_indicator (A : Set X) : (range (A.indicator (1 : X → ℝ))).Finite :=
  (Set.toFinite ({0, 1} : Set ℝ)).subset (by
    rintro _ ⟨x, rfl⟩; by_cases h : x ∈ A <;> simp [h])

/-- The indicator function of `A` as an element of `ℓ∞`. -/
noncomputable def mean_ind (A : Set X) : MeanBoundedLp X := meanOfFin _ (mean_range_indicator A)

@[simp] theorem mean_ind_apply (A : Set X) (x : X) :
    (mean_ind A : X → ℝ) x = A.indicator 1 x := rfl

theorem mean_integral_lshift {G : Type*} [Group G] {m : Set G → ℝ≥0∞}
    (hm : IsFinitelyAdditiveMeasure m) (h1 : m univ = 1) (hinv : IsInvariant G m) (g : G)
    (f : MeanBoundedLp G) : mean_integral m hm h1 (lshift g f) = mean_integral m hm h1 f := by
  have key : ∀ (g : G) (f : MeanBoundedLp G), meanP m (lshift g f) ≤ meanP m f := by
    intro g f
    refine le_meanP fun s hs hfs => ?_
    rw [← meanI_smul_inv hinv s g]
    exact meanP_le hm h1 ((hs.image id).subset (by rintro _ ⟨x, rfl⟩; exact ⟨_, ⟨_, rfl⟩, rfl⟩))
      (fun x => hfs _)
  refine le_antisymm (key g f) ?_
  have e : f = lshift g⁻¹ (lshift g f) := by
    ext x; show (f : G → ℝ) x = (f : G → ℝ) (g⁻¹ * (g⁻¹⁻¹ * x)); simp
  calc mean_integral m hm h1 f = meanP m (lshift g⁻¹ (lshift g f)) := by
        rw [mean_integral_apply, ← e]
    _ ≤ _ := key _ _

end Integral

/-! ### From a mean to a measure -/

section MeanToMeasure

/-- A bounded function with values in `[0, 1]`, as an element of `ℓ∞`. -/
noncomputable def mean_ofUnit {X : Type*} (f : X → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    lp (fun _ : X => ℝ) ∞ :=
  ⟨f, memℓp_infty_iff.2 ⟨1, by
    rintro _ ⟨x, rfl⟩
    simp only [Real.norm_eq_abs, abs_of_nonneg (hf x).1]
    exact (hf x).2⟩⟩

@[simp] theorem mean_ofUnit_apply {X : Type*} (f : X → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (x : X) : (mean_ofUnit f hf : X → ℝ) x = f x := rfl

/-- The general pull-back: an invariant mean on `Q`, a homomorphism `φ : G →* Q`, and a
`[0,1]`-valued finitely additive assignment `A ↦ F A` of bounded functions on `Q`, equivariant
along `φ`, give an invariant finitely additive probability measure on `G`,
namely `A ↦ ofReal (M (F A))`. -/
theorem mean_isAmenable_of_mean {G Q : Type*} [Group G] [Group Q] (φ : G →* Q)
    (M : lp (fun _ : Q => ℝ) ∞ →ₗ[ℝ] ℝ) (hM : IsInvariantMean Q M)
    (F : Set G → lp (fun _ : Q => ℝ) ∞)
    (hF0 : ∀ A q, 0 ≤ (F A : Q → ℝ) q) (hFe : ∀ q, (F ∅ : Q → ℝ) q = 0)
    (hFu : ∀ q, (F univ : Q → ℝ) q = 1)
    (hFadd : ∀ A B, Disjoint A B → ∀ q, (F (A ∪ B) : Q → ℝ) q = (F A : Q → ℝ) q + (F B : Q → ℝ) q)
    (hFinv : ∀ (g : G) A q, (F (g • A) : Q → ℝ) q = (F A : Q → ℝ) ((φ g)⁻¹ * q)) :
    IsAmenable G := by
  refine ⟨fun A => ENNReal.ofReal (M (F A)), ⟨?_, fun A B hAB => ?_⟩, ?_, fun g A => ?_⟩
  · have : F ∅ = 0 := by ext q; simp [hFe]
    simp [this]
  · have : F (A ∪ B) = F A + F B := by ext q; simp [hFadd A B hAB]
    simp only [this, map_add]
    exact ENNReal.ofReal_add (hM.1 _ (hF0 A)) (hM.1 _ (hF0 B))
  · simp [hM.2.1 _ hFu]
  · have : F (g • A) = lshift (φ g) (F A) := by ext q; exact hFinv g A q
    simp only [this, hM.2.2]

/-- **(2) ⇒ (1) of Theorem 1.15**: a left-invariant mean gives an invariant finitely additive
probability measure, `m A = ofReal (M 1_A)`. -/
theorem mean_isAmenable_of_hasInvariantMean {G : Type*} [Group G] (h : HasInvariantMean G) :
    IsAmenable G := by
  obtain ⟨M, hM⟩ := h
  refine mean_isAmenable_of_mean (MonoidHom.id G) M hM mean_ind (fun A q => ?_) (fun q => ?_)
    (fun q => ?_) (fun A B hAB q => ?_) (fun g A q => ?_)
  · simp only [mean_ind_apply]; by_cases h : q ∈ A <;> simp [h]
  · simp
  · simp
  · simp only [mean_ind_apply]; exact congrFun (Set.indicator_union_of_disjoint hAB (1 : G → ℝ)) q
  · simp only [mean_ind_apply, MonoidHom.id_apply]
    by_cases h : g⁻¹ * q ∈ A
    · have : q ∈ g • A := Set.mem_smul_set_iff_inv_smul_mem.2 h
      simp [h, this]
    · have : q ∉ g • A := fun h' => h (Set.mem_smul_set_iff_inv_smul_mem.1 h')
      simp [h, this]

/-- **(1) ⇒ (2) of Theorem 1.15**: integrating against an invariant finitely additive
probability measure is a left-invariant mean. -/
theorem mean_hasInvariantMean_of_isAmenable {G : Type*} [Group G] (h : IsAmenable G) :
    HasInvariantMean G := by
  obtain ⟨m, hm, h1, hinv⟩ := h
  exact ⟨mean_integral m hm h1, fun f hf => mean_integral_nonneg hm h1 f hf,
    fun f hf => mean_integral_one hm h1 f hf, fun g f => mean_integral_lshift hm h1 hinv g f⟩

theorem mean_isAmenable_iff_hasInvariantMean (G : Type*) [Group G] :
    IsAmenable G ↔ HasInvariantMean G :=
  ⟨mean_hasInvariantMean_of_isAmenable, mean_isAmenable_of_hasInvariantMean⟩

end MeanToMeasure

theorem isAmenable_of_isAmenable_of_isAmenable_quotient' {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (hN : IsAmenable N) (hQ : IsAmenable (G ⧸ N)) :
    IsAmenable G := by
  obtain ⟨ν, hν, hν1, hνinv⟩ := hN
  obtain ⟨M, hM⟩ := mean_hasInvariantMean_of_isAmenable hQ
  have hbd : ∀ (A : Set G) (q : G ⧸ N),
      0 ≤ (ν {n : N | q.out * n ∈ A}).toReal ∧ (ν {n : N | q.out * n ∈ A}).toReal ≤ 1 := by
    intro A q
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have := mean_mono ν hν (subset_univ {n : N | q.out * n ∈ A})
    rw [hν1] at this
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top this
  refine mean_isAmenable_of_mean (QuotientGroup.mk' N) M hM
    (fun A => mean_ofUnit _ (hbd A)) (fun A q => (hbd A q).1) (fun q => ?_) (fun q => ?_)
    (fun A B hAB q => ?_) (fun g A q => ?_)
  · simp [hν.1]
  · simp [hν1]
  · simp only [mean_ofUnit_apply]
    have e : {n : N | q.out * n ∈ A ∪ B} = {n : N | q.out * n ∈ A} ∪ {n : N | q.out * n ∈ B} := by
      ext n; simp
    rw [e, hν.2 _ _ ?_, ENNReal.toReal_add (mean_ne_top ν hν hν1 _) (mean_ne_top ν hν hν1 _)]
    exact Set.disjoint_left.2 fun n h1 h2 => Set.disjoint_left.1 hAB h1 h2
  · simp only [mean_ofUnit_apply]
    -- the representative of `(gN)⁻¹ q` is `g⁻¹ * q.out * k` for some `k ∈ N`
    set a := g⁻¹ * q.out with ha
    have hmk : ((QuotientGroup.mk' N g)⁻¹ * q : G ⧸ N) = (a : G ⧸ N) := by
      rw [ha, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq']; rfl
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul N a
    rw [hmk, hk]
    have e1 : {n : N | q.out * n ∈ g • A} = {n : N | a * n ∈ A} := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, ha, mul_assoc]
    have e2 : {n : N | a * k * n ∈ A} = k⁻¹ • {n : N | a * n ∈ A} := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_smul_set_iff_inv_smul_mem, inv_inv, smul_eq_mul,
        Subgroup.coe_mul, mul_assoc]
    rw [e1, e2, hνinv]

end Garrido.Lib

namespace Garrido.Lib

open scoped Pointwise symmDiff ENNReal
open Finset

section Layer

variable {G : Type*} [Group G] [DecidableEq G]

/-- The indicator function of a finite set, as a real-valued function. -/
noncomputable def namInd (S : Finset G) (x : G) : ℝ := if x ∈ S then 1 else 0

omit [Group G] in
lemma nam_abs_split {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) (S : Finset G)
    (hS : ∀ x, x ∈ S ↔ 0 < f x) (m : ℝ) (hm : ∀ x ∈ S, m ≤ f x) (x y : G) :
    |f x - f y| = m * |namInd S x - namInd S y|
      + |(f x - m * namInd S x) - (f y - m * namInd S y)| := by
  have h0 : ∀ z, z ∉ S → f z = 0 := fun z hz =>
    le_antisymm (not_lt.1 (fun h => hz ((hS z).2 h))) (hf z)
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · simp [namInd, hx, hy]
  · have := hm x hx
    rw [h0 y hy]; simp only [namInd, hx, hy, if_true, if_false]
    have h2 : 0 ≤ f x - m := by linarith
    norm_num [abs_of_nonneg (hf x), abs_of_nonneg h2]
  · have := hm y hy
    rw [h0 x hx]; simp only [namInd, hx, hy, if_true, if_false]
    have h2 : m - f y ≤ 0 := by linarith
    norm_num [abs_of_nonneg (hf y), abs_of_nonpos h2]
  · simp [namInd, hx, hy, h0 x hx, h0 y hy]

omit [Group G] in
lemma nam_sum_ind {S T : Finset G} (h : S ⊆ T) : ∑ x ∈ T, namInd S x = S.card := by
  unfold namInd
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 h]; simp

lemma nam_layer (A S0 T : Finset G) (hS0T : S0 ⊆ T) (ε : ℝ) :
    ∀ n : ℕ, ∀ f : G → ℝ, (∀ x, 0 ≤ f x) → (∀ x, 0 < f x → x ∈ S0) →
      (S0.filter (fun x => 0 < f x)).card ≤ n → (∃ x, 0 < f x) →
      ∑ a ∈ A, ∑ x ∈ T, |f x - f (a⁻¹ * x)| ≤ ε * ∑ x ∈ T, f x →
      ∃ F : Finset G, F.Nonempty ∧ F ⊆ S0 ∧
        ∑ a ∈ A, ∑ x ∈ T, |namInd F x - namInd F (a⁻¹ * x)| ≤ ε * F.card := by
  intro n
  induction n with
  | zero =>
    intro f _ hsupp hcard hex _
    obtain ⟨x, hx⟩ := hex
    have : x ∈ S0.filter (fun x => 0 < f x) := Finset.mem_filter.2 ⟨hsupp x hx, hx⟩
    have := Finset.card_pos.2 ⟨x, this⟩
    omega
  | succ n ih =>
    intro f hf hsupp hcard hex hD
    set S := S0.filter (fun x => 0 < f x) with hSdef
    have hSmem : ∀ x, x ∈ S ↔ 0 < f x := fun x =>
      ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨hsupp x h, h⟩⟩
    have hSne : S.Nonempty := by
      obtain ⟨x, hx⟩ := hex; exact ⟨x, (hSmem x).2 hx⟩
    set m := S.inf' hSne f with hmdef
    have hm : ∀ x ∈ S, m ≤ f x := fun x hx => Finset.inf'_le f hx
    obtain ⟨x0, hx0S, hx0⟩ := Finset.exists_mem_eq_inf' hSne f
    have hm0 : 0 < m := by rw [hmdef, hx0]; exact (hSmem x0).1 hx0S
    set g : G → ℝ := fun x => f x - m * namInd S x with hgdef
    have hSsub : S ⊆ S0 := Finset.filter_subset _ _
    have hsplit : ∑ a ∈ A, ∑ x ∈ T, |f x - f (a⁻¹ * x)| =
        m * ∑ a ∈ A, ∑ x ∈ T, |namInd S x - namInd S (a⁻¹ * x)| +
          ∑ a ∈ A, ∑ x ∈ T, |g x - g (a⁻¹ * x)| := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      exact nam_abs_split hf S hSmem m hm x (a⁻¹ * x)
    by_cases hcase : ∑ a ∈ A, ∑ x ∈ T, |namInd S x - namInd S (a⁻¹ * x)| ≤ ε * S.card
    · exact ⟨S, hSne, hSsub, hcase⟩
    push Not at hcase
    have hST : S ⊆ T := hSsub.trans hS0T
    have hN : ∑ x ∈ T, f x = m * S.card + ∑ x ∈ T, g x := by
      rw [← nam_sum_ind hST, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [hgdef]
    have hg0 : ∀ x, 0 ≤ g x := by
      intro x
      by_cases hx : x ∈ S
      · simp [hgdef, namInd, hx, hm x hx]
      · simp [hgdef, namInd, hx, hf x]
    have hgf : ∀ x, g x ≤ f x := by
      intro x; simp only [hgdef, namInd]; split_ifs <;> linarith
    by_cases hgex : ∃ x, 0 < g x
    · refine ih g hg0 (fun x hx => hsupp x ((lt_of_lt_of_le hx (hgf x)))) ?_ hgex ?_
      · have hsub : S0.filter (fun x => 0 < g x) ⊆ S.erase x0 := by
          intro x hx
          have hx' := (Finset.mem_filter.1 hx).2
          refine Finset.mem_erase.2 ⟨?_, (hSmem x).2 (lt_of_lt_of_le hx' (hgf x))⟩
          rintro rfl
          have : g x = 0 := by
            simp only [hgdef, namInd, if_pos hx0S]; rw [hmdef, hx0]; ring
          linarith
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hx0S] at this
        omega
      · have := mul_lt_mul_of_pos_left hcase hm0
        have e : ε * (m * S.card) = m * (ε * S.card) := by ring
        rw [hsplit, hN, mul_add] at hD
        linarith
    · push Not at hgex
      have hgz : ∀ x, g x = 0 := fun x => le_antisymm (hgex x) (hg0 x)
      have := mul_lt_mul_of_pos_left hcase hm0
      simp only [hgz, sub_self, abs_zero, Finset.sum_const_zero, add_zero] at hsplit hN
      have e : ε * (m * S.card) = m * (ε * S.card) := by ring
      rw [hsplit, hN] at hD
      linarith

lemma nam_card_symmDiff (F T : Finset G) (a : G) (hF : F ⊆ T) (haF : ∀ x ∈ F, a * x ∈ T) :
    (((a • (F : Set G)) ∆ (F : Set G)).ncard : ℝ) =
      ∑ x ∈ T, |namInd F x - namInd F (a⁻¹ * x)| := by
  have hcoe : (a • (F : Set G)) ∆ (F : Set G) = ((a • F) ∆ F : Finset G) := by
    push_cast; rfl
  have hmem : ∀ x, x ∈ a • F ↔ a⁻¹ * x ∈ F := by
    intro x
    rw [Finset.mem_smul_finset]
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa [smul_eq_mul] using hy
    · intro h; exact ⟨a⁻¹ * x, h, by simp [smul_eq_mul]⟩
  have hsub : (a • F) ∆ F ⊆ T := by
    intro x hx
    rcases Finset.mem_symmDiff.1 hx with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := haF _ ((hmem x).1 h1); simpa using this
    · exact hF h1
  rw [hcoe, Set.ncard_coe_finset, Finset.card_eq_sum_ones, Nat.cast_sum,
    ← Finset.inter_eq_right.2 hsub, ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h1 : x ∈ F <;> by_cases h2 : a⁻¹ * x ∈ F <;>
    simp [namInd, Finset.mem_symmDiff, hmem, h1, h2]

end Layer

section Mean

variable {G : Type*} [Group G]

/-- A finitely supported function as an element of `ℓ¹(G)`. -/
noncomputable def namι : (G →₀ ℝ) →ₗ[ℝ] lp (fun _ : G => ℝ) 1 where
  toFun f := ⟨⇑f, (memℓp_zero (f.support.finite_toSet.subset
    (fun i hi => by simpa using hi))).of_exponent_ge zero_le⟩
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl

omit [Group G] in
lemma nam_ι_apply (f : G →₀ ℝ) (x : G) : (namι f : G → ℝ) x = f x := rfl

omit [Group G] in
lemma nam_sum_le_norm (v : lp (fun _ : G => ℝ) 1) (T : Finset G) :
    ∑ x ∈ T, |(v : G → ℝ) x| ≤ ‖v‖ := by
  have := lp.sum_rpow_le_norm_rpow (p := 1) (by norm_num) v T
  simpa using this

lemma nam_step1 (hmean : HasInvariantMean G) (A : Finset G) (δ : ℝ) (hδ : 0 < δ) :
    ∃ f : G →₀ ℝ, (∀ x, 0 ≤ f x) ∧ (f.sum fun _ r => r) = 1 ∧
      ∀ a ∈ A, ‖namι (f - Finsupp.lmapDomain ℝ ℝ (fun x => a * x) f)‖ < δ := by
  classical
  obtain ⟨M, hpos, hone, hinv⟩ := hmean
  by_contra hcon
  push Not at hcon
  let E := A → lp (fun _ : G => ℝ) 1
  let L : (G →₀ ℝ) →ₗ[ℝ] E := LinearMap.pi fun a =>
    namι ∘ₗ (LinearMap.id - Finsupp.lmapDomain ℝ ℝ (fun x => (a : G) * x))
  let Φ : Set (G →₀ ℝ) := {f | (∀ x, 0 ≤ f x) ∧ (f.sum fun _ r => r) = 1}
  have hΦ : Convex ℝ Φ := by
    intro f hf g hg s t hs ht hst
    refine ⟨fun x => ?_, ?_⟩
    · have := hf.1 x; have := hg.1 x
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      positivity
    · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.sum_smul_index' (fun _ => rfl)]
      simp only [smul_eq_mul]
      rw [← Finsupp.mul_sum, ← Finsupp.mul_sum, hf.2, hg.2]
      linarith
  have hC : Convex ℝ (L '' Φ) := hΦ.linear_image L
  have hdisj : Disjoint (Metric.ball (0 : E) δ) (L '' Φ) := by
    rw [Set.disjoint_left]
    rintro v hv ⟨f, hf, rfl⟩
    obtain ⟨a, ha, hle⟩ := hcon f hf.1 hf.2
    have h1 : ‖L f‖ < δ := by rwa [Metric.mem_ball, dist_zero_right] at hv
    have h2 := lt_of_le_of_lt (norm_le_pi_norm (L f) ⟨a, ha⟩) h1
    exact absurd h2 (not_lt.2 hle)
  obtain ⟨φ, u, hball, hΦu⟩ :=
    geometric_hahn_banach_open (convex_ball 0 δ) Metric.isOpen_ball hC hdisj
  have hu : 0 < u := by simpa using hball 0 (Metric.mem_ball_self hδ)
  let e1 : G → lp (fun _ : G => ℝ) 1 := fun y => lp.single 1 y (1 : ℝ)
  let b : A → G → ℝ := fun a y => φ (Pi.single a (e1 y) : E)
  have hb : ∀ a y, |b a y| ≤ ‖φ‖ := fun a y => by
    have := φ.le_opNorm (Pi.single a (e1 y) : E)
    have e : ‖(Pi.single a (e1 y) : E)‖ = 1 := by
      rw [Pi.norm_single, lp.norm_single (by norm_num)]; simp
    rw [e, mul_one] at this
    exact this
  let β : A → lp (fun _ : G => ℝ) ∞ := fun a =>
    ⟨b a, memℓp_infty_iff.2 ⟨‖φ‖, by rintro _ ⟨y, rfl⟩; simpa [Real.norm_eq_abs] using hb a y⟩⟩
  have key : ∀ y, u ≤ ∑ a : A, (b a y - b a (a * y)) := by
    intro y
    have hy : Finsupp.single y (1 : ℝ) ∈ Φ := by
      refine ⟨fun x => ?_, by simp⟩
      rw [Finsupp.single_apply]; split_ifs <;> norm_num
    have h := hΦu _ ⟨_, hy, rfl⟩
    have hL : L (Finsupp.single y 1) =
        ∑ a : A, (Pi.single a (e1 y - e1 ((a : G) * y)) : E) := by
      rw [Finset.univ_sum_single]
      funext a; ext x
      show (namι (Finsupp.single y 1 - Finsupp.lmapDomain ℝ ℝ (fun x => (a : G) * x)
        (Finsupp.single y 1)) : G → ℝ) x = _
      rw [nam_ι_apply]
      simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.coe_sub,
        Pi.sub_apply, Finsupp.single_apply, e1, lp.coeFn_sub, lp.single_apply, Pi.single_apply]
      simp only [eq_comm]
    rw [hL, map_sum] at h
    refine h.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.single_sub, map_sub]
  let one : lp (fun _ : G => ℝ) ∞ :=
    ⟨fun _ => 1, memℓp_infty_iff.2 ⟨1, by rintro _ ⟨y, rfl⟩; simp⟩⟩
  let B := ∑ a : A, (β a - lshift (a : G)⁻¹ (β a))
  have hB : ∀ y, (B : G → ℝ) y = ∑ a : A, (b a y - b a (a * y)) := by
    intro y
    simp only [B, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_sub, Pi.sub_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [lshift, β]
  have h1 := hpos (B - u • one) (fun y => by
    simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hB]
    have : (one : G → ℝ) y = 1 := rfl
    rw [this]; linarith [key y])
  have h2 : M B = 0 := by
    simp only [B, map_sum, map_sub, hinv, sub_self, Finset.sum_const_zero]
  have h3 : M one = 1 := hone one (fun _ => rfl)
  rw [map_sub, map_smul, h2, h3] at h1
  simp at h1
  linarith

end Mean

/-- Namioka's argument (Garrido, proof of Theorem 3.6, p. 9): a group with a left-invariant
mean on `ℓ^∞(G)` satisfies the Følner condition. -/
theorem nam_satisfiesFoelnerCondition_of_hasInvariantMean (G : Type*) [Group G]
    (hmean : HasInvariantMean G) : SatisfiesFoelnerCondition G := by
  classical
  intro A hA ε hε
  set A' := hA.toFinset
  have hδ : 0 < ε / (A'.card + 1) := by positivity
  obtain ⟨f, hf0, hf1, hfA⟩ := nam_step1 hmean A' _ hδ
  set S0 := f.support
  set T := S0 ∪ (A' ×ˢ S0).image (fun p => p.1 * p.2)
  have hS0T : S0 ⊆ T := Finset.subset_union_left
  have hAT : ∀ a ∈ A', ∀ x ∈ S0, a * x ∈ T := fun a ha x hx =>
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨(a, x), Finset.mem_product.2 ⟨ha, hx⟩, rfl⟩)
  have hN : ∑ x ∈ T, f x = 1 := by
    rw [← hf1]
    exact (Finsupp.sum_of_support_subset f hS0T (fun _ r => r) (fun _ _ => rfl)).symm
  have hDa : ∀ a ∈ A', ∑ x ∈ T, |f x - f (a⁻¹ * x)| ≤ ε / (A'.card + 1) := by
    intro a ha
    refine le_trans ?_ (hfA a ha).le
    refine le_trans (le_of_eq ?_) (nam_sum_le_norm _ T)
    refine Finset.sum_congr rfl fun x _ => ?_
    have hmd : Finsupp.mapDomain (fun y => a * y) f x = f (a⁻¹ * x) := by
      simpa using Finsupp.mapDomain_apply (mul_right_injective a) f (a⁻¹ * x)
    rw [nam_ι_apply, Finsupp.coe_sub, Pi.sub_apply, Finsupp.lmapDomain_apply, hmd]
  have hD : ∑ a ∈ A', ∑ x ∈ T, |f x - f (a⁻¹ * x)| ≤ ε * ∑ x ∈ T, f x := by
    rw [hN, mul_one]
    calc _ ≤ ∑ _a ∈ A', ε / (A'.card + 1) := Finset.sum_le_sum hDa
      _ = A'.card * (ε / (A'.card + 1)) := by simp
      _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
  have hex : ∃ x, 0 < f x := by
    by_contra h
    push Not at h
    have : ∑ x ∈ T, f x = 0 := Finset.sum_eq_zero fun x _ => le_antisymm (h x) (hf0 x)
    linarith
  obtain ⟨F, hFne, hFS0, hF⟩ := nam_layer A' S0 T hS0T ε S0.card f hf0
    (fun x hx => Finsupp.mem_support_iff.2 hx.ne') (Finset.card_le_card (Finset.filter_subset _ _))
    hex hD
  refine ⟨↑F, F.finite_toSet, by simpa using hFne, fun a ha => ?_⟩
  have ha' : a ∈ A' := hA.mem_toFinset.2 ha
  rw [nam_card_symmDiff F T a (hFS0.trans hS0T) (fun x hx => hAT a ha' x (hFS0 hx)),
    Set.ncard_coe_finset, div_le_iff₀ (by exact_mod_cast hFne.card_pos)]
  exact le_trans (Finset.single_le_sum
    (f := fun a => ∑ x ∈ T, |namInd F x - namInd F (a⁻¹ * x)|)
    (fun a _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) ha') hF


end Garrido.Lib

namespace Garrido

alias isAmenable_subgroup := Lib.isAmenable_subgroup'
alias isAmenable_of_isAmenable_of_isAmenable_quotient :=
  Lib.isAmenable_of_isAmenable_of_isAmenable_quotient'

theorem satisfiesFoelnerCondition_of_isAmenable (G : Type*) [Group G] (h : IsAmenable G) :
    SatisfiesFoelnerCondition G :=
  Lib.nam_satisfiesFoelnerCondition_of_hasInvariantMean G
    (Lib.mean_hasInvariantMean_of_isAmenable h)

end Garrido

end

section

-- Adapted from accepted Formalpedia proofs by dbenbenn under Apache-2.0.

-- url     : https://prove2.me/submissions/403d3afe-bc1f-49ee-aeb4-b7a9f7a21c70
namespace Garrido.Lib

open scoped ENNReal Pointwise Topology
open Filter Set Garrido

/-- Compactness: almost-invariant finitely additive probability measures for every finite set and
every tolerance give an invariant one (ultrafilter limit). -/
theorem ab_isAmenable_of_almostInvariant (G : Type*) [Group G]
    (h : ∀ (A : Finset G) (ε : ℝ≥0∞), 0 < ε → ∃ m : Set G → ℝ≥0∞,
      IsFinitelyAdditiveMeasure m ∧ m Set.univ = 1 ∧ ∀ a ∈ A, ∀ s : Set G, m (a • s) ≤ m s + ε) :
    IsAmenable G := by
  classical
  choose m hm using fun i : Finset G × ℕ => h i.1 ((i.2 : ℝ≥0∞)⁻¹)
    (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _))
  let U : Ultrafilter (Finset G × ℕ) := Ultrafilter.of atTop
  have hU : (U : Filter (Finset G × ℕ)) ≤ atTop := Ultrafilter.of_le _
  let M : Set G → ℝ≥0∞ := fun s => limUnder U (fun i => m i s)
  have hM : ∀ s, Tendsto (fun i => m i s) U (𝓝 (M s)) := by
    intro s
    obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds (U.map (fun i => m i s))
      (by simp)
    exact tendsto_nhds_limUnder ⟨x, hx⟩
  have hε : Tendsto (fun i : Finset G × ℕ => ((i.2 : ℝ≥0∞)⁻¹)) U (𝓝 0) := by
    refine Tendsto.mono_left ?_ hU
    rw [← prod_atTop_atTop_eq]
    exact ENNReal.tendsto_inv_nat_nhds_zero.comp tendsto_snd
  have hle : ∀ (a : G) (s : Set G), M (a • s) ≤ M s := by
    intro a s
    have h2 : Tendsto (fun i : Finset G × ℕ => m i s + (i.2 : ℝ≥0∞)⁻¹) U (𝓝 (M s + 0)) :=
      (hM s).add hε
    rw [add_zero] at h2
    refine le_of_tendsto_of_tendsto (hM (a • s)) h2 ?_
    have hev : ∀ᶠ i : Finset G × ℕ in atTop, a ∈ i.1 := by
      filter_upwards [eventually_ge_atTop (({a} : Finset G), 0)] with i hi
      exact hi.1 (Finset.mem_singleton_self a)
    filter_upwards [hU hev] with i hi
    exact (hm i).2.2 a hi s
  refine ⟨M, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact tendsto_nhds_unique (hM ∅) (by simp only [(hm _).1.1]; exact tendsto_const_nhds)
  · intro s t hst
    refine tendsto_nhds_unique (hM (s ∪ t)) ?_
    simp only [(hm _).1.2 s t hst]
    exact (hM s).add (hM t)
  · exact tendsto_nhds_unique (hM univ) (by simp only [(hm _).2.1]; exact tendsto_const_nhds)
  · intro a s
    refine le_antisymm (hle a s) ?_
    calc M s = M (a⁻¹ • a • s) := by rw [inv_smul_smul]
      _ ≤ M (a • s) := hle _ _

/-- Monotonicity of a finitely additive measure. -/
theorem ab_mono {X : Type*} {m : Set X → ℝ≥0∞} (hm : IsFinitelyAdditiveMeasure m)
    {s t : Set X} (hst : s ⊆ t) : m s ≤ m t := by
  have : t = s ∪ (t \ s) := (Set.union_sdiff_cancel hst).symm
  rw [this, hm.2 s (t \ s) Set.disjoint_sdiff_right]
  exact le_self_add

/-- Averaging a measure along `1, g, …, g^(N-1)`. -/
noncomputable def ab_avg {G : Type*} [Group G] (g : G) (N : ℕ) (m : Set G → ℝ≥0∞) :
    Set G → ℝ≥0∞ :=
  fun s => (∑ c ∈ Finset.range N, m (g ^ c • s)) * (N : ℝ≥0∞)⁻¹

theorem ab_avg_fa {G : Type*} [Group G] (g : G) (N : ℕ) {m : Set G → ℝ≥0∞}
    (hm : IsFinitelyAdditiveMeasure m) : IsFinitelyAdditiveMeasure (ab_avg g N m) := by
  refine ⟨?_, ?_⟩
  · simp [ab_avg, Set.smul_set_empty, hm.1]
  · intro s t hst
    simp only [ab_avg, Set.smul_set_union]
    rw [← add_mul, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    exact hm.2 _ _ ((Set.disjoint_smul_set).2 hst)

theorem ab_avg_univ {G : Type*} [Group G] (g : G) {N : ℕ} (hN : N ≠ 0) {m : Set G → ℝ≥0∞}
    (h1 : m Set.univ = 1) : ab_avg g N m Set.univ = 1 := by
  simp only [ab_avg, Set.smul_set_univ, h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast hN) (ENNReal.natCast_ne_top N)

theorem ab_avg_shift {G : Type*} [Group G] (g : G) (N : ℕ) {m : Set G → ℝ≥0∞}
    (hm : IsFinitelyAdditiveMeasure m) (h1 : m Set.univ = 1) (s : Set G) :
    ab_avg g N m (g • s) ≤ ab_avg g N m s + (N : ℝ≥0∞)⁻¹ := by
  simp only [ab_avg]
  have hs : ∀ c : ℕ, g ^ c • g • s = g ^ (c + 1) • s := by
    intro c; rw [smul_smul, pow_succ]
  simp only [hs]
  have key : ∑ c ∈ Finset.range N, m (g ^ (c + 1) • s)
      ≤ ∑ c ∈ Finset.range N, m (g ^ c • s) + 1 := by
    have e := Finset.sum_range_succ' (fun c => m (g ^ c • s)) N
    rw [Finset.sum_range_succ] at e
    calc ∑ c ∈ Finset.range N, m (g ^ (c + 1) • s)
        ≤ ∑ c ∈ Finset.range N, m (g ^ (c + 1) • s) + m (g ^ 0 • s) := le_self_add
      _ = ∑ c ∈ Finset.range N, m (g ^ c • s) + m (g ^ N • s) := e.symm
      _ ≤ _ := by
        gcongr
        rw [← h1]; exact ab_mono hm (Set.subset_univ _)
  calc (∑ c ∈ Finset.range N, m (g ^ (c + 1) • s)) * (N : ℝ≥0∞)⁻¹
      ≤ (∑ c ∈ Finset.range N, m (g ^ c • s) + 1) * (N : ℝ≥0∞)⁻¹ := by gcongr
    _ = _ := by rw [add_mul, one_mul]

theorem ab_avg_comm {G : Type*} [CommGroup G] (g h : G) (N : ℕ) {m : Set G → ℝ≥0∞}
    {ε : ℝ≥0∞} (hh : ∀ s : Set G, m (h • s) ≤ m s + ε) (hN : N ≠ 0) (s : Set G) :
    ab_avg g N m (h • s) ≤ ab_avg g N m s + ε := by
  simp only [ab_avg]
  have hs : ∀ c : ℕ, g ^ c • h • s = h • g ^ c • s := by
    intro c; rw [smul_smul, smul_smul, mul_comm]
  simp only [hs]
  calc (∑ c ∈ Finset.range N, m (h • g ^ c • s)) * (N : ℝ≥0∞)⁻¹
      ≤ (∑ c ∈ Finset.range N, (m (g ^ c • s) + ε)) * (N : ℝ≥0∞)⁻¹ := by
        gcongr with c; exact hh _
    _ = (∑ c ∈ Finset.range N, m (g ^ c • s)) * (N : ℝ≥0∞)⁻¹ + ε := by
        rw [Finset.sum_add_distrib, add_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_comm (N : ℝ≥0∞) ε, mul_assoc,
          ENNReal.mul_inv_cancel (by exact_mod_cast hN) (ENNReal.natCast_ne_top N), mul_one]

theorem ab_almostInvariant_comm {G : Type*} [CommGroup G] (A : Finset G) {N : ℕ} (hN : N ≠ 0) :
    ∃ m : Set G → ℝ≥0∞, IsFinitelyAdditiveMeasure m ∧ m Set.univ = 1 ∧
      ∀ a ∈ A, ∀ s : Set G, m (a • s) ≤ m s + (N : ℝ≥0∞)⁻¹ := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨fun s => if (1 : G) ∈ s then 1 else 0, ⟨by simp, ?_⟩, by simp, by simp⟩
    intro s t hst
    by_cases hs : (1 : G) ∈ s
    · have ht : (1 : G) ∉ t := Set.disjoint_left.1 hst hs
      simp [hs, ht]
    · by_cases ht : (1 : G) ∈ t <;> simp [hs, ht]
  | insert a A _ ih =>
    obtain ⟨m, hm, h1, hA⟩ := ih
    refine ⟨ab_avg a N m, ab_avg_fa a N hm, ab_avg_univ a hN h1, ?_⟩
    intro b hb s
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact ab_avg_shift b N hm h1 s
    · exact ab_avg_comm a b N (hA b hb) hN s

theorem isAmenable_of_commGroup' (G : Type*) [CommGroup G] : IsAmenable G := by
  refine ab_isAmenable_of_almostInvariant G fun A ε hε => ?_
  obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt hε.ne'
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  obtain ⟨m, hm, h1, hA⟩ := ab_almostInvariant_comm A hN0
  exact ⟨m, hm, h1, fun a ha s => (hA a ha s).trans (by gcongr)⟩

end Garrido.Lib

-- url     : https://prove2.me/submissions/a6463870-fdbb-43a2-a962-614686b30841
namespace Garrido.Lib

open Garrido
open scoped ENNReal Pointwise

universe u

/-! ### Pushforward -/

/-! ### Example 2.1 -/

theorem isAmenable_of_finite' (G : Type*) [Group G] [Finite G] : IsAmenable G := by
  classical
  have := Fintype.ofFinite G
  have hG : (Nat.card G : ℝ≥0∞) ≠ 0 := by
    simp [Nat.card_eq_fintype_card, Fintype.card_ne_zero]
  have hGt : (Nat.card G : ℝ≥0∞) ≠ ∞ := by simp
  refine ⟨fun s => (s.ncard : ℝ≥0∞) / (Nat.card G : ℝ≥0∞), ⟨?_, ?_⟩, ?_, ?_⟩
  · simp
  · intro s t hst
    dsimp only
    rw [Set.ncard_union_eq hst (Set.toFinite s) (Set.toFinite t), Nat.cast_add,
      ENNReal.add_div]
  · dsimp only
    rw [Set.ncard_univ]
    exact ENNReal.div_self hG hGt
  · intro g s
    dsimp only
    rw [← Set.image_smul, Set.ncard_image_of_injective s (MulAction.injective g)]

/-! ### Proposition 2.2(1) -/

/-! ### Proposition 2.2(3) -/


/-! ### Corollary 2.4, from Propositions 2.3 and 2.2(2) taken as hypotheses -/

section Hyp

variable (h23 : ∀ (K : Type u) [CommGroup K], IsAmenable K)
  (h222 : ∀ (K : Type u) [Group K] (N : Subgroup K) [N.Normal],
    IsAmenable N → IsAmenable (K ⧸ N) → IsAmenable K)
include h23 h222

end Hyp

end Garrido.Lib

end

section

namespace Garrido

theorem isAmenable_of_surjective {G K : Type*} [Group G] [Group K]
    (f : G →* K) (hf : Function.Surjective f) (hG : IsAmenable G) : IsAmenable K :=
  Lib.clo_isAmenable_of_push hG f fun k => by
    obtain ⟨g, rfl⟩ := hf k
    exact ⟨g, f.map_mul g⟩

theorem isAmenable_of_injective {G K : Type*} [Group G] [Group K]
    (f : G →* K) (hf : Function.Injective f) (hK : IsAmenable K) : IsAmenable G := by
  let e := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun a b he => hf (congrArg (fun k : f.range => (k : K)) he),
      MonoidHom.rangeRestrict_surjective f⟩
  exact isAmenable_of_surjective e.symm.toMonoidHom e.symm.surjective
    (isAmenable_subgroup hK f.range)

theorem isAmenable_semidirect {N P : Type*} [Group N] [Group P] (φ : P →* MulAut N)
    (hN : IsAmenable N) (hP : IsAmenable P) : IsAmenable (N ⋊[φ] P) := by
  let projection : (N ⋊[φ] P) →* P := SemidirectProduct.rightHom
  refine isAmenable_of_isAmenable_of_isAmenable_quotient projection.ker ?_ ?_
  · rw [show projection.ker = (SemidirectProduct.inl (φ := φ)).range from
      SemidirectProduct.range_inl_eq_ker_rightHom.symm]
    exact isAmenable_of_surjective (SemidirectProduct.inl (φ := φ)).rangeRestrict
      (MonoidHom.rangeRestrict_surjective _) hN
  · let e := QuotientGroup.quotientKerEquivOfSurjective projection
        SemidirectProduct.rightHom_surjective
    exact isAmenable_of_surjective e.symm.toMonoidHom e.symm.surjective hP

end Garrido

namespace SelfWreathAutomata.FiveTracks

private def trackAction : EvenPerm →* MulAut (Multiplicative (Track → ℤ)) where
  toFun σ := {
    toFun := fun m => Multiplicative.ofAdd (m.toAdd ∘ σ.val.symm)
    invFun := fun m => Multiplicative.ofAdd (m.toAdd ∘ σ.val)
    left_inv := by
      intro m
      funext i
      change m.toAdd (σ.val.symm (σ.val i)) = m.toAdd i
      simp
    right_inv := by
      intro m
      funext i
      change m.toAdd (σ.val (σ.val.symm i)) = m.toAdd i
      simp
    map_mul' := by intros; rfl
  }
  map_one' := by ext m; rfl
  map_mul' _ _ := by ext m; rfl

private abbrev TrackTranslations := Multiplicative (Track → ℤ) ⋊[trackAction] EvenPerm

private theorem trackAction_compatible (σ : EvenPerm) :
    translation.comp (trackAction σ).toMonoidHom =
      (MulAut.conj (trackPermutation σ)).toMonoidHom.comp translation := by
  ext m x <;> simp [trackAction, trackPermutation, translation, MulAut.conj_apply,
    Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  rfl

private def trackTranslationsToPerm : TrackTranslations →* Equiv.Perm Alphabet :=
  SemidirectProduct.lift translation trackPermutation trackAction_compatible

private theorem alphabet_subset_translations :
    AlphabetGroup ≤ trackTranslationsToPerm.range := by
  apply (Subgroup.closure_le _).mpr
  rintro _ (⟨σ, rfl⟩ | ⟨⟨i,j⟩, rfl⟩)
  · exact ⟨SemidirectProduct.inr σ, SemidirectProduct.lift_inr
      translation trackPermutation trackAction_compatible σ⟩
  · exact ⟨SemidirectProduct.inl (Multiplicative.ofAdd (direction i j)),
      SemidirectProduct.lift_inl translation trackPermutation trackAction_compatible _⟩

theorem alphabet_amenable : Garrido.IsAmenable AlphabetGroup := by
  have hT : Garrido.IsAmenable TrackTranslations :=
    Garrido.isAmenable_semidirect trackAction (Garrido.Lib.isAmenable_of_commGroup' _)
      (Garrido.Lib.isAmenable_of_finite' _)
  have hR : Garrido.IsAmenable trackTranslationsToPerm.range :=
    Garrido.isAmenable_of_surjective trackTranslationsToPerm.rangeRestrict
      (MonoidHom.rangeRestrict_surjective _) hT
  exact Garrido.isAmenable_of_injective (Subgroup.inclusion alphabet_subset_translations)
    (Subgroup.inclusion_injective alphabet_subset_translations) hR

/-- Every alphabet permutation changes the height by a bounded amount. -/
theorem alphabet_bounded_displacement (g : AlphabetGroup) :
    ∃ B : ℕ, ∀ x : Alphabet, |(g.val x).2 - x.2| ≤ (B : ℤ) := by
  obtain ⟨⟨m, σ⟩, hg⟩ := alphabet_subset_translations g.property
  let bound := Finset.univ.sup fun i : Track => (m.toAdd i).natAbs
  refine ⟨bound, fun x => ?_⟩
  have hx : (g.val x).2 = x.2 + m.toAdd (σ.val x.1) := by
    rw [← hg]
    rfl
  rw [hx, add_sub_cancel_left, ← Int.natCast_natAbs]
  exact_mod_cast Finset.le_sup (f := fun i : Track => (m.toAdd i).natAbs)
    (Finset.mem_univ (σ.val x.1))

end SelfWreathAutomata.FiveTracks

end

section

namespace SelfWreathAutomata

open Function Filter
open scoped Topology HomeomorphAction

variable {X P : Type} [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [Group P]

noncomputable def constantTailRangeEquiv (ρ : P →* Equiv.Perm X) (a b : X) :
    generated ρ a b ≃* (generatedConstantTail ρ a b).range :=
  MulEquiv.ofBijective (generatedConstantTail ρ a b).rangeRestrict
    ⟨fun _ _ h => generatedConstantTail_injective ρ a b
      (congrArg (fun g : (generatedConstantTail ρ a b).range => (g : ConstantTail a ≃ₜ ConstantTail a)) h),
      (generatedConstantTail ρ a b).rangeRestrict_surjective⟩

@[simp] theorem constantTailRangeEquiv_apply_val (ρ : P →* Equiv.Perm X) (a b : X)
    (g : generated ρ a b) :
    ((constantTailRangeEquiv ρ a b g : (generatedConstantTail ρ a b).range) :
      ConstantTail a ≃ₜ ConstantTail a) = generatedConstantTail ρ a b g := rfl

@[simp] theorem constantTailRangeEquiv_symm_action (ρ : P →* Equiv.Perm X) (a b : X)
    (g : (generatedConstantTail ρ a b).range) :
    generatedConstantTail ρ a b ((constantTailRangeEquiv ρ a b).symm g) = g.val := by
  rw [← constantTailRangeEquiv_apply_val, MulEquiv.apply_symm_apply]

private noncomputable def stableValue (ρ : P →* Equiv.Perm X) (a b : X)
    (f : generated ρ a b) (w : ConstantTail a) : (recursive ρ a b).range :=
  (eventually_section_recursive_range ρ a b f w).choose

private theorem stableValue_spec (ρ : P →* Equiv.Perm X) (a b : X)
    (f : generated ρ a b) (w : ConstantTail a) :
    ∀ᶠ n in atTop, IsSection f.val (wordPrefix w.val n) (stableValue ρ a b f w).val :=
  (eventually_section_recursive_range ρ a b f w).choose_spec

private noncomputable def stabilizerSectionHom (ρ : P →* Equiv.Perm X) (a b : X)
    (w : ConstantTail a) :
    MulAction.stabilizer (generatedConstantTail ρ a b).range w →* (recursive ρ a b).range := by
  let e := constantTailRangeEquiv ρ a b
  let π := e.symm.toMonoidHom.comp
    (MulAction.stabilizer (generatedConstantTail ρ a b).range w).subtype
  refine {
    toFun := fun k => stableValue ρ a b (π k) w
    map_one' := ?_
    map_mul' := ?_
  }
  · apply Subtype.ext
    apply eventually_section_unique (stableValue_spec ρ a b _ w)
    filter_upwards [] with n
    have he : π 1 = 1 := map_one π
    rw [he]
    exact IsSection.one _
  · intro k l
    apply Subtype.ext
    apply eventually_section_unique (stableValue_spec ρ a b _ w)
    have hlfix : generatedConstantTail ρ a b (π l) w = w := by
      change generatedConstantTail ρ a b (e.symm l.val) w = w
      rw [constantTailRangeEquiv_symm_action]
      exact l.property
    filter_upwards [stableValue_spec ρ a b (π k) w, stableValue_spec ρ a b (π l) w] with n hk hl
    have hprefix := wordPrefix_generatedConstantTail (π l) w n
    rw [hlfix] at hprefix
    rw [map_mul π]
    rw [hprefix] at hk
    exact hk.mul hl

private theorem section_trivial_at_larger_prefix
    {f : TreePerm X} {w : Boundary X} {n m : ℕ}
    (h : IsSection f (wordPrefix w n) 1) (hnm : n ≤ m) :
    IsSection f (wordPrefix w m) 1 := by
  have he : wordPrefix w m = wordPrefix w n ++ (wordPrefix w m).drop n := by
    rw [← take_prefix w hnm, List.take_append_drop]
  rw [he]
  exact h.append (IsSection.one _)

private theorem stabilizerSectionHom_ker (ρ : P →* Equiv.Perm X) (a b : X)
    (w : ConstantTail a) :
    GermGroupoid.germKernel (generatedConstantTail ρ a b).range w =
      (stabilizerSectionHom ρ a b w).ker := by
  ext k
  let f := (constantTailRangeEquiv ρ a b).symm k.val
  have hfix : generatedConstantTail ρ a b f w = w := by
    rw [show f = (constantTailRangeEquiv ρ a b).symm k.val from rfl,
      constantTailRangeEquiv_symm_action]
    exact k.property
  have hmap : ∀ z : ConstantTail a, generatedConstantTail ρ a b f z = k.val.val z := by
    intro z
    rw [show f = (constantTailRangeEquiv ρ a b).symm k.val from rfl,
      constantTailRangeEquiv_symm_action]
  have hs : (stabilizerSectionHom ρ a b w) k = stableValue ρ a b f w := rfl
  change (∀ᶠ z in 𝓝 w, k.val.val z = z) ↔ (stabilizerSectionHom ρ a b w) k = 1
  rw [hs]
  constructor
  · intro hk
    have hlocal : PreservesTailNear (Subtype.val : ConstantTail a → _) (generatedConstantTail ρ a b f) w := by
      refine ⟨0, hk.mono fun z hz _ _ => ?_⟩
      rw [hmap, hz]
    have hsec := (tailNear_iff_trivial_section f w
      (fun n => ⟨_, generatedSection_spec f (wordPrefix w.val n)⟩)).mp hlocal
    obtain ⟨d, hd⟩ := hsec
    apply Subtype.ext
    apply eventually_section_unique (stableValue_spec ρ a b f w)
    exact (eventually_ge_atTop d).mono fun n hn => section_trivial_at_larger_prefix hd hn
  · intro he
    have h := stableValue_spec ρ a b f w
    rw [he] at h
    obtain ⟨d, hd⟩ := h.exists
    exact (trivial_section_fixes_near_fixed_point hfix hd).mono fun z hz => (hmap z).symm.trans hz

/-- The germ stabilizers of this action are amenable when the alphabet group is. -/
theorem generatedConstantTail_germ_amenable (ρ : P →* Equiv.Perm X) (a b : X)
    (hP : Garrido.IsAmenable P) (w : ConstantTail a) :
    Garrido.IsAmenable (GermGroupoid.GermGroup (generatedConstantTail ρ a b).range w) := by
  let K := GermGroupoid.germKernel (generatedConstantTail ρ a b).range w
  let F := stabilizerSectionHom ρ a b w
  have he : K = F.ker := stabilizerSectionHom_ker ρ a b w
  have hD : Garrido.IsAmenable (recursive ρ a b).range :=
    Garrido.isAmenable_of_surjective (recursive ρ a b).rangeRestrict
      (recursive ρ a b).rangeRestrict_surjective hP
  exact Garrido.isAmenable_of_injective (QuotientGroup.lift K F he.le)
    ((QuotientGroup.injective_lift_iff K F he.le).mpr he) hD

end SelfWreathAutomata

end

section

namespace SelfWreathAutomata

open Set
open scoped HomeomorphAction

variable {X P : Type} [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [Group P]
variable {ρ : P →* Equiv.Perm X} {a b : X}

instance constantTailMulAction (ρ : P →* Equiv.Perm X) (a b : X) :
    MulAction (generated ρ a b) (ConstantTail a) where
  smul f w := generatedConstantTail ρ a b f w
  one_smul w := by
    change generatedConstantTail ρ a b 1 w = w
    rw [map_one]
    rfl
  mul_smul f g w := by
    change generatedConstantTail ρ a b (f * g) w =
      generatedConstantTail ρ a b f (generatedConstantTail ρ a b g w)
    rw [map_mul]
    rfl

def tailLevel (a : X) (n : ℕ) : Set (ConstantTail a) :=
  {w | ∀ i ≥ n, w.val i = a}

def projectLevel (n : ℕ) (w : ConstantTail a) : Word X n :=
  ⟨wordPrefix w.val n, prefix_length _ _⟩

def extendLevel (a : X) {n : ℕ} (u : Word X n) : ConstantTail a :=
  extendWord a u.val

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] in
theorem extendLevel_mem (n : ℕ) (u : Word X n) : extendLevel a u ∈ tailLevel a n := by
  intro i hi
  change u.val[i]?.getD a = a
  simp [List.getElem?_eq_none (u.property ▸ hi)]

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] in
@[simp] theorem project_extendLevel {n : ℕ} (u : Word X n) :
    projectLevel n (extendLevel a u) = u := by
  apply Subtype.ext
  have he := wordPrefix_extendWord a u.val
  rwa [u.property] at he

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] in
theorem extend_projectLevel (n : ℕ) {w : ConstantTail a} (hw : w ∈ tailLevel a n) :
    extendLevel a (projectLevel n w) = w := by
  apply Subtype.ext
  funext i
  change (wordPrefix w.val n)[i]?.getD a = w.val i
  by_cases hi : i < n
  · have hp : i < (wordPrefix w.val n).length := by simpa using hi
    simp [List.getElem?_eq_getElem hp]
  · have hp : (wordPrefix w.val n).length ≤ i := by simpa using Nat.le_of_not_gt hi
    simp [List.getElem?_eq_none hp, hw i (Nat.le_of_not_gt hi)]

@[simp] theorem projectLevel_smul (g : generated ρ a b) (n : ℕ) (w : ConstantTail a) :
    projectLevel n (g • w) = g • projectLevel n w := by
  apply Subtype.ext
  exact wordPrefix_generatedConstantTail g w n

/-- The distinguished word at which a directed generator can leave level n+1. -/
def sideWord (a b : X) (n : ℕ) : ConstantTail a :=
  extendWord a (List.replicate n a ++ [b])

omit [TopologicalSpace X] [DiscreteTopology X] in
private theorem directed_side_prefix (a b : X) (p : Equiv.Perm X) (n : ℕ) :
    directed a b p (List.replicate n a ++ [b]) = List.replicate n a ++ [b] := by
  induction n with
  | zero =>
    change directed a b p [b] = [b]
    rw [directed_as_pack, pack_cons]
    split_ifs <;> rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    conv_lhs => rw [directed_as_pack, pack_cons, if_pos rfl]
    rw [ih]

theorem rooted_level_invariant (p : P) (n : ℕ) (w : ConstantTail a) :
    rootedGenerator ρ a b p • w ∈ tailLevel a (n + 1) ↔ w ∈ tailLevel a (n + 1) := by
  have hPrefix : wordPrefix w.val 1 = [w.val 0] := by simp [wordPrefix, List.ofFn_succ]
  have hsec : IsSection (rootedGenerator ρ a b p).val (wordPrefix w.val 1) 1 := by
    rw [hPrefix]
    exact rooted_section_nonempty (ρ p) (w.val 0) []
  have h := hsec.tail_fixed (f := Subgroup.inclusion (generated_le_treeSubgroup ρ a b)
    (rootedGenerator ρ a b p))
  change skipLetters (rootedGenerator ρ a b p • w).val 1 = skipLetters w.val 1 at h
  have he (i : ℕ) (hi : n + 1 ≤ i) : (rootedGenerator ρ a b p • w).val i = w.val i := by
    have h1 : 1 ≤ i := by omega
    simpa only [skipLetters, Nat.add_sub_of_le h1] using congrFun h (i - 1)
  exact ⟨fun h i hi => (he i hi).symm.trans (h i hi), fun h i hi => (he i hi).trans (h i hi)⟩

theorem directed_leaving_level (p : P) (n : ℕ) (w : ConstantTail a)
    (hw : w ∈ tailLevel a (n + 1))
    (hout : directedGenerator ρ a b p • w ∉ tailLevel a (n + 1)) :
    w = sideWord a b n := by
  let g := directedGenerator ρ a b p
  let u := wordPrefix w.val (n + 1)
  have hs := directed_state_isSection a b (ρ p) u
  have hne : directedState a b (ρ p) u ≠ 1 := by
    intro hz
    have hs' : IsSection g.val (wordPrefix w.val (n + 1)) 1 := by
      rwa [hz] at hs
    have he := hs'.tail_fixed (f := Subgroup.inclusion (generated_le_treeSubgroup ρ a b) g)
    change skipLetters (g • w).val (n + 1) = skipLetters w.val (n + 1) at he
    apply hout
    intro i hi
    have hi' : (g • w).val i = w.val i := by
      simpa only [skipLetters, Nat.add_sub_of_le hi] using congrFun he (i - (n + 1))
    exact hi'.trans (hw i hi)
  have hew := extend_projectLevel (n + 1) hw
  rcases directed_state_support a b (ρ p) u hne with hs' | ⟨k, hk⟩
  · have hsp : w.val = fun _ => a := by
      funext i
      by_cases hi : i < n + 1
      · have hp : i < u.length := by simpa [u] using hi
        have he := List.getElem_of_eq hs' hp
        simpa only [u, prefix_get, List.getElem_replicate] using he
      · exact hw i (Nat.le_of_not_gt hi)
    apply (hout ?_).elim
    have h : (g • w).val = fun _ => a := by
      change boundaryMap ⟨g.val, _⟩ w.val = _
      rw [hsp]
      exact directed_fixes_spine a b (ρ p)
    exact fun i _ => congrFun h i
  · have hlen := congrArg List.length hk
    simp only [u, prefix_length, List.length_append, List.length_replicate, List.length_singleton] at hlen
    have he : k = n := by omega
    subst k
    change extendWord a u = w at hew
    rw [hk] at hew
    exact hew.symm

theorem directed_sideWord_prefix (p : P) (n : ℕ) :
    wordPrefix (directedGenerator ρ a b p • sideWord a b n).val (n + 1) =
      List.replicate n a ++ [b] := by
  change wordPrefix (generatedConstantTail ρ a b (directedGenerator ρ a b p)
    (sideWord a b n)).val (n + 1) = _
  rw [wordPrefix_generatedConstantTail]
  have hs : wordPrefix (sideWord a b n).val (n + 1) = List.replicate n a ++ [b] := by
    simpa only [sideWord, List.length_append, List.length_replicate, List.length_singleton] using
      wordPrefix_extendWord a (List.replicate n a ++ [b])
  rw [hs]
  exact directed_side_prefix a b (ρ p) n

end SelfWreathAutomata

end

section

namespace ThompsonAmenability
open scoped ENNReal

-- Definition adapted from dbenbenn's Apache-2.0 Formalpedia export.
section Extensive

variable (G X : Type*) [Group G] [MulAction G X]

/-- JMMS Definition 1.1, relative to a set `Y ⊆ X`: the action of `G` on `Y` is extensively
amenable when there is a `G`-invariant mean on the finite subsets of `Y` giving full weight to
the finite subsets that contain any given one. Means are finitely additive probability measures
on all subsets (of the set of finite subsets of `X`, concentrated on those inside `Y`). -/
def IsExtensivelyAmenableOn (Y : Set X) : Prop :=
  ∃ m : Set (Finset X) → ENNReal, Garrido.IsFinitelyAdditiveMeasure m ∧
    m {E | (E : Set X) ⊆ Y} = 1 ∧ m Set.univ = 1 ∧
    (∀ (g : G) (S : Set (Finset X)),
      m ((fun E => E.map (MulAction.toPerm g).toEmbedding) '' S) = m S) ∧
    ∀ E₀ : Finset X, (E₀ : Set X) ⊆ Y → m {E | E₀ ⊆ E} = 1

end Extensive

end ThompsonAmenability

end

section

-- Ozawa's product means and the variation estimate are adapted from dbenbenn's
-- Apache-2.0 Formalpedia solution https://prove2.me/submissions/59f71023-4c50-46ec-bbb8-5c2b8dddfc80.

namespace SelfWreathAutomata.Energy

open Classical Function Set Filter
open scoped ENNReal Topology

section Support

variable {H Y : Type*} [Group H] [MulAction H Y]

theorem support_smul_finite {f : Y → ℝ} (hf : (support f).Finite) (h : H) :
    (support fun y => f (h • y)).Finite := by
  have : (support fun y => f (h • y)) = (fun y => h • y) ⁻¹' support f := rfl
  rw [this]
  exact hf.preimage (fun a _ b _ hab => MulAction.injective h hab)

end Support

section Ozawa

open Classical Function

variable {Y : Type*}

/-- `ξ_b(E) = ∏_{x ∈ E} b x`. -/
noncomputable def xi (b : Y → ℝ) (E : Finset Y) : ℝ := ∏ x ∈ E, b x

/-- The normalising constant `Z_b = ∑_E ξ_b(E)^2`. -/
noncomputable def Zb (b : Y → ℝ) : ℝ := ∑' E : Finset Y, xi b E ^ 2

/-- The probability `p_b(S) = ∑_{E ∈ S} ξ_b(E)^2 / Z_b`. -/
noncomputable def pm (b : Y → ℝ) (S : Set (Finset Y)) : ℝ :=
  (∑' E, S.indicator (fun E => xi b E ^ 2) E) / Zb b

theorem xi_eq_zero {b : Y → ℝ} {W : Finset Y} (hW : ∀ y, b y ≠ 0 → y ∈ W) {E : Finset Y}
    (hE : E ∉ W.powerset) : xi b E = 0 := by
  rw [Finset.mem_powerset, Finset.not_subset] at hE
  obtain ⟨x, hx, hxW⟩ := hE
  exact Finset.prod_eq_zero hx (by by_contra h; exact hxW (hW x h))

theorem xi_nonneg {b : Y → ℝ} (hb : ∀ y, 0 ≤ b y) (E : Finset Y) : 0 ≤ xi b E :=
  Finset.prod_nonneg fun x _ => hb x

theorem sum_xi_mul (b b' : Y → ℝ) (W : Finset Y) :
    ∑ E ∈ W.powerset, xi b E * xi b' E = ∏ x ∈ W, (1 + b x * b' x) := by
  have := Finset.prod_add (fun x => b x * b' x) (fun _ => (1 : ℝ)) W
  simp only [Finset.prod_const_one, mul_one] at this
  rw [Finset.prod_congr rfl (fun x _ => add_comm 1 (b x * b' x)), this]
  refine Finset.sum_congr rfl fun E _ => ?_
  simp [xi, Finset.prod_mul_distrib]

variable {b : Y → ℝ} {W : Finset Y} (hW : ∀ y, b y ≠ 0 → y ∈ W)
include hW

theorem Zb_eq : Zb b = ∑ E ∈ W.powerset, xi b E ^ 2 :=
  tsum_eq_sum fun E hE => by rw [xi_eq_zero hW hE]; ring

theorem one_le_Zb : 1 ≤ Zb b := by
  rw [Zb_eq hW]
  have := Finset.single_le_sum (f := fun E => xi b E ^ 2) (fun E _ => sq_nonneg _)
    (Finset.empty_mem_powerset W)
  simpa [xi] using this

theorem summable_ind (S : Set (Finset Y)) :
    Summable fun E => S.indicator (fun E => xi b E ^ 2) E :=
  summable_of_ne_finset_zero (s := W.powerset) fun E hE => by
    simp [Set.indicator, xi_eq_zero hW hE]

theorem pm_union {S S' : Set (Finset Y)} (hd : Disjoint S S') :
    pm b (S ∪ S') = pm b S + pm b S' := by
  unfold pm
  rw [Set.indicator_union_of_disjoint hd, Summable.tsum_add (summable_ind hW S)
    (summable_ind hW S'), add_div]

theorem pm_univ : pm b Set.univ = 1 := by
  unfold pm
  simp only [Set.indicator_univ]
  show Zb b / Zb b = 1
  exact div_self (by linarith [one_le_Zb hW])

theorem pm_nonneg (S : Set (Finset Y)) : 0 ≤ pm b S :=
  div_nonneg (tsum_nonneg fun E => Set.indicator_nonneg (fun E _ => sq_nonneg _) E)
    (by linarith [one_le_Zb hW])

omit hW in
theorem pm_empty : pm b ∅ = 0 := by simp [pm]

theorem pm_le_one (S : Set (Finset Y)) : pm b S ≤ 1 := by
  have h := pm_union hW (disjoint_compl_right (a := S))
  rw [Set.union_compl_self, pm_univ hW] at h
  linarith [pm_nonneg hW Sᶜ]

theorem pm_mem {y₀ : Y} (hb₀ : b y₀ ≠ 0) :
    pm b {E | y₀ ∈ E} = (b y₀) ^ 2 / (1 + (b y₀) ^ 2) := by
  have hy₀W := hW y₀ hb₀
  set W' := W.erase y₀
  have hWW : W = insert y₀ W' := (Finset.insert_erase hy₀W).symm
  have hnot : y₀ ∉ W' := Finset.notMem_erase y₀ W
  have hins : ∀ E ∈ W'.powerset, xi b (insert y₀ E) = b y₀ * xi b E := by
    intro E hE
    have : y₀ ∉ E := fun h => hnot (Finset.mem_powerset.mp hE h)
    rw [xi, Finset.prod_insert this]
    rfl
  set Z' := ∑ E ∈ W'.powerset, xi b E ^ 2
  have hZ' : 0 < Z' := by
    have hle := Finset.single_le_sum (f := fun E => xi b E ^ 2) (fun E _ => sq_nonneg _)
      (Finset.empty_mem_powerset W')
    have h0 : xi b ∅ ^ 2 = 1 := by simp [xi]
    linarith
  have hA : Zb b = (1 + (b y₀)^2) * Z' := by
    have hsum : ∑ E ∈ W'.powerset, xi b (insert y₀ E) ^ 2 = (b y₀)^2 * Z' := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun E hE => by rw [hins E hE, mul_pow]
    rw [Zb_eq hW, hWW, Finset.sum_powerset_insert hnot, hsum]
    ring
  unfold pm
  rw [tsum_eq_sum (s := W.powerset) fun E hE => by simp [Set.indicator, xi_eq_zero hW hE], hWW,
    Finset.sum_powerset_insert hnot, hA]
  have h1 : ∑ E ∈ W'.powerset, {E : Finset Y | y₀ ∈ E}.indicator (fun E => xi b E ^ 2) E = 0 :=
    Finset.sum_eq_zero fun E hE => by
      have : y₀ ∉ E := fun h => hnot (Finset.mem_powerset.mp hE h)
      simp [Set.indicator, this]
  have h2 : ∑ E ∈ W'.powerset,
      {E : Finset Y | y₀ ∈ E}.indicator (fun E => xi b E ^ 2) (insert y₀ E) =
        (b y₀)^2 * Z' := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun E hE => ?_
    simp [Set.indicator, hins E hE, mul_pow]
  rw [h1, h2, zero_add, mul_div_mul_right _ _ hZ'.ne']

end Ozawa

section Trans

open Classical Function

variable {H Y : Type*} [Group H] [MulAction H Y]

/-- Translation of finite sets. -/
def tr (h : H) : Finset Y → Finset Y :=
  fun E => E.map (MulAction.toPerm h : Equiv.Perm Y).toEmbedding

theorem tr_injective (h : H) : Injective (tr (Y := Y) h) := Finset.map_injective _

theorem xi_tr (b : Y → ℝ) (h : H) (E : Finset Y) :
    xi b (tr h E) = xi (fun y => b (h • y)) E := by
  simp [xi, tr, Finset.prod_map]

theorem tsum_tr (h : H) (F : Finset Y → ℝ) : ∑' E, F (tr h E) = ∑' E, F E := by
  have := Equiv.tsum_eq (MulAction.toPerm h : Equiv.Perm Y).finsetCongr F
  simpa [Equiv.finsetCongr_apply, tr] using this

theorem Zb_smul (b : Y → ℝ) (h : H) : Zb (fun y => b (h • y)) = Zb b := by
  unfold Zb
  rw [← tsum_tr h (fun E => xi b E ^ 2)]
  exact tsum_congr fun E => by rw [xi_tr]

theorem pm_tr (b : Y → ℝ) (h : H) (S : Set (Finset Y)) :
    pm b (tr h '' S) = (∑' E, S.indicator (fun E => xi (fun y => b (h • y)) E ^ 2) E) / Zb b := by
  unfold pm
  congr 1
  rw [← tsum_tr h]
  refine tsum_congr fun E => ?_
  by_cases hE : E ∈ S
  · simp [Set.indicator, (tr_injective h).mem_set_image, hE, xi_tr]
  · simp [Set.indicator, (tr_injective h).mem_set_image, hE]

theorem pm_tr_sub_sq {b : Y → ℝ} (hb : ∀ y, 0 ≤ b y) (hfin : (support b).Finite) (h : H)
    (S : Set (Finset Y)) :
    (pm b (tr h '' S) - pm b S) ^ 2 ≤ 4 * ∑' y, (b (h • y) - b y) ^ 2 := by
  set b' : Y → ℝ := fun y => b (h • y) with hb'
  have hb'nn : ∀ y, 0 ≤ b' y := fun y => hb _
  have hfin' := hfin.union (support_smul_finite hfin h)
  set W := hfin'.toFinset
  have hW : ∀ y, b y ≠ 0 → y ∈ W := fun y hy => hfin'.mem_toFinset.mpr (Or.inl hy)
  have hW' : ∀ y, b' y ≠ 0 → y ∈ W := fun y hy => hfin'.mem_toFinset.mpr (Or.inr hy)
  set Z := Zb b
  have hZ1 : 1 ≤ Z := one_le_Zb hW
  have hZW : Z = ∑ E ∈ W.powerset, xi b E * xi b E := by
    show Zb b = _
    rw [Zb_eq hW]; simp only [sq]
  have hZW' : Z = ∑ E ∈ W.powerset, xi b' E * xi b' E := by
    rw [show Z = Zb b' from (Zb_smul b h).symm, Zb_eq hW']; simp only [sq]
  set I := ∑ E ∈ W.powerset, xi b' E * xi b E
  have hI : I = ∏ x ∈ W, (1 + b' x * b x) := sum_xi_mul _ _ _
  have hInn : 0 ≤ I := Finset.sum_nonneg fun E _ => mul_nonneg (xi_nonneg hb'nn E) (xi_nonneg hb E)
  set Δ := ∑' y, (b (h • y) - b y) ^ 2
  have hΔ : Δ = ∑ x ∈ W, (b' x - b x) ^ 2 := by
    refine tsum_eq_sum fun y hy => ?_
    have h1 : b y = 0 := by by_contra hn; exact hy (hW y hn)
    have h2 : b' y = 0 := by by_contra hn; exact hy (hW' y hn)
    simp only [hb'] at h2
    rw [h1, h2]; ring
  -- Z² ≤ I² exp Δ
  have hZsq : Z ^ 2 ≤ I ^ 2 * Real.exp Δ := by
    have e1 : Z ^ 2 = ∏ x ∈ W, ((1 + b x * b x) * (1 + b' x * b' x)) := by
      rw [Finset.prod_mul_distrib, ← sum_xi_mul, ← sum_xi_mul, ← hZW, ← hZW']; ring
    rw [e1, hI, hΔ, Real.exp_sum, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun x _ => mul_nonneg (by nlinarith [mul_self_nonneg (b x)])
      (by nlinarith [mul_self_nonneg (b' x)])) fun x _ => ?_
    have hd := Real.add_one_le_exp ((b' x - b x) ^ 2)
    have hst : 1 ≤ (1 + b' x * b x) ^ 2 := by nlinarith [mul_nonneg (hb'nn x) (hb x)]
    calc (1 + b x * b x) * (1 + b' x * b' x)
        = (1 + b' x * b x) ^ 2 + (b' x - b x) ^ 2 := by ring
      _ ≤ (1 + b' x * b x) ^ 2 * (1 + (b' x - b x) ^ 2) := by nlinarith [sq_nonneg (b' x - b x)]
      _ ≤ (1 + b' x * b x) ^ 2 * Real.exp ((b' x - b x) ^ 2) := by
          gcongr; linarith
  have hΔnn : 0 ≤ Δ := tsum_nonneg fun y => sq_nonneg _
  have hdiff : Z ^ 2 - I ^ 2 ≤ Z ^ 2 * Δ := by
    have h1 : Z ^ 2 * Real.exp (-Δ) ≤ I ^ 2 := by
      have := mul_le_mul_of_nonneg_right hZsq (Real.exp_pos (-Δ)).le
      rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at this
    have h2 := Real.add_one_le_exp (-Δ)
    nlinarith [sq_nonneg Z]
  -- the variation
  set D := ∑ E ∈ W.powerset, |xi b' E ^ 2 - xi b E ^ 2|
  have hD : D ^ 2 ≤ 4 * (Z ^ 2 - I ^ 2) := by
    have e : D = ∑ E ∈ W.powerset, |xi b' E - xi b E| * (xi b' E + xi b E) := by
      refine Finset.sum_congr rfl fun E _ => ?_
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (xi_nonneg hb'nn E) (xi_nonneg hb E)),
        mul_comm]
    rw [e]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
    have e1 : ∑ E ∈ W.powerset, |xi b' E - xi b E| ^ 2 = Z + Z - 2 * I := by
      have : ∀ E, |xi b' E - xi b E| ^ 2 =
          xi b' E * xi b' E + xi b E * xi b E - 2 * (xi b' E * xi b E) := fun E => by
        rw [sq_abs]; ring
      simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [← hZW, ← hZW']
    have e2 : ∑ E ∈ W.powerset, (xi b' E + xi b E) ^ 2 = Z + Z + 2 * I := by
      have : ∀ E, (xi b' E + xi b E) ^ 2 =
          xi b' E * xi b' E + xi b E * xi b E + 2 * (xi b' E * xi b E) := fun E => by ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [← hZW, ← hZW']
    rw [e1, e2]; ring
  have hnum : pm b (tr h '' S) - pm b S =
      (∑ E ∈ W.powerset, (S.indicator (fun E => xi b' E ^ 2) E -
        S.indicator (fun E => xi b E ^ 2) E)) / Z := by
    rw [pm_tr, pm, ← sub_div, Finset.sum_sub_distrib]
    congr 2
    · exact tsum_eq_sum fun E hE => by
        have := xi_eq_zero hW' hE
        simp only [hb'] at this
        simp [Set.indicator, this]
    · exact tsum_eq_sum fun E hE => by simp [Set.indicator, xi_eq_zero hW hE]
  have hle : |∑ E ∈ W.powerset, (S.indicator (fun E => xi b' E ^ 2) E -
      S.indicator (fun E => xi b E ^ 2) E)| ≤ D := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun E _ => ?_)
    by_cases hE : E ∈ S <;> simp [Set.indicator, hE]
  rw [hnum, div_pow, div_le_iff₀ (by positivity), ← sq_abs]
  have hDnn : 0 ≤ D := Finset.sum_nonneg fun E _ => abs_nonneg _
  calc |∑ E ∈ W.powerset, (S.indicator (fun E => xi b' E ^ 2) E -
        S.indicator (fun E => xi b E ^ 2) E)| ^ 2 ≤ D ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hle 2
    _ ≤ 4 * (Z ^ 2 - I ^ 2) := hD
    _ ≤ 4 * Δ * Z ^ 2 := by nlinarith

end Trans

/-! ## The invariant mean -/

section Mean

open Classical Function
open scoped ENNReal

variable {H Y : Type*} [Group H] [MulAction H Y]

theorem tr_one (E : Finset Y) : tr (1 : H) E = E := by
  ext x; simp [tr]

theorem tr_mul (g h : H) (E : Finset Y) : tr (g * h) E = tr g (tr h E) := by
  ext x; simp [tr, mul_smul]

/-- The squared Dirichlet difference for the action of one element. -/
noncomputable def changeEnergy (b : Y → ℝ) (h : H) : ℝ :=
  ∑' y, (b (h • y) - b y) ^ 2

/-- Finitely supported functions can have arbitrarily small change energy
while remaining equal to one on any prescribed finite set. -/
def HasCutoffs (H Y : Type*) [Group H] [MulAction H Y] : Prop :=
  ∀ (T : Finset H) (A : Finset Y) (ε : ℝ), 0 < ε →
    ∃ b : Y → ℝ, (support b).Finite ∧ (∀ y, 0 ≤ b y) ∧
      (∀ y ∈ A, b y = 1) ∧ ∀ h ∈ T, changeEnergy b h ≤ ε

private theorem has_scaled_cutoffs (hc : HasCutoffs H Y) (T : Finset H) (A : Finset Y) (n : ℕ) :
    ∃ b : Y → ℝ, (support b).Finite ∧ (∀ y, 0 ≤ b y) ∧
      (∀ y ∈ A, b y = (n : ℝ) + 1) ∧ ∀ h ∈ T, changeEnergy b h ≤ 1 / ((n : ℝ) + 1) := by
  let r : ℝ := (n : ℝ) + 1
  have hr : 0 < r := by positivity
  obtain ⟨b, hf, hn, ha, he⟩ := hc T A (1 / r ^ 3) (by positivity)
  refine ⟨fun y => r * b y, hf.subset ?_, fun y => mul_nonneg hr.le (hn y), ?_, ?_⟩
  · intro y hy
    contrapose! hy
    have hby : b y = 0 := notMem_support.mp hy
    simp [hby]
  · intro y hy
    simp [ha y hy, r]
  · intro h hh
    have heq : changeEnergy (fun y => r * b y) h = r ^ 2 * changeEnergy b h := by
      unfold changeEnergy
      simp only [← mul_sub, mul_pow, tsum_mul_left]
    rw [heq]
    calc r ^ 2 * changeEnergy b h ≤ r ^ 2 * (1 / r ^ 3) :=
          mul_le_mul_of_nonneg_left (he h hh) (sq_nonneg r)
      _ = 1 / r := by field_simp

theorem isExtensivelyAmenableOn_of_hasCutoffs (hc : HasCutoffs H Y) :
    ThompsonAmenability.IsExtensivelyAmenableOn H Y Set.univ := by
  classical
  let I := Finset H × Finset Y × ℕ
  have hex : ∀ i : I, ∃ b : Y → ℝ, (support b).Finite ∧ (∀ y, 0 ≤ b y) ∧
      (∀ y ∈ i.2.1, b y = (i.2.2 : ℝ) + 1) ∧
      ∀ h ∈ i.1, changeEnergy b h ≤ 1 / ((i.2.2 : ℝ) + 1) :=
    fun i => has_scaled_cutoffs hc i.1 i.2.1 i.2.2
  choose b hbfin hbnn hba hbe using hex
  have hW (i : I) (y : Y) (hy : b i y ≠ 0) : y ∈ (hbfin i).toFinset :=
    (hbfin i).mem_toFinset.mpr hy
  let U : Ultrafilter I := Ultrafilter.of atTop
  have hU : (U : Filter I) ≤ atTop := Ultrafilter.of_le _
  have hp (S : Set (Finset Y)) :
      ∃ L ∈ Icc (0 : ℝ) 1, Tendsto (fun i : I => pm (b i) S) U (𝓝 L) := by
    obtain ⟨L, hL, hle⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map fun i => pm (b i) S) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff]
      exact Filter.mem_map.mpr (Filter.univ_mem' fun i =>
        ⟨pm_nonneg (hW i) S, pm_le_one (hW i) S⟩))
    exact ⟨L, hL, by rw [Ultrafilter.coe_map] at hle; exact hle⟩
  choose L hL01 hL using hp
  have huniq : ∀ (S : Set (Finset Y)) (v : ℝ), (∀ i : I, pm (b i) S = v) → L S = v :=
    fun S v hv => tendsto_nhds_unique (hL S) (tendsto_const_nhds.congr fun i => (hv i).symm)
  have hsize : Tendsto (fun i : I => i.2.2) (U : Filter I) atTop := by
    apply Tendsto.mono_left _ hU
    rw [← prod_atTop_atTop_eq, ← prod_atTop_atTop_eq]
    exact tendsto_snd.comp tendsto_snd
  have hsmall : Tendsto (fun i : I => 1 / ((i.2.2 : ℝ) + 1)) (U : Filter I) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hsize
  have hinv (h : H) (S : Set (Finset Y)) : L (tr h '' S) = L S := by
    have hb : ∀ᶠ i : I in U, h ∈ i.1 := hU <| (eventually_ge_atTop
      (({h} : Finset H), (∅ : Finset Y), (0 : ℕ))).mono fun i hi =>
        hi.1 (Finset.mem_singleton_self h)
    have hl := le_of_tendsto_of_tendsto (((hL (tr h '' S)).sub (hL S)).pow 2)
        (tendsto_const_nhds.mul hsmall : Tendsto _ (U : Filter I) (𝓝 ((4 : ℝ) * 0))) <| hb.mono fun i hi =>
      (pm_tr_sub_sq (hbnn i) (hbfin i) h S).trans
        (mul_le_mul_of_nonneg_left (hbe i h hi) (by norm_num))
    nlinarith [sq_nonneg (L (tr h '' S) - L S)]
  have hsingle : ∀ y : Y, L {E | y ∈ E} = 1 := by
    intro y
    have hy : ∀ᶠ i : I in U, y ∈ i.2.1 := hU <| (eventually_ge_atTop
      ((∅ : Finset H), ({y} : Finset Y), (0 : ℕ))).mono fun i hi =>
        hi.2.1 (Finset.mem_singleton_self y)
    have hlow : Tendsto (fun i : I => 1 - 1 / ((i.2.2 : ℝ) + 1)) (U : Filter I) (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hsmall
    refine le_antisymm (hL01 _).2 (le_of_tendsto_of_tendsto hlow (hL _) ?_)
    filter_upwards [hy] with i hi
    let r : ℝ := (i.2.2 : ℝ) + 1
    have hr : 0 < r := by positivity
    rw [pm_mem (hW i) (by rw [hba i y hi]; positivity), hba i y hi]
    change 1 - 1 / r ≤ r ^ 2 / (1 + r ^ 2)
    rw [le_div_iff₀ (by positivity)]
    have haux : (1 - 1 / r) * (1 + r ^ 2) ≤ r ^ 2 := by
      have he : ((1 - 1 / r) * (1 + r ^ 2)) * r = (r - 1) * (1 + r ^ 2) := by field_simp
      rw [← mul_le_mul_iff_of_pos_right hr, he]
      nlinarith [sq_nonneg (r - 1)]
    exact haux
  let m : Set (Finset Y) → ℝ≥0∞ := fun S => ENNReal.ofReal (L S)
  have hm : Garrido.IsFinitelyAdditiveMeasure m := by
    refine ⟨?_, fun S S' hd => ?_⟩
    · simp only [m, huniq ∅ 0 fun _ => pm_empty, ENNReal.ofReal_zero]
    · show ENNReal.ofReal (L (S ∪ S')) = ENNReal.ofReal (L S) + ENNReal.ofReal (L S')
      rw [tendsto_nhds_unique (hL (S ∪ S')) (((hL S).add (hL S')).congr
        fun i => (pm_union (hW i) hd).symm), ENNReal.ofReal_add (hL01 S).1 (hL01 S').1]
  have hm1 : m univ = 1 := by
    simp only [m, huniq Set.univ 1 fun i => pm_univ (hW i), ENNReal.ofReal_one]
  have hmono {S S' : Set (Finset Y)} (h : S ⊆ S') : m S ≤ m S' := by
    have he : S' = S ∪ (S' \ S) := (Set.union_sdiff_cancel h).symm
    rw [he, hm.2 _ _ Set.disjoint_sdiff_right]
    exact le_self_add
  have hzero {S : Set (Finset Y)} (hs : m S = 1) : m Sᶜ = 0 := by
    have h := hm.2 S Sᶜ disjoint_compl_right
    rw [union_compl_self, hm1, hs] at h
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (h.symm.trans (add_zero 1).symm)
  have hone {S : Set (Finset Y)} (hs : m Sᶜ = 0) : m S = 1 := by
    have h := hm.2 S Sᶜ disjoint_compl_right
    rwa [union_compl_self, hm1, hs, add_zero, eq_comm] at h
  have hmeet {S S' : Set (Finset Y)} (hs : m S = 1) (hs' : m S' = 1) :
      m (S ∩ S') = 1 := by
    apply hone
    rw [Set.compl_inter]
    have hi := hm.2 Sᶜ (S'ᶜ \ Sᶜ) Set.disjoint_sdiff_right
    rw [Set.union_sdiff_self, hzero hs] at hi
    have hz := hmono (Set.sdiff_subset (s := S'ᶜ) (t := Sᶜ))
    rw [hzero hs'] at hz
    rw [le_zero_iff.mp hz, add_zero] at hi
    exact hi
  refine ⟨m, hm, by simpa only [Set.subset_univ, Set.ofPred_true], hm1, ?_, ?_⟩
  · intro h S
    change ENNReal.ofReal (L (tr h '' S)) = ENNReal.ofReal (L S)
    rw [hinv]
  · intro A _
    induction A using Finset.induction_on with
    | empty => simpa only [Finset.empty_subset, Set.ofPred_true] using hm1
    | insert y A _ ih =>
      have he : {E : Finset Y | insert y A ⊆ E} = {E | y ∈ E} ∩ {E | A ⊆ E} := by
        ext E
        exact Finset.insert_subset_iff
      rw [he]
      exact hmeet (by simp [m, hsingle y]) (ih (subset_univ _))

end Mean

end SelfWreathAutomata.Energy

end

section

namespace SelfWreathAutomata.Energy

open Function Set

variable {G X : Type*} [Group G] [MulAction G X]

theorem changeEnergy_nonneg (b : X → ℝ) (g : G) : 0 ≤ changeEnergy b g :=
  tsum_nonneg fun _ => sq_nonneg _

@[simp] theorem changeEnergy_one (b : X → ℝ) : changeEnergy b (1 : G) = 0 := by
  simp [changeEnergy]

theorem changeEnergy_inv (b : X → ℝ) (g : G) :
    changeEnergy b g⁻¹ = changeEnergy b g := by
  unfold changeEnergy
  rw [← Equiv.tsum_eq (MulAction.toPerm g)]
  refine tsum_congr fun x => ?_
  change (b (g⁻¹ • g • x) - b (g • x))^2 = (b (g • x) - b x)^2
  rw [inv_smul_smul]
  ring

theorem finiteSupport_sq_diff {b c : X → ℝ} (hb : (support b).Finite)
    (hc : (support c).Finite) : (support fun x => (b x - c x)^2).Finite := by
  apply (hb.union hc).subset
  intro x
  contrapose!
  simp only [mem_union, not_or]
  intro ⟨hx, hx'⟩
  simp [notMem_support.mp hx, notMem_support.mp hx']

theorem summable_sq_diff {b c : X → ℝ} (hb : (support b).Finite)
    (hc : (support c).Finite) : Summable (fun x => (b x - c x)^2) := by
  classical
  let h := finiteSupport_sq_diff hb hc
  exact summable_of_ne_finset_zero (s := h.toFinset)
    fun x hx => notMem_support.mp (fun hmem => hx (h.mem_toFinset.mpr hmem))

theorem changeEnergy_mul {b : X → ℝ} (hb : (support b).Finite) (g h : G) :
    changeEnergy b (g * h) ≤ 2 * (changeEnergy b g + changeEnergy b h) := by
  let d : X → ℝ := fun x => (b (g • h • x) - b (h • x))^2
  let e : X → ℝ := fun x => (b (h • x) - b x)^2
  have hd : Summable d :=
    summable_sq_diff (by simpa [mul_smul] using support_smul_finite hb (g * h))
      (support_smul_finite hb h)
  have he : Summable e := summable_sq_diff (support_smul_finite hb h) hb
  have hprod : Summable (fun x => (b ((g * h) • x) - b x)^2) :=
    summable_sq_diff (support_smul_finite hb (g * h)) hb
  have hsum : (∑' x, d x) = changeEnergy b g :=
    Equiv.tsum_eq (MulAction.toPerm h) (fun x : X => (b (g • x) - b x)^2)
  calc
    changeEnergy b (g * h) ≤ ∑' x, 2 * (d x + e x) := by
      apply hprod.tsum_le_tsum _ ((hd.add he).mul_left 2)
      intro x
      simp only [mul_smul, d, e]
      nlinarith [sq_nonneg (b (g • h • x) - 2 * b (h • x) + b x)]
    _ = 2 * (changeEnergy b g + changeEnergy b h) := by
      rw [tsum_mul_left, hd.tsum_add he, hsum]
      rfl

private theorem changeEnergy_bound_of_mem_closure {S : Set G} {g : G}
    (hg : g ∈ Subgroup.closure S) :
    ∃ (T : Finset G) (C : ℝ), (↑T : Set G) ⊆ S ∧ 0 < C ∧
      ∀ (b : X → ℝ), (support b).Finite → ∀ δ : ℝ, 0 ≤ δ →
        (∀ h ∈ T, changeEnergy b h ≤ δ) → changeEnergy b g ≤ C * δ := by
  classical
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    refine ⟨{g}, 1, by simpa, by norm_num, ?_⟩
    intro b hb δ hδ ht
    simpa only [one_mul] using ht g (Finset.mem_singleton_self _)
  | one =>
    refine ⟨∅, 1, by simp, by norm_num, ?_⟩
    intro b hb δ hδ ht
    simpa using hδ
  | inv g hg ih =>
    obtain ⟨T, C, ht, hc, ih⟩ := ih
    exact ⟨T, C, ht, hc, fun b hb δ hδ h => (changeEnergy_inv b g).le.trans (ih b hb δ hδ h)⟩
  | mul g h hg hh ihg ihh =>
    obtain ⟨Tg, Cg, htg, hcg, ig⟩ := ihg
    obtain ⟨Th, Ch, hth, hch, ih⟩ := ihh
    refine ⟨Tg ∪ Th, 2 * (Cg + Ch), ?_, by positivity, ?_⟩
    · rw [Finset.coe_union]
      exact Set.union_subset htg hth
    · intro b hb δ hδ ht
      have h₁ := ig b hb δ hδ fun t ht' => ht t (Finset.mem_union_left _ ht')
      have h₂ := ih b hb δ hδ fun t ht' => ht t (Finset.mem_union_right _ ht')
      exact (changeEnergy_mul hb g h).trans (by linarith)

theorem hasCutoffs_of_generators (S : Set G) (hgen : Subgroup.closure S = ⊤)
    (hc : ∀ (T : Finset G), (↑T : Set G) ⊆ S → ∀ (A : Finset X) (ε : ℝ), 0 < ε →
      ∃ b : X → ℝ, (support b).Finite ∧ (∀ x, 0 ≤ b x) ∧
        (∀ x ∈ A, b x = 1) ∧ ∀ h ∈ T, changeEnergy b h ≤ ε) :
    HasCutoffs G X := by
  classical
  intro T A ε hε
  have hbound (g : G) := changeEnergy_bound_of_mem_closure (G := G) (X := X)
    (g := g) (hgen ▸ Subgroup.mem_top g)
  choose V C hV hC hE using hbound
  let U := T.biUnion V
  let M := 1 + ∑ g ∈ T, C g
  have hM : 0 < M := by
    dsimp [M]
    have := Finset.sum_nonneg (s := T) (fun g _ => (hC g).le)
    linarith
  have hU : (↑U : Set G) ⊆ S := by
    intro h hh
    obtain ⟨g, _, hg⟩ := Finset.mem_biUnion.mp hh
    exact hV g hg
  obtain ⟨b, hb, hn, ha, he⟩ := hc U hU A (ε / M) (div_pos hε hM)
  refine ⟨b, hb, hn, ha, fun g hg => ?_⟩
  have hgm : C g ≤ M := (Finset.single_le_sum (fun h _ => (hC h).le) hg).trans (by
    dsimp [M]
    linarith)
  have he' := hE g b hb (ε / M) (div_nonneg hε.le hM.le)
    (fun h hh => he h (Finset.mem_biUnion.mpr ⟨g, hg, hh⟩))
  calc
    changeEnergy b g ≤ C g * (ε / M) := he'
    _ ≤ M * (ε / M) := mul_le_mul_of_nonneg_right hgm (div_nonneg hε.le hM.le)
    _ = ε := by field_simp

end SelfWreathAutomata.Energy

end

section

namespace SelfWreathAutomata.Energy

open Function Set

variable {G Y : Type*} [Group G] [MulAction G Y]

theorem summable_of_finiteSupport {Y : Type*} {f : Y → ℝ} (hf : (support f).Finite) :
    Summable f := by
  classical
  exact summable_of_ne_finset_zero (s := hf.toFinset) fun y hy =>
    notMem_support.mp (fun h => hy (hf.mem_toFinset.mpr h))

theorem finiteSupport_clip {f : Y → ℝ} (hf : (support f).Finite) :
    (support fun y => min 1 (f y)).Finite :=
  hf.subset fun y hy hz => hy (by simp [hz])

theorem changeEnergy_clip {f : Y → ℝ} (hf : (support f).Finite) (g : G) :
    changeEnergy (fun y => min 1 (f y)) g ≤ changeEnergy f g := by
  let b : Y → ℝ := fun y => min 1 (f y)
  have hb : (support b).Finite := finiteSupport_clip hf
  apply Summable.tsum_le_tsum _ (summable_sq_diff (support_smul_finite hb g) hb)
    (summable_sq_diff (support_smul_finite hf g) hf)
  intro y
  rw [← sq_abs (b (g • y) - b y), ← sq_abs (f (g • y) - f y)]
  apply pow_le_pow_left₀ (abs_nonneg _) _ 2
  have h := abs_min_sub_min_le_max 1 (f (g • y)) 1 (f y)
  simpa only [b, sub_self, abs_zero, max_eq_right (abs_nonneg (_ : ℝ))] using h

private theorem finiteSupport_mul_pair {X Y : Type*} {f : X → ℝ} {g : Y → ℝ}
    (hf : (support f).Finite) (hg : (support g).Finite) :
    (support fun z : X × Y => f z.1 * g z.2).Finite := by
  apply (hf.prod hg).subset
  intro z hz
  exact ⟨fun h => hz (by simp [h]), fun h => hz (by simp [h])⟩

variable {X P : Type} [DecidableEq X] [Group P]
variable {ρ : P →* Equiv.Perm X} {a b : X}

noncomputable def tensorWord {n : ℕ} (u : X → ℝ) (v : Word X n → ℝ) :
    Word X (n + 1) → ℝ :=
  fun w =>
    let x := (wordConsEquiv X n).symm w
    u x.1 * v x.2

omit [DecidableEq X] in
@[simp] theorem tensorWord_cons {n : ℕ} (u : X → ℝ) (v : Word X n → ℝ) (x : X) (w : Word X n) :
    tensorWord u v (wordCons x w) = u x * v w := by
  change u ((wordConsEquiv X n).symm ((wordConsEquiv X n) (x, w))).1 *
    v ((wordConsEquiv X n).symm ((wordConsEquiv X n) (x, w))).2 = _
  rw [Equiv.symm_apply_apply]

omit [DecidableEq X] in
theorem finiteSupport_tensorWord {n : ℕ} {u : X → ℝ} {v : Word X n → ℝ}
    (hu : (support u).Finite) (hv : (support v).Finite) : (support (tensorWord u v)).Finite :=
  (finiteSupport_mul_pair hu hv).preimage_embedding (wordConsEquiv X n).symm.toEmbedding

theorem changeEnergy_root_tensor {n : ℕ} (p : P) (u : X → ℝ) (v : Word X n → ℝ)
    (hu : (support u).Finite) (hv : (support v).Finite) :
    changeEnergy (tensorWord u v) (rootedGenerator ρ a b p) =
      (∑' x, (u (ρ p x) - u x)^2) * ∑' w, (v w)^2 := by
  let f := fun x : X => (u (ρ p x) - u x)^2
  let g := fun w : Word X n => (v w)^2
  have hf : (support f).Finite := finiteSupport_sq_diff (hu.preimage_embedding (ρ p).toEmbedding) hu
  have hg : (support g).Finite := hv.subset fun w hw hz => hw (by simp [g, hz])
  rw [changeEnergy, ← (wordConsEquiv X n).tsum_eq]
  rw [(summable_of_finiteSupport hf).tsum_mul_tsum (summable_of_finiteSupport hg)
    (summable_of_finiteSupport (finiteSupport_mul_pair hf hg))]
  refine tsum_congr fun z => ?_
  change (tensorWord u v (rootedGenerator ρ a b p • wordCons z.1 z.2) -
    tensorWord u v (wordCons z.1 z.2))^2 = f z.1 * g z.2
  rw [rooted_wordCons, tensorWord_cons, tensorWord_cons]
  dsimp [f, g]
  ring

theorem changeEnergy_directed_tensor {n : ℕ} (hab : a ≠ b) (p : P)
    (u : X → ℝ) (v : Word X n → ℝ) (hu : (support u).Finite) (hv : (support v).Finite) :
    changeEnergy (tensorWord u v) (directedGenerator ρ a b p) =
      (u a)^2 * changeEnergy v (directedGenerator ρ a b p) +
        (u b)^2 * changeEnergy v (rootedGenerator ρ a b p) := by
  classical
  let B := tensorWord u v
  let d := directedGenerator ρ a b p
  let r := rootedGenerator ρ a b p
  let F := fun z : X × Word X n => (B (d • wordCons z.1 z.2) - B (wordCons z.1 z.2))^2
  have hb : (support B).Finite := finiteSupport_tensorWord hu hv
  have hF : Summable F := by
    change Summable ((fun w => (B (d • w) - B w)^2) ∘ (wordConsEquiv X n))
    exact (wordConsEquiv X n).summable_iff.mpr (summable_sq_diff (support_smul_finite hb d) hb)
  have hrow : ∀ x : X, Summable (fun w : Word X n => F (x, w)) :=
    fun _ => hF.comp_injective (fun _ _ h => congrArg Prod.snd h)
  rw [changeEnergy, ← (wordConsEquiv X n).tsum_eq]
  change (∑' z, F z) = _
  rw [hF.tsum_prod' hrow]
  rw [tsum_eq_sum (s := {a, b}) (fun x hx => ?_)]
  · rw [Finset.sum_pair hab]
    have ha (w : Word X n) : F (a, w) = (u a)^2 * (v (d • w) - v w)^2 := by
      dsimp only [F, d, B]
      rw [directed_wordCons, if_pos rfl, tensorWord_cons, tensorWord_cons]
      ring
    have hb' (w : Word X n) : F (b, w) = (u b)^2 * (v (r • w) - v w)^2 := by
      dsimp only [F, d, B, r]
      rw [directed_wordCons, if_neg hab.symm, if_pos rfl, tensorWord_cons, tensorWord_cons]
      ring
    simp only [ha, hb', tsum_mul_left, changeEnergy, d, r]
  · have hxa : x ≠ a := fun h => hx (by simp [h])
    have hxb : x ≠ b := fun h => hx (by simp [h])
    have he (w : Word X n) : F (x, w) = 0 := by
      dsimp only [F, d]
      rw [directed_wordCons, if_neg hxa, if_neg hxb, sub_self, zero_pow (by decide)]
    simp only [he, tsum_zero]

end SelfWreathAutomata.Energy

end

section

namespace SelfWreathAutomata

open Function

variable {X P : Type} [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [Group P]
variable {ρ : P →* Equiv.Perm X} {a b : X}

theorem rootedGenerator_inv (p : P) :
    rootedGenerator ρ a b p⁻¹ = (rootedGenerator ρ a b p)⁻¹ := by
  apply Subtype.ext
  exact map_inv (rooted ρ) p

theorem directedGenerator_inv (p : P) :
    directedGenerator ρ a b p⁻¹ = (directedGenerator ρ a b p)⁻¹ := by
  apply Subtype.ext
  exact map_inv (recursive ρ a b) p

noncomputable def tailIndicator (a : X) (n : ℕ) (w : ConstantTail a) : ℝ := by
  classical
  exact if w ∈ tailLevel a n then 1 else 0

noncomputable def levelChange (n : ℕ) (g : generated ρ a b) (w : ConstantTail a) : ℝ :=
  tailIndicator a (n + 1) (g • w) - tailIndicator a (n + 1) w

theorem levelChange_eq_zero_of_iff (n : ℕ) (g : generated ρ a b) (w : ConstantTail a)
    (h : g • w ∈ tailLevel a (n + 1) ↔ w ∈ tailLevel a (n + 1)) :
    levelChange n g w = 0 := by
  classical
  simp [levelChange, tailIndicator, h]

theorem levelChange_rooted (n : ℕ) (p : P) :
    levelChange n (rootedGenerator ρ a b p) = 0 := by
  funext w
  exact levelChange_eq_zero_of_iff _ _ _ (rooted_level_invariant p n w)

theorem levelChange_directed_cases (n : ℕ) (p : P) (w : ConstantTail a)
    (hw : levelChange n (directedGenerator ρ a b p) w ≠ 0) :
    w = sideWord a b n ∨ w = (directedGenerator ρ a b p)⁻¹ • sideWord a b n := by
  classical
  let g := directedGenerator ρ a b p
  by_cases hwₙ : w ∈ tailLevel a (n + 1)
  · left
    apply directed_leaving_level p n w hwₙ
    intro h
    apply hw
    exact levelChange_eq_zero_of_iff _ _ _ (iff_of_true h hwₙ)
  · right
    have hgₙ : g • w ∈ tailLevel a (n + 1) := by
      by_contra h
      exact hw (levelChange_eq_zero_of_iff _ _ _ (iff_of_false h hwₙ))
    have h' : directedGenerator ρ a b p⁻¹ • (g • w) ∉ tailLevel a (n + 1) := by
      rw [directedGenerator_inv, show directedGenerator ρ a b p = g from rfl, inv_smul_smul]
      exact hwₙ
    have he := directed_leaving_level p⁻¹ n (g • w) hgₙ h'
    rw [← he, inv_smul_smul]

theorem levelChange_directed_finite (n : ℕ) (p : P) :
    (support (levelChange n (directedGenerator ρ a b p))).Finite := by
  apply ((Set.finite_singleton ((directedGenerator ρ a b p)⁻¹ • sideWord a b n)).insert
    (sideWord a b n)).subset
  exact fun w hw => levelChange_directed_cases n p w hw

theorem levelChange_sq_le (n : ℕ) (g : generated ρ a b) (w : ConstantTail a) :
    (levelChange n g w)^2 ≤ 1 := by
  classical
  unfold levelChange tailIndicator
  split_ifs <;> norm_num

theorem levelChange_directed_energy (n : ℕ) (p : P) :
    (∑' w, (levelChange n (directedGenerator ρ a b p) w)^2) ≤ 2 := by
  classical
  let F : Finset (ConstantTail a) :=
    {sideWord a b n, (directedGenerator ρ a b p)⁻¹ • sideWord a b n}
  rw [tsum_eq_sum (s := F)]
  · calc
      _ ≤ ∑ _ ∈ F, (1 : ℝ) := Finset.sum_le_sum fun w _ => levelChange_sq_le n _ w
      _ = F.card := by simp
      _ ≤ 2 := by exact_mod_cast Finset.card_insert_le _ _
  · intro w hw
    have hz : levelChange n (directedGenerator ρ a b p) w = 0 := by
      by_contra he
      rcases levelChange_directed_cases n p w he with h | h <;> exact hw (by simp [F, h])
    simp [hz]

private theorem levelChange_directed_prefix (n : ℕ) (p : P) (w : ConstantTail a)
    (hw : levelChange n (directedGenerator ρ a b p) w ≠ 0) :
    wordPrefix w.val (n + 1) = List.replicate n a ++ [b] := by
  rcases levelChange_directed_cases n p w hw with h | h
  · rw [h]
    simpa only [sideWord, List.length_append, List.length_replicate, List.length_singleton] using
      wordPrefix_extendWord a (List.replicate n a ++ [b])
  · rw [h, ← directedGenerator_inv]
    exact directed_sideWord_prefix p⁻¹ n

theorem levelChange_directed_disjoint (hab : a ≠ b) (p : P) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (support (levelChange i (directedGenerator ρ a b p)))
      (support (levelChange j (directedGenerator ρ a b p))) := by
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)).symm
  rw [Set.disjoint_left]
  intro w hi hj
  have hi' := levelChange_directed_prefix i p w hi
  have hj' := levelChange_directed_prefix j p w hj
  have hm : i + 1 ≤ j := by omega
  have hk := take_prefix w.val (n := i + 1) (m := j + 1) (by omega)
  rw [hi', hj', List.take_append_of_le_length (by simpa using hm),
    List.take_replicate, Nat.min_eq_left hm] at hk
  have hget : i < (List.replicate (i + 1) a).length := by simp
  have hh := List.getElem_of_eq hk hget
  have hi₀ : (List.replicate i a).length ≤ i := by simp
  simp only [List.getElem_replicate, List.getElem_append_right hi₀, List.length_replicate,
    Nat.sub_self, List.getElem_cons_zero] at hh
  exact hab hh

end SelfWreathAutomata

end

section

namespace SelfWreathAutomata.Energy

open Function

private noncomputable def ramp (plateau width z : ℝ) : ℝ :=
  max 0 (min 1 (1 - (|z| - plateau) / width))

private theorem ramp_eq_one {plateau width z : ℝ} (hwidth : 0 < width)
    (hz : |z| ≤ plateau) : ramp plateau width z = 1 := by
  have hq : (|z| - plateau) / width ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) hwidth.le
  simp [ramp, min_eq_left (by linarith : 1 ≤ 1 - (|z| - plateau) / width)]

private theorem ramp_eq_zero {plateau width z : ℝ} (hwidth : 0 < width)
    (hz : plateau + width ≤ |z|) : ramp plateau width z = 0 := by
  have hq : 1 ≤ (|z| - plateau) / width := by
    rw [le_div_iff₀ hwidth, one_mul]
    linarith
  have hn : 1 - (|z| - plateau) / width ≤ 0 := by linarith
  exact max_eq_left ((min_le_right _ _).trans hn)

private theorem ramp_difference (plateau : ℝ) {width : ℝ} (hwidth : 0 < width) (z z' : ℝ) :
    |ramp plateau width z - ramp plateau width z'| ≤ |z - z'| / width := by
  have h₀ := abs_max_sub_max_le_max 0 (min 1 (1 - (|z| - plateau) / width))
    0 (min 1 (1 - (|z'| - plateau) / width))
  have h₁ := abs_min_sub_min_le_max 1 (1 - (|z| - plateau) / width)
    1 (1 - (|z'| - plateau) / width)
  simp only [sub_self, abs_zero, max_eq_right (abs_nonneg (_ : ℝ))] at h₀ h₁
  have h₂ : (1 - (|z| - plateau) / width) - (1 - (|z'| - plateau) / width) =
      (|z'| - |z|) / width := by ring
  exact h₀.trans (h₁.trans (by
    rw [h₂, abs_div, abs_of_pos hwidth, abs_sub_comm |z'| |z|]
    exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub z z') hwidth.le))

theorem strip_hasCutoffs {H K : Type*} [Group H] [Fintype K] [MulAction H (K × ℤ)]
    (hdisplacement : ∀ g : H, ∃ B : ℕ, ∀ x : K × ℤ, |(g • x).2 - x.2| ≤ (B : ℤ)) :
    HasCutoffs H (K × ℤ) := by
  classical
  intro T A ε hε
  choose D hD using hdisplacement
  let B := T.sup D
  let P := A.sup fun x => x.2.natAbs
  let C : ℝ := 5 * Fintype.card K
  obtain ⟨N, hN⟩ := exists_nat_gt (C * (B : ℝ)^2 / ε + (P : ℝ) + B + 1)
  have hCN : 0 ≤ C * (B : ℝ)^2 / ε := by positivity
  have hN₀ : 0 < (N : ℝ) := by linarith
  let M : ℤ := (P : ℤ) + (B : ℤ) + (N : ℤ)
  let W : Finset (K × ℤ) := Finset.univ ×ˢ Finset.Icc (-M) M
  let b : K × ℤ → ℝ := fun x => ramp P N x.2
  have hW (x : K × ℤ) (hx : x ∉ W) : (M : ℝ) < |(x.2 : ℝ)| := by
    have h : ¬ (-M ≤ x.2 ∧ x.2 ≤ M) := by
      simpa [W] using hx
    exact_mod_cast (not_le.mp (fun hm => h (abs_le.mp hm)) : M < |x.2|)
  have hbzero (x : K × ℤ) (hx : x ∉ W) : b x = 0 := by
    apply ramp_eq_zero hN₀
    have ht := hW x hx
    push_cast [M] at ht
    linarith
  refine ⟨b, W.finite_toSet.subset ?_, fun x => le_max_left _ _, ?_, ?_⟩
  · intro x hx
    by_contra hnot
    exact hx (hbzero x hnot)
  · intro x hx
    apply ramp_eq_one hN₀
    have h := Finset.le_sup (f := fun y : K × ℤ => y.2.natAbs) hx
    have h' : |x.2| ≤ (P : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast h
    exact_mod_cast h'
  · intro g hg
    have hB (x : K × ℤ) : |((g • x).2 : ℝ) - (x.2 : ℝ)| ≤ B := by
      have hz : |(g • x).2 - x.2| ≤ (B : ℤ) :=
        (hD g x).trans (by exact_mod_cast Finset.le_sup (f := D) hg)
      exact_mod_cast hz
    have hgzero (x : K × ℤ) (hx : x ∉ W) : b (g • x) = 0 := by
      apply ramp_eq_zero hN₀
      have ht := hW x hx
      push_cast [M] at ht
      have hu := abs_abs_sub_abs_le_abs_sub ((x.2 : ℤ) : ℝ) (((g • x).2 : ℤ) : ℝ)
      rw [abs_sub_comm (x.2 : ℝ) ((g • x).2 : ℝ)] at hu
      linarith [(le_abs_self (|(x.2 : ℝ)| - |((g • x).2 : ℝ)|)).trans (hu.trans (hB x))]
    have hdiff (x : K × ℤ) : |b (g • x) - b x| ≤ (B : ℝ) / N :=
      (ramp_difference P hN₀ _ _).trans (div_le_div_of_nonneg_right (hB x) hN₀.le)
    have hcard : (W.card : ℝ) ≤ C * N := by
      have hm : (0 : ℤ) ≤ M := by dsimp [M]; positivity
      have hcard₀ := Int.card_Icc_of_le (a := -M) (b := M) (by omega)
      have hcard₁ : ((Finset.Icc (-M) M).card : ℝ) = 2 * (M : ℝ) + 1 := by
        exact_mod_cast (show (((Finset.Icc (-M) M).card : ℕ) : ℤ) = 2 * M + 1 by omega)
      simp only [W, Finset.card_product, Finset.card_univ, Nat.cast_mul, hcard₁, C]
      rw [mul_comm (5 : ℝ), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      push_cast [M]
      linarith
    unfold changeEnergy
    rw [tsum_eq_sum (s := W) fun x hx => by rw [hgzero x hx, hbzero x hx, sub_self, zero_pow (by decide)]]
    calc
      ∑ x ∈ W, (b (g • x) - b x) ^ 2 ≤ ∑ _ ∈ W, ((B : ℝ) / N) ^ 2 := by
        apply Finset.sum_le_sum
        intro x _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hdiff x) 2
      _ ≤ (C * N) * ((B : ℝ) / N)^2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = C * B^2 / N := by field_simp
      _ ≤ ε := by
        rw [div_le_iff₀ hN₀, mul_comm ε]
        exact (div_le_iff₀ hε).mp (show C * (B : ℝ)^2 / ε ≤ N by linarith)

end SelfWreathAutomata.Energy

namespace SelfWreathAutomata.FiveTracks

theorem alphabet_hasCutoffs : Energy.HasCutoffs AlphabetGroup Alphabet :=
  Energy.strip_hasCutoffs alphabet_bounded_displacement

end SelfWreathAutomata.FiveTracks

end

section

namespace SelfWreathAutomata.Energy

open Function

variable {X P : Type} [DecidableEq X] [Group P]
variable (ρ : P →* Equiv.Perm X) (a b : X)
variable (Y : Type) [MulAction (generated ρ a b) Y]

/-- Unit cutoffs with small change under both copies of the alphabet group. -/
def HasGeneratorCutoffs : Prop :=
  ∀ (T : Finset P) (A : Finset Y) (ε : ℝ), 0 < ε →
    ∃ c : Y → ℝ, (support c).Finite ∧ (∀ y, 0 ≤ c y ∧ c y ≤ 1) ∧
      (∀ y ∈ A, c y = 1) ∧ ∀ p ∈ T,
        changeEnergy c (rootedGenerator ρ a b p) ≤ ε ∧
        changeEnergy c (directedGenerator ρ a b p) ≤ ε

theorem hasCutoffs_of_generatorCutoffs (H : HasGeneratorCutoffs ρ a b Y) :
    HasCutoffs (generated ρ a b) Y := by
  classical
  apply hasCutoffs_of_generators (generatorSet ρ a b) (closure_generatorSet ρ a b)
  intro T hT A ε hε
  have h (g : T) : ∃ p : P, g.val = rootedGenerator ρ a b p ∨ g.val = directedGenerator ρ a b p := by
    rcases hT (show g.val ∈ T from g.property) with ⟨p, hp⟩ | ⟨p, hp⟩
    · exact ⟨p, Or.inl hp.symm⟩
    · exact ⟨p, Or.inr hp.symm⟩
  choose p hp using h
  obtain ⟨c, hc, h01, hA, hE⟩ := H (Finset.univ.image p) A ε hε
  refine ⟨c, hc, fun y => (h01 y).1, hA, fun g hg => ?_⟩
  let k : T := ⟨g, hg⟩
  have hpk := hE (p k) (Finset.mem_image_of_mem p (Finset.mem_univ k))
  rcases hp k with he | he
  · rw [show g = rootedGenerator ρ a b (p k) from he]
    exact hpk.1
  · rw [show g = directedGenerator ρ a b (p k) from he]
    exact hpk.2

variable {ρ a b}

/-- If the alphabet action has unit cutoffs, the action at every finite level does too. -/
theorem word_hasGeneratorCutoffs (hab : a ≠ b)
    (hx : ∀ (T : Finset P) (A : Finset X) (ε : ℝ), 0 < ε →
      ∃ u : X → ℝ, (support u).Finite ∧ (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧
        (∀ x ∈ A, u x = 1) ∧ ∀ p ∈ T, (∑' x, (u (ρ p x) - u x)^2) ≤ ε)
    (n : ℕ) : HasGeneratorCutoffs ρ a b (Word X n) := by
  classical
  induction n with
  | zero =>
    intro T A ε hε
    have : Subsingleton (Word X 0) := by
      constructor
      intro u v
      apply Subtype.ext
      have hu := List.length_eq_zero_iff.mp u.property
      have hv := List.length_eq_zero_iff.mp v.property
      exact hu.trans hv.symm
    refine ⟨fun _ => 1, Set.toFinite _, by simp, by simp, fun _ _ => ?_⟩
    simpa [changeEnergy] using hε.le
  | succ n ih =>
    intro T A ε hε
    let blocks := A.image (wordConsEquiv X n).symm
    obtain ⟨v, hv, hv01, hvA, hvE⟩ := ih T (blocks.image Prod.snd) (ε / 2) (by positivity)
    let M := ∑' w, (v w)^2
    have hM : 0 ≤ M := tsum_nonneg fun _ => sq_nonneg _
    have hM' : 0 < M + 1 := by linarith
    obtain ⟨u, hu, hu01, huA, huE⟩ := hx T (blocks.image Prod.fst) (ε / (M + 1)) (div_pos hε hM')
    refine ⟨tensorWord u v, finiteSupport_tensorWord hu hv, ?_, ?_, ?_⟩
    · intro w
      obtain ⟨⟨x, t⟩, rfl⟩ := (wordConsEquiv X n).surjective w
      change 0 ≤ tensorWord u v (wordCons x t) ∧ _ 
      rw [tensorWord_cons]
      exact ⟨mul_nonneg (hu01 x).1 (hv01 t).1, mul_le_one₀ (hu01 x).2 (hv01 t).1 (hv01 t).2⟩
    · intro w hw
      obtain ⟨⟨x, t⟩, rfl⟩ := (wordConsEquiv X n).surjective w
      have hp : (x, t) ∈ blocks := by
        have he := Finset.mem_image_of_mem (wordConsEquiv X n).symm hw
        rwa [Equiv.symm_apply_apply] at he
      change tensorWord u v (wordCons x t) = 1
      rw [tensorWord_cons, huA x (Finset.mem_image_of_mem _ hp), hvA t (Finset.mem_image_of_mem _ hp), mul_one]
    · intro p hp
      constructor
      · rw [changeEnergy_root_tensor p u v hu hv]
        exact (mul_le_mul_of_nonneg_right (huE p hp) hM).trans (by
          calc (ε / (M + 1)) * M ≤ (ε / (M + 1)) * (M + 1) :=
                 mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le hM'.le)
             _ = ε := div_mul_cancel₀ ε hM'.ne')
      · rw [changeEnergy_directed_tensor hab p u v hu hv]
        have hUa : (u a)^2 ≤ 1 := by nlinarith [(hu01 a).1, (hu01 a).2]
        have hUb : (u b)^2 ≤ 1 := by nlinarith [(hu01 b).1, (hu01 b).2]
        have ha := mul_le_mul_of_nonneg_right hUa (changeEnergy_nonneg v (directedGenerator ρ a b p))
        have hb := mul_le_mul_of_nonneg_right hUb (changeEnergy_nonneg v (rootedGenerator ρ a b p))
        linarith [(hvE p hp).1, (hvE p hp).2]

end SelfWreathAutomata.Energy

namespace SelfWreathAutomata.FiveTracks

theorem alphabet_word_hasGeneratorCutoffs (n : ℕ) :
    Energy.HasGeneratorCutoffs AlphabetGroup.subtype ((0 : Track), (0 : ℤ)) (1, 0)
      (Word Alphabet n) := by
  apply Energy.word_hasGeneratorCutoffs (by decide)
  intro T A ε hε
  obtain ⟨u, hu, hu0, huA, huE⟩ := alphabet_hasCutoffs T A ε hε
  refine ⟨fun x => min 1 (u x), Energy.finiteSupport_clip hu, ?_, ?_, ?_⟩
  · intro x
    exact ⟨le_min (by norm_num) (hu0 x), min_le_left _ _⟩
  · intro x hx
    simp [huA x hx]
  · intro p hp
    exact (Energy.changeEnergy_clip hu p).trans (huE p hp)

end SelfWreathAutomata.FiveTracks

end

section

namespace SelfWreathAutomata.Energy

open Set Function

variable {X P : Type} [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [Group P]
variable {ρ : P →* Equiv.Perm X} {a b : X}

noncomputable def extendLevelFunction (n : ℕ) (c : Word X n → ℝ) (w : ConstantTail a) : ℝ := by
  classical
  exact if w ∈ tailLevel a n then c (projectLevel n w) else 0

private def levelEquiv (a : X) (n : ℕ) : Word X n ≃ tailLevel a n where
  toFun u := ⟨extendLevel a u, extendLevel_mem n u⟩
  invFun w := projectLevel n w.val
  left_inv := project_extendLevel
  right_inv w := Subtype.ext (extend_projectLevel n w.property)

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] in
theorem finiteSupport_extendLevelFunction {n : ℕ} {c : Word X n → ℝ}
    (hc : (support c).Finite) : (support (extendLevelFunction (a := a) n c)).Finite := by
  classical
  apply (hc.image (extendLevel a)).subset
  intro w hw
  have hmem : w ∈ tailLevel a n := by
    by_contra h
    exact hw (by simp [extendLevelFunction, h])
  refine ⟨projectLevel n w, ?_, extend_projectLevel n hmem⟩
  intro hz
  exact hw (by simp [extendLevelFunction, hmem, hz])

theorem tsum_extendLevelFunction (n : ℕ) (c : Word X n → ℝ) :
    (∑' w : ConstantTail a, extendLevelFunction n c w) = ∑' u, c u := by
  let C : ConstantTail a → ℝ := fun w => c (projectLevel n w)
  have he := tsum_subtype (tailLevel a n) C
  calc
    _ = ∑' w : tailLevel a n, C w.val := he.symm
    _ = ∑' u, C ((levelEquiv a n) u).val := ((levelEquiv a n).tsum_eq _).symm
    _ = ∑' u, c u := by
      apply tsum_congr
      intro u
      change c (projectLevel n (extendLevel a u)) = c u
      rw [project_extendLevel]

noncomputable def levelError (n : ℕ) (g : generated ρ a b) (c : Word X (n + 1) → ℝ)
    (w : ConstantTail a) : ℝ :=
  (extendLevelFunction (n + 1) c (g • w) - extendLevelFunction (n + 1) c w) - levelChange n g w

private theorem levelError_sq_le (n : ℕ) (g : generated ρ a b) (c : Word X (n + 1) → ℝ)
    (hcross : ∀ w : ConstantTail a, levelChange n g w ≠ 0 →
      (w ∈ tailLevel a (n + 1) → c (projectLevel (n + 1) w) = 1) ∧
      (g • w ∈ tailLevel a (n + 1) → c (projectLevel (n + 1) (g • w)) = 1))
    (w : ConstantTail a) :
    (levelError n g c w)^2 ≤
      extendLevelFunction (n + 1) (fun u => (c (g • u) - c u)^2) w := by
  classical
  by_cases hw : w ∈ tailLevel a (n + 1) <;> by_cases hg : g • w ∈ tailLevel a (n + 1)
  · simp [levelError, levelChange, tailIndicator, extendLevelFunction, hw, hg]
  · have hne : levelChange n g w ≠ 0 := by
      simp [levelChange, tailIndicator, hg, hw]
    have hf := (hcross w hne).1 hw
    simp [levelError, levelChange, tailIndicator, extendLevelFunction, hw, hg, hf, sq_nonneg]
  · have hne : levelChange n g w ≠ 0 := by
      simp [levelChange, tailIndicator, hg, hw]
    have hf := (hcross w hne).2 hg
    rw [projectLevel_smul] at hf
    simp [levelError, levelChange, tailIndicator, extendLevelFunction, hw, hg, hf]
  · simp [levelError, levelChange, tailIndicator, extendLevelFunction, hw, hg]

private theorem levelErrors_finite_and_small (n : ℕ) (g : generated ρ a b)
    (c : Word X (n + 1) → ℝ) (hc : (support c).Finite)
    (hcross : ∀ w : ConstantTail a, levelChange n g w ≠ 0 →
      (w ∈ tailLevel a (n + 1) → c (projectLevel (n + 1) w) = 1) ∧
      (g • w ∈ tailLevel a (n + 1) → c (projectLevel (n + 1) (g • w)) = 1)) :
    (support (levelError n g c)).Finite ∧
      (∑' w, (levelError n g c w)^2) ≤ changeEnergy c g := by
  let U := extendLevelFunction (a := a) (n + 1) (fun u => (c (g • u) - c u)^2)
  have hu : (support U).Finite :=
    finiteSupport_extendLevelFunction (finiteSupport_sq_diff (support_smul_finite hc g) hc)
  have heb := levelError_sq_le n g c hcross
  have hf : (support (levelError n g c)).Finite := by
    apply hu.subset
    intro w hw
    by_contra he
    have hu0 : U w = 0 := notMem_support.mp he
    have hh : (levelError n g c w)^2 ≤ U w := heb w
    rw [hu0] at hh
    exact hw (by nlinarith)
  refine ⟨hf, ?_⟩
  have hsq : (support fun w => (levelError n g c w)^2).Finite :=
    hf.subset fun w hw hz => hw (by simp [hz])
  apply (Summable.tsum_le_tsum heb (summable_of_finiteSupport hsq)
    (summable_of_finiteSupport hu)).trans
  rw [tsum_extendLevelFunction]
  exact le_rfl

theorem exists_level_extension {n : ℕ} (H : HasGeneratorCutoffs ρ a b (Word X (n + 1)))
    (T : Finset P) (A : Finset (ConstantTail a)) (hA : ∀ w ∈ A, w ∈ tailLevel a (n + 1))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : Word X (n + 1) → ℝ, (support c).Finite ∧
      (∀ w : ConstantTail a, 0 ≤ extendLevelFunction (n + 1) c w ∧ extendLevelFunction (n + 1) c w ≤ 1) ∧
      (∀ w ∈ A, extendLevelFunction (n + 1) c w = 1) ∧ ∀ p ∈ T,
      ((support (levelError n (rootedGenerator ρ a b p) c)).Finite ∧
        (∑' w, (levelError n (rootedGenerator ρ a b p) c w)^2) ≤ δ) ∧
      ((support (levelError n (directedGenerator ρ a b p) c)).Finite ∧
        (∑' w, (levelError n (directedGenerator ρ a b p) c w)^2) ≤ δ) := by
  classical
  let v := projectLevel (n + 1) (sideWord a b n)
  obtain ⟨c, hc, h01, heq, hsmall⟩ := H T (insert v (A.image (projectLevel (n + 1)))) δ hδ
  have hcside : c v = 1 := heq v (Finset.mem_insert_self _ _)
  refine ⟨c, hc, fun w => ?_, fun w hw => ?_, fun p hp => ?_⟩
  · by_cases hw : w ∈ tailLevel a (n + 1)
    · simpa [extendLevelFunction, hw] using h01 (projectLevel (n + 1) w)
    · simp [extendLevelFunction, hw]
  · rw [extendLevelFunction, if_pos (hA w hw)]
    exact heq _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw))
  · have hcross (w : ConstantTail a) (hw : levelChange n (directedGenerator ρ a b p) w ≠ 0) :
        (w ∈ tailLevel a (n + 1) → c (projectLevel (n + 1) w) = 1) ∧
        (directedGenerator ρ a b p • w ∈ tailLevel a (n + 1) →
          c (projectLevel (n + 1) (directedGenerator ρ a b p • w)) = 1) := by
      constructor
      · intro hw'
        rw [directed_leaving_level p n w hw' (fun h =>
          hw (levelChange_eq_zero_of_iff _ _ _ (iff_of_true h hw')))]
        exact hcside
      · intro hg
        have hwₙ : w ∉ tailLevel a (n + 1) := fun h =>
          hw (levelChange_eq_zero_of_iff _ _ _ (iff_of_true hg h))
        have he := directed_leaving_level (ρ := ρ) p⁻¹ n (directedGenerator ρ a b p • w) hg
          (by rwa [directedGenerator_inv, inv_smul_smul])
        rw [he]
        exact hcside
    constructor
    · obtain ⟨hf, he⟩ := levelErrors_finite_and_small n (rootedGenerator ρ a b p) c hc
        (fun w hw => (hw (by rw [levelChange_rooted]; rfl)).elim)
      exact ⟨hf, he.trans (hsmall p hp).1⟩
    · obtain ⟨hf, he⟩ := levelErrors_finite_and_small n (directedGenerator ρ a b p) c hc hcross
      exact ⟨hf, he.trans (hsmall p hp).2⟩

end SelfWreathAutomata.Energy

end

section

namespace SelfWreathAutomata.Energy

open Function Set

variable {I Y : Type*}

theorem finiteSupport_finset_sum (S : Finset I) (f : I → Y → ℝ)
    (hf : ∀ i ∈ S, (support (f i)).Finite) :
    (support fun y => ∑ i ∈ S, f i y).Finite := by
  apply (Set.Finite.biUnion S.finite_toSet (fun i hi => hf i hi)).subset
  intro y hy
  by_contra hn
  apply hy
  refine Finset.sum_eq_zero fun i hi => ?_
  by_contra hne
  exact hn (Set.mem_iUnion₂.mpr ⟨i, hi, hne⟩)

private theorem sum_sq_disjoint_supports (S : Finset I) (d : I → Y → ℝ)
    (hdis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (support (d i)) (support (d j))) (y : Y) :
    (∑ i ∈ S, d i y)^2 = ∑ i ∈ S, (d i y)^2 := by
  classical
  by_cases hex : ∃ i ∈ S, d i y ≠ 0
  · obtain ⟨i, hi, hdi⟩ := hex
    have hzero (j : I) (hj : j ∈ S) (hji : j ≠ i) : d j y = 0 := by
      by_contra hdj
      exact (Set.disjoint_left.mp (hdis j hj i hi hji)) hdj hdi
    have hsum : ∑ j ∈ S, d j y = d i y := Finset.sum_eq_single_of_mem i hi hzero
    have hsq : ∑ j ∈ S, (d j y)^2 = (d i y)^2 :=
      Finset.sum_eq_single_of_mem i hi fun j hj hji => by simp [hzero j hj hji]
    rw [hsum, hsq]
  · have hzero (j : I) (hj : j ∈ S) : d j y = 0 := by
      by_contra hne
      exact hex ⟨j, hj, hne⟩
    have h₀ : ∑ j ∈ S, d j y = 0 := Finset.sum_eq_zero fun j hj => hzero j hj
    have h₁ : ∑ j ∈ S, (d j y)^2 = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [hzero j hj]
    rw [h₀, h₁]
    norm_num

variable {G : Type*} [Group G] [MulAction G Y]

noncomputable def meanCutoff (S : Finset I) (f : I → Y → ℝ) (y : Y) : ℝ :=
  (∑ i ∈ S, f i y) / (S.card : ℝ)

theorem finiteSupport_meanCutoff (S : Finset I) (f : I → Y → ℝ)
    (hf : ∀ i ∈ S, (support (f i)).Finite) : (support (meanCutoff S f)).Finite := by
  apply (finiteSupport_finset_sum S f hf).subset
  intro y hy h
  exact hy (by simp [meanCutoff, h])

theorem meanCutoff_unit (S : Finset I) (f : I → Y → ℝ)
    (h01 : ∀ i ∈ S, ∀ y, 0 ≤ f i y ∧ f i y ≤ 1) (y : Y) :
    0 ≤ meanCutoff S f y ∧ meanCutoff S f y ≤ 1 := by
  by_cases hS : S.Nonempty
  · have hd : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
    refine ⟨div_nonneg (Finset.sum_nonneg fun i hi => (h01 i hi y).1) hd.le, ?_⟩
    rw [meanCutoff, div_le_iff₀ hd, one_mul]
    simpa using (Finset.sum_le_sum fun i hi => (h01 i hi y).2)
  · have hs : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [meanCutoff, hs]

theorem meanCutoff_eq_one (S : Finset I) (hS : S.Nonempty) (f : I → Y → ℝ)
    (y : Y) (hy : ∀ i ∈ S, f i y = 1) : meanCutoff S f y = 1 := by
  have hd : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  simp [meanCutoff, Finset.sum_congr rfl hy, hd]

/-- Average cutoffs with disjoint main differences and finite-support errors. -/
theorem changeEnergy_meanCutoff (S : Finset I) (hS : S.Nonempty) (f d e : I → Y → ℝ)
    (g : G) (C δ : ℝ)
    (hf : ∀ i ∈ S, (support (f i)).Finite)
    (hd : ∀ i ∈ S, (support (d i)).Finite ∧ (∑' y, (d i y)^2) ≤ C)
    (he : ∀ i ∈ S, (support (e i)).Finite ∧ (∑' y, (e i y)^2) ≤ δ)
    (hdis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (support (d i)) (support (d j)))
    (hde : ∀ i ∈ S, ∀ y : Y, f i (g • y) - f i y = d i y + e i y) :
    changeEnergy (meanCutoff S f) g ≤ (2 * C) / (S.card : ℝ) + 2 * δ := by
  let M := (S.card : ℝ)
  have hM : 0 < M := by dsimp [M]; exact_mod_cast hS.card_pos
  let w := meanCutoff S f
  let D := fun y => ∑ i ∈ S, (d i y)^2
  let E := fun y => ∑ i ∈ S, (e i y)^2
  have hw : (support w).Finite := finiteSupport_meanCutoff S f hf
  have hds (i : I) (hi : i ∈ S) : (support fun y => (d i y)^2).Finite :=
    (hd i hi).1.subset fun y hy hz => hy (by simp [hz])
  have hes (i : I) (hi : i ∈ S) : (support fun y => (e i y)^2).Finite :=
    (he i hi).1.subset fun y hy hz => hy (by simp [hz])
  have hD : Summable D := summable_of_finiteSupport (finiteSupport_finset_sum S _ hds)
  have hE : Summable E := summable_of_finiteSupport (finiteSupport_finset_sum S _ hes)
  have hn : ∀ y, (w (g • y) - w y)^2 ≤ (2 / M^2) * (D y + M * E y) := by
    intro y
    have hsum : w (g • y) - w y =
        ((∑ i ∈ S, d i y) + ∑ i ∈ S, e i y) / M := by
      unfold w meanCutoff
      rw [← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact congrArg (fun r : ℝ => r / M) (Finset.sum_congr rfl fun i hi => hde i hi y)
    rw [hsum]
    have hb : ((∑ i ∈ S, d i y) + ∑ i ∈ S, e i y)^2 ≤ 2 * (D y + M * E y) := by
      have h₁ := sum_sq_disjoint_supports S d hdis y
      have h₂ := sq_sum_le_card_mul_sum_sq (s := S) (f := fun i => e i y)
      change (∑ i ∈ S, d i y)^2 = D y at h₁
      change (∑ i ∈ S, e i y)^2 ≤ M * E y at h₂
      nlinarith [sq_nonneg ((∑ i ∈ S, d i y) - ∑ i ∈ S, e i y)]
    rw [div_pow, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (sq_pos_of_pos hM)]
    exact hb
  have hdC : (∑' y, D y) ≤ M * C := by
    unfold D
    rw [Summable.tsum_finsetSum (fun i hi => summable_of_finiteSupport (hds i hi))]
    exact (Finset.sum_le_sum fun i hi => (hd i hi).2).trans_eq (by simp [M])
  have heδ : (∑' y, E y) ≤ M * δ := by
    unfold E
    rw [Summable.tsum_finsetSum (fun i hi => summable_of_finiteSupport (hes i hi))]
    exact (Finset.sum_le_sum fun i hi => (he i hi).2).trans_eq (by simp [M])
  change (∑' y, (w (g • y) - w y)^2) ≤ _
  calc
    _ ≤ ∑' y, (2 / M^2) * (D y + M * E y) :=
      Summable.tsum_le_tsum hn (summable_sq_diff (support_smul_finite hw g) hw)
        ((hD.add (hE.mul_left M)).mul_left (2 / M^2))
    _ = (2 / M^2) * ((∑' y, D y) + M * (∑' y, E y)) := by
      rw [tsum_mul_left, hD.tsum_add (hE.mul_left M), tsum_mul_left]
    _ ≤ (2 / M^2) * (M * C + M * (M * δ)) := by gcongr
    _ = (2 * C) / (S.card : ℝ) + 2 * δ := by
      change (2 / M^2) * (M * C + M * (M * δ)) = (2 * C) / M + 2 * δ
      field_simp

end SelfWreathAutomata.Energy

end

section

namespace SelfWreathAutomata.Energy

open Function

variable {X P : Type} [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [Group P]
variable {ρ : P →* Equiv.Perm X} {a b : X}

/-- Averaging extensions of cutoffs from finite levels supplies cutoffs on the boundary. -/
theorem constantTail_hasGeneratorCutoffs (hab : a ≠ b)
    (H : ∀ n, HasGeneratorCutoffs ρ a b (Word X n)) :
    HasGeneratorCutoffs ρ a b (ConstantTail a) := by
  classical
  intro T A ε hε
  have hdepth (w : ConstantTail a) : ∃ n, ∀ i ≥ n, w.val i = a := w.property
  choose N hN using hdepth
  let M := A.sup N
  obtain ⟨K, hK⟩ := exists_nat_gt (8 / ε)
  have hK₀ : 0 < (K : ℝ) := (by positivity : 0 < 8 / ε).trans hK
  let S := Finset.range K
  have hS : S.Nonempty := ⟨0, Finset.mem_range.mpr (by exact_mod_cast hK₀)⟩
  let δ := ε / 8
  have hδ : 0 < δ := by positivity
  have hA (i : ℕ) (w : ConstantTail a) (hw : w ∈ A) :
      w ∈ tailLevel a (M + i + 1) := fun j hj =>
    hN w j ((Finset.le_sup hw : N w ≤ M).trans (by omega))
  have hall (i : ℕ) := exists_level_extension (H (M + i + 1)) T A (hA i) δ hδ
  choose c hc h01 heq herror using hall
  let F : ℕ → ConstantTail a → ℝ := fun i => extendLevelFunction (M + i + 1) (c i)
  have hF (i : ℕ) (_ : i ∈ S) : (support (F i)).Finite :=
    finiteSupport_extendLevelFunction (hc i)
  refine ⟨meanCutoff S F, finiteSupport_meanCutoff S F hF,
    meanCutoff_unit S F (fun i _ => h01 i), ?_, ?_⟩
  · intro w hw
    exact meanCutoff_eq_one S hS F w (fun i _ => heq i w hw)
  · intro p hp
    have hsmall : (2 * (2 : ℝ)) / (S.card : ℝ) + 2 * δ ≤ ε := by
      have hr : (4 : ℝ) / K ≤ ε / 2 := by
        rw [div_le_iff₀ hK₀]
        have h := (div_lt_iff₀ hε).mp hK
        nlinarith
      simp only [S, Finset.card_range, δ]
      norm_num at hr ⊢
      linarith
    have hroot := changeEnergy_meanCutoff S hS F
      (fun i => levelChange (M + i) (rootedGenerator ρ a b p))
      (fun i => levelError (M + i) (rootedGenerator ρ a b p) (c i))
      (rootedGenerator ρ a b p) 2 δ hF
      (fun i _ => by rw [levelChange_rooted]; simp)
      (fun i _ => (herror i p hp).1)
      (fun i _ j _ _ => by rw [levelChange_rooted, levelChange_rooted]; simp)
      (fun i hi w => by simp [F, levelError])
    have hdir := changeEnergy_meanCutoff S hS F
      (fun i => levelChange (M + i) (directedGenerator ρ a b p))
      (fun i => levelError (M + i) (directedGenerator ρ a b p) (c i))
      (directedGenerator ρ a b p) 2 δ hF
      (fun i _ => ⟨levelChange_directed_finite _ p, levelChange_directed_energy _ p⟩)
      (fun i _ => (herror i p hp).2)
      (fun i _ j _ hn => levelChange_directed_disjoint hab p (by omega))
      (fun i hi w => by simp [F, levelError])
    exact ⟨hroot.trans hsmall, hdir.trans hsmall⟩

open scoped HomeomorphAction in
theorem constantTail_range_hasCutoffs
    (H : HasCutoffs (generated ρ a b) (ConstantTail a)) :
    HasCutoffs (generatedConstantTail ρ a b).range (ConstantTail a) := by
  classical
  let e := constantTailRangeEquiv ρ a b
  intro T A ε hε
  obtain ⟨c, hc, hc0, heq, hsmall⟩ := H (T.image e.symm) A ε hε
  refine ⟨c, hc, hc0, heq, fun g hg => ?_⟩
  have he : changeEnergy c g = changeEnergy c (e.symm g) := by
    unfold changeEnergy
    apply tsum_congr
    intro w
    change (c (g.val w) - c w)^2 = (c (generatedConstantTail ρ a b (e.symm g) w) - c w)^2
    rw [constantTailRangeEquiv_symm_action]
  exact he.le.trans (hsmall _ (Finset.mem_image_of_mem _ hg))

end SelfWreathAutomata.Energy

end

section

namespace SelfWreathAutomata

open Set

variable {X P : Type} [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] [Group P]

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] in
private theorem rooted_trivial_section_pos {ρ : P →* Equiv.Perm X}
    (p : P) (u : List X) (hu : 0 < u.length) :
    IsSection (rooted ρ p) u 1 := by
  cases u with
  | nil => simp at hu
  | cons x xs => exact rooted_section_nonempty (ρ p) x xs

private theorem directed_trivial_section_away {ρ : P →* Equiv.Perm X} {a b : X}
    (p : P) (n : ℕ) (u : List X) (hu : u.length = n + 1)
    (hne : u.take n ≠ wordPrefix (fun _ => a) n) :
    IsSection (recursive ρ a b p) u 1 := by
  have hstate : directedState a b (ρ p) u = 1 := by
    by_contra hs
    apply hne
    rw [wordPrefix_constant]
    rcases directed_state_support a b (ρ p) u hs with he | ⟨j, he⟩
    · have h₁ : u.take n = (List.replicate u.length a).take n :=
        congrArg (fun v : List X => v.take n) he
      rw [h₁, hu, List.take_replicate, Nat.min_eq_left (Nat.le_succ n)]
    · have hj := congrArg List.length he
      simp only [hu, List.length_append, List.length_replicate, List.length_singleton] at hj
      have hnj : j = n := by omega
      subst j
      rw [he]
      have ht := List.take_left (l₁ := List.replicate n a) (l₂ := [b])
      simpa only [List.length_replicate] using ht
  have h := directed_state_isSection a b (ρ p) u
  rwa [hstate] at h

/-- All nontrivial sections at a positive depth lie over prefixes of finitely many rays. -/
theorem generated_section_exceptional_rays {ρ : P →* Equiv.Perm X} {a b : X}
    (g : generated ρ a b) :
    ∃ E : Finset (ConstantTail a), ∀ (n : ℕ) (u : List X), u.length = n + 1 →
      (∀ w ∈ E, u.take n ≠ wordPrefix w.val n) → IsSection g.val u 1 := by
  classical
  apply generated_induction (M := fun f => ∃ E : Finset (ConstantTail a),
    ∀ (n : ℕ) (u : List X), u.length = n + 1 →
      (∀ w ∈ E, u.take n ≠ wordPrefix w.val n) → IsSection f.val u 1) _ _ _ _ _ g
  · intro p
    exact ⟨∅, fun n u hu _ => rooted_trivial_section_pos p u (by omega)⟩
  · intro p
    let spine : ConstantTail a := ⟨fun _ => a, sameTail_refl _⟩
    exact ⟨{spine}, fun n u hu h => directed_trivial_section_away p n u hu
      (h spine (Finset.mem_singleton_self _))⟩
  · exact ⟨∅, fun _ u _ _ => IsSection.one u⟩
  · intro f h hf hh
    obtain ⟨Ef, hf⟩ := hf
    obtain ⟨Eh, hh⟩ := hh
    let H := generatedConstantTail ρ a b h
    refine ⟨Eh ∪ Ef.image H.symm, fun n u hu hne => ?_⟩
    have hs : IsSection h.val u 1 := hh n u hu fun w hw => hne w (Finset.mem_union_left _ hw)
    have htree := generated_le_treeSubgroup ρ a b h.property
    have hhs : IsSection f.val (h.val u) 1 := hf n (h.val u) ((htree.1 u).trans hu) <| by
      intro w hw hp
      have hne' := hne (H.symm w) (Finset.mem_union_right _ (Finset.mem_image_of_mem H.symm hw))
      apply hne'
      have he := wordPrefix_generatedConstantTail h (H.symm w) n
      change wordPrefix (H (H.symm w)).val n = _ at he
      rw [Homeomorph.apply_symm_apply] at he
      apply h.val.injective
      rw [htree.2, hp, ← he]
    have hx := hhs.mul hs
    rwa [mul_one] at hx
  · intro g hg
    obtain ⟨E, hE⟩ := hg
    let G := generatedConstantTail ρ a b g
    refine ⟨E.image G, fun n u hu hne => ?_⟩
    have htree := generated_le_treeSubgroup ρ a b g.property
    have hlen : (g.val.symm u).length = n + 1 := by
      rw [← htree.1 (g.val.symm u), g.val.apply_symm_apply, hu]
    have hs : IsSection g.val (g.val.symm u) 1 := hE n _ hlen <| by
      intro w hw hp
      have hne' := hne (G w) (Finset.mem_image_of_mem G hw)
      apply hne'
      have he := wordPrefix_generatedConstantTail g w n
      rw [← hp, htree.2, g.val.apply_symm_apply] at he
      exact he.symm
    have hi := hs.inv
    rwa [g.val.apply_symm_apply, inv_one] at hi

omit [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] in
theorem section_trivial_of_prefix_trivial {f : TreePerm X} {u : List X} {n : ℕ}
    (hn : IsSection f (u.take n) 1) : IsSection f u 1 := by
  have h := hn.append (IsSection.one (u.drop n))
  rwa [List.take_append_drop] at h

/-- Membership in the full tail group is equivalent to being finitary. -/
theorem fullTail_iff_finitary {ρ : P →* Equiv.Perm X} {a b : X}
    (g : generated ρ a b) :
    generatedConstantTail ρ a b g ∈
      GermGroupoid.fullGroup (tailGroupoid (Subtype.val : ConstantTail a → _)) ↔
    ∃ N : ℕ, ∀ u : List X, u.length = N → IsSection g.val u 1 := by
  change (∀ w : ConstantTail a, GermGroupoid.GermMem
    (tailGroupoid (Subtype.val : ConstantTail a → _)) (generatedConstantTail ρ a b g) w) ↔ _
  simp only [tail_germ_iff, tailNear_iff_trivial_section g _
    (fun n => ⟨_, generatedSection_spec g _⟩)]
  constructor
  · intro h
    classical
    choose d hd using h
    obtain ⟨E, hE⟩ := generated_section_exceptional_rays g
    let N := E.sup d
    refine ⟨N + 1, fun u hu => ?_⟩
    by_cases he : ∃ w ∈ E, u.take N = wordPrefix w.val N
    · obtain ⟨w, hw, he⟩ := he
      have hle : d w ≤ N := Finset.le_sup hw
      have hprefix : u.take (d w) = wordPrefix w.val (d w) := by
        have hok := congrArg (fun u : List X => u.take (d w)) he
        rwa [List.take_take, Nat.min_eq_left hle, take_prefix w.val hle] at hok
      exact section_trivial_of_prefix_trivial (hprefix.symm ▸ hd w)
    · exact hE N u hu fun w hw hn => he ⟨w, hw, hn⟩
  · rintro ⟨N, hN⟩ w
    exact ⟨N, hN _ (prefix_length _ _)⟩

end SelfWreathAutomata

end

section

namespace SelfWreathAutomata

open Function

variable {X P : Type} [DecidableEq X] [Group P]
variable {ρ : P →* Equiv.Perm X} {a b : X}

private theorem generated_length (g : generated ρ a b) (u : List X) :
    (g.val u).length = u.length :=
  (generated_le_treeSubgroup ρ a b g.property).1 u

private def firstLetter (g : generated ρ a b) (x : X) : X :=
  (g.val [x])[0]'(by rw [generated_length]; simp)

theorem image_singleton (g : generated ρ a b) (x : X) :
    g.val [x] = [firstLetter g x] := by
  apply List.ext_getElem
  · rw [generated_length]
    rfl
  · intro i hi hj
    have hi₀ : i = 0 := by simp only [List.length_singleton] at hj; omega
    subst i
    rfl

/-- The permutation induced by the action on words of length one. -/
def firstLevel (ρ : P →* Equiv.Perm X) (a b : X) : generated ρ a b →* Equiv.Perm X where
  toFun g := {
    toFun := firstLetter g
    invFun := firstLetter g⁻¹
    left_inv := fun x => by
      have h := image_singleton g⁻¹ (firstLetter g x)
      rw [← image_singleton g x] at h
      change g.val.symm (g.val [x]) = [firstLetter g⁻¹ (firstLetter g x)] at h
      rw [g.val.symm_apply_apply] at h
      exact (List.cons.inj h).1.symm
    right_inv := fun x => by
      have h := image_singleton g (firstLetter g⁻¹ x)
      rw [← image_singleton g⁻¹ x] at h
      change g.val (g.val.symm [x]) = [firstLetter g (firstLetter g⁻¹ x)] at h
      rw [g.val.apply_symm_apply] at h
      exact (List.cons.inj h).1.symm
  }
  map_one' := by
    apply Equiv.ext
    intro x
    rfl
  map_mul' g h := by
    apply Equiv.ext
    intro x
    change firstLetter (g * h) x = firstLetter g (firstLetter h x)
    have he : [firstLetter (g * h) x] = [firstLetter g (firstLetter h x)] := by
      rw [← image_singleton (g * h) x, ← image_singleton g (firstLetter h x)]
      change g.val (h.val [x]) = g.val [firstLetter h x]
      rw [image_singleton h]
    exact (List.cons.inj he).1

theorem image_singleton_firstLevel (g : generated ρ a b) (x : X) :
    g.val [x] = [firstLevel ρ a b g x] := image_singleton g x

theorem firstLevel_range_le : (firstLevel ρ a b).range ≤ ρ.range := by
  rintro _ ⟨g, rfl⟩
  apply generated_induction (M := fun f => firstLevel ρ a b f ∈ ρ.range) _ _ _ _ _ g
  · intro p
    have h : firstLevel ρ a b ⟨rooted ρ p, rooted_mem ρ a b p⟩ = ρ p := by
      apply Equiv.ext
      intro x
      rfl
    rw [h]
    exact ⟨p, rfl⟩
  · intro p
    have h : firstLevel ρ a b ⟨recursive ρ a b p, recursive_mem ρ a b p⟩ = 1 := by
      apply Equiv.ext
      intro x
      have he := image_singleton_firstLevel ⟨recursive ρ a b p, recursive_mem ρ a b p⟩ x
      change directed a b (ρ p) [x] = _ at he
      rw [directed_as_pack, pack_cons] at he
      have hn : (if x = a then directed a b (ρ p) else if x = b then root (ρ p) else 1) [] = [] := by
        split_ifs <;> rfl
      rw [hn] at he
      exact (List.cons.inj he).1.symm
    rw [h]
    exact ρ.range.one_mem
  · simp only [map_one, Subgroup.one_mem]
  · intro f h hf hh
    rw [map_mul]
    exact ρ.range.mul_mem hf hh
  · intro f hf
    rw [map_inv]
    exact ρ.range.inv_mem hf

theorem generatedSection_inv {g : generated ρ a b} (u : List X) :
    generatedSection g⁻¹ (g.val u) = (generatedSection g u)⁻¹ :=
  (generatedSection_eq_iff _ _ _).mpr (generatedSection_spec g u).inv

theorem firstSections_finite (g : generated ρ a b) :
    HasFiniteMulSupport (fun x : X => generatedSection g [x]) := by
  classical
  apply generated_induction
    (M := fun f => HasFiniteMulSupport (fun x : X => generatedSection f [x])) _ _ _ _ _ g
  · intro p
    have he : (fun x : X => generatedSection ⟨rooted ρ p, rooted_mem ρ a b p⟩ [x]) = 1 := by
      funext x
      exact (generatedSection_eq_iff _ _ _).mpr (rooted_section_nonempty _ x [])
    rw [he]
    exact hasFiniteMulSupport_fun_one
  · intro p
    let d : generated ρ a b := ⟨recursive ρ a b p, recursive_mem ρ a b p⟩
    change (mulSupport (fun x : X => generatedSection d [x])).Finite
    apply ((Set.finite_singleton b).insert a).subset
    intro x hx
    by_contra hn
    have hxa : x ≠ a := fun h => hn (Or.inl h)
    have hxb : x ≠ b := fun h => hn (Or.inr h)
    apply hx
    apply (generatedSection_eq_iff _ _ _).mpr
    change IsSection (directed a b (ρ p)) [x] 1
    have he := directed_state_isSection a b (ρ p) [x]
    simpa [directedState, hxa, hxb] using he
  · have he : (fun x : X => generatedSection (1 : generated ρ a b) [x]) = 1 := by
      funext x
      simp
    rw [he]
    exact hasFiniteMulSupport_fun_one
  · intro g h hg hh
    let p := firstLevel ρ a b h
    have hg' : HasFiniteMulSupport ((fun x : X => generatedSection g [x]) ∘ p) := by
      rw [HasFiniteMulSupport, mulSupport_comp_eq_preimage]
      exact hg.preimage_embedding p.toEmbedding
    have he : (fun x : X => generatedSection (g * h) [x]) =
        ((fun x : X => generatedSection g [x]) ∘ p) * (fun x : X => generatedSection h [x]) := by
      funext x
      rw [generatedSection_mul, image_singleton_firstLevel]
      rfl
    rw [he]
    exact hg'.mul hh
  · intro g hg
    let p := (firstLevel ρ a b g).symm
    have hg' : HasFiniteMulSupport ((fun x : X => generatedSection g [x]) ∘ p) := by
      rw [HasFiniteMulSupport, mulSupport_comp_eq_preimage]
      exact hg.preimage_embedding p.toEmbedding
    have he : (fun x : X => generatedSection g⁻¹ [x]) =
        ((fun x : X => generatedSection g [x]) ∘ p)⁻¹ := by
      funext x
      have hpx : g.val [p x] = [x] := by
        rw [image_singleton_firstLevel]
        change [firstLevel ρ a b g ((firstLevel ρ a b g).symm x)] = [x]
        rw [Equiv.apply_symm_apply]
      change generatedSection g⁻¹ [x] = (generatedSection g [p x])⁻¹
      simpa only [hpx] using generatedSection_inv (g := g) [p x]
    rw [he]
    exact hg'.inv

/-- Elements whose sections at a given level are all trivial. -/
def finitaryDepth (ρ : P →* Equiv.Perm X) (a b : X) (n : ℕ) :
    Subgroup (generated ρ a b) where
  carrier := {g | ∀ u : List X, u.length = n → IsSection g.val u 1}
  one_mem' := fun u _ => IsSection.one u
  mul_mem' {g h} hg hh := by
    intro u hu
    have ht := (hg (h.val u) ((generated_length h u).trans hu)).mul (hh u hu)
    rwa [mul_one] at ht
  inv_mem' {g} hg := by
    intro u hu
    have hlen : (g.val.symm u).length = n := by
      rw [← generated_length g (g.val.symm u), g.val.apply_symm_apply, hu]
    have hi := (hg (g.val.symm u) hlen).inv
    rwa [g.val.apply_symm_apply, inv_one] at hi

theorem finitaryDepth_mono (n m : ℕ) (hnm : n ≤ m) :
    finitaryDepth ρ a b n ≤ finitaryDepth ρ a b m := by
  intro g hg u hu
  apply section_trivial_of_prefix_trivial (n := n)
  exact hg _ (by simp [hu, Nat.min_eq_left hnm])

theorem firstSection_finitaryDepth {n : ℕ} (g : finitaryDepth ρ a b (n + 1)) (x : X) :
    generatedSection g.val [x] ∈ finitaryDepth ρ a b n := by
  intro u hu
  have hs := g.property ([x] ++ u) (by simp [hu])
  have he : generatedSection g.val ([x] ++ u) = 1 :=
    (generatedSection_eq_iff _ _ _).mpr hs
  rw [generatedSection_append] at he
  exact (generatedSection_eq_iff _ _ _).mp he

end SelfWreathAutomata

end

section

-- The directed union lemma is adapted from dbenbenn's accepted Apache-2.0
-- Formalpedia proof https://prove2.me/submissions/25a7f097-c059-468b-9edd-a8402b15bc45.
namespace Garrido.Lib

open Garrido
open scoped ENNReal Pointwise

/-- An `H`-invariant finitely additive probability on `G`, from an amenable subgroup `H`. -/
theorem clo_exists_subgroup_invariant {G : Type*} [Group G] (H : Subgroup G)
    (hH : IsAmenable H) :
    ∃ m : Set G → ℝ≥0∞, IsFinitelyAdditiveMeasure m ∧ m Set.univ = 1 ∧
      ∀ h ∈ H, ∀ s : Set G, m (h • s) = m s := by
  obtain ⟨ν, ⟨h0, hadd⟩, h1, hinv⟩ := hH
  refine ⟨fun A => ν (Subtype.val ⁻¹' A), ⟨by simpa using h0, fun s t hst => ?_⟩,
    by simpa using h1, fun h hh s => ?_⟩
  · simp only [Set.preimage_union]
    exact hadd _ _ (hst.preimage _)
  · simp only
    rw [clo_preimage_smul (Subtype.val : H → G) h ⟨h, hh⟩ (fun x => rfl) s]
    exact hinv _ _


/-- The set of finitely additive probabilities on `G` invariant under `H`. -/
def clo_invSet {G : Type*} [Group G] (H : Subgroup G) : Set (Set G → ℝ≥0∞) :=
  {m | m ∅ = 0 ∧ (∀ s t : Set G, Disjoint s t → m (s ∪ t) = m s + m t) ∧ m Set.univ = 1 ∧
      ∀ h ∈ H, ∀ s : Set G, m (h • s) = m s}

theorem clo_isClosed_invSet {G : Type*} [Group G] (H : Subgroup G) :
    IsClosed (clo_invSet H) := by
  have hev : ∀ s : Set G, Continuous fun m : Set G → ℝ≥0∞ => m s := fun s => continuous_apply s
  unfold clo_invSet
  simp only [Set.ofPred_and]
  refine (isClosed_eq (hev ∅) continuous_const).inter (IsClosed.inter ?_
    ((isClosed_eq (hev _) continuous_const).inter ?_))
  · simp only [Set.ofPred_forall]
    refine isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ => ?_
    exact isClosed_eq (hev _) ((hev s).add (hev t))
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun h => isClosed_iInter fun _ => isClosed_iInter fun s =>
      isClosed_eq (hev _) (hev s)

theorem isAmenable_directed {G : Type*} [Group G] {ι : Type*}
    (H : ι → Subgroup G) (hdir : Directed (· ≤ ·) H) (hsup : ⨆ i, H i = ⊤)
    (hamen : ∀ i, IsAmenable (H i)) :
    IsAmenable G := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : Subsingleton G := by
      refine ⟨fun a b => ?_⟩
      have ha : a ∈ (⨆ i, H i) := hsup ▸ Subgroup.mem_top a
      have hb : b ∈ (⨆ i, H i) := hsup ▸ Subgroup.mem_top b
      rw [iSup_of_empty, Subgroup.mem_bot] at ha hb
      rw [ha, hb]
    have : Finite G := Finite.of_subsingleton
    exact isAmenable_of_finite' G
  · have hne : (⋂ i, clo_invSet (H i)).Nonempty := by
      refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ ?_ ?_
        (fun i => (clo_isClosed_invSet (H i)).isCompact) (fun i => clo_isClosed_invSet (H i))
      · intro i j
        obtain ⟨k, hik, hjk⟩ := hdir i j
        refine ⟨k, ?_, ?_⟩
        · rintro m ⟨h0, hadd, h1, hinv⟩
          exact ⟨h0, hadd, h1, fun h hh => hinv h (hik hh)⟩
        · rintro m ⟨h0, hadd, h1, hinv⟩
          exact ⟨h0, hadd, h1, fun h hh => hinv h (hjk hh)⟩
      · intro i
        obtain ⟨m, ⟨h0, hadd⟩, h1, hinv⟩ := clo_exists_subgroup_invariant (H i) (hamen i)
        exact ⟨m, h0, hadd, h1, hinv⟩
    obtain ⟨m, hm⟩ := hne
    rw [Set.mem_iInter] at hm
    obtain ⟨h0, hadd, h1, -⟩ := hm hι.some
    refine ⟨m, ⟨h0, hadd⟩, h1, fun g s => ?_⟩
    have hg : g ∈ (⨆ i, H i) := hsup ▸ Subgroup.mem_top g
    obtain ⟨i, hi⟩ := (Subgroup.mem_iSup_of_directed hdir).1 hg
    exact (hm i).2.2.2 g hi s


end Garrido.Lib

namespace Garrido

open Function

theorem isAmenable_of_kernel_range {G K : Type*} [Group G] [Group K] (f : G →* K)
    (hker : IsAmenable f.ker) (hrange : IsAmenable f.range) : IsAmenable G := by
  let e := QuotientGroup.quotientKerEquivRange f
  exact isAmenable_of_isAmenable_of_isAmenable_quotient f.ker hker
    (isAmenable_of_surjective e.symm.toMonoidHom e.symm.surjective hrange)

theorem isAmenable_prod {G K : Type*} [Group G] [Group K]
    (hG : IsAmenable G) (hK : IsAmenable K) : IsAmenable (G × K) := by
  let projection : G × K →* G := MonoidHom.fst G K
  apply isAmenable_of_kernel_range projection
  · let includeK : K →* projection.ker := {
      toFun := fun k => ⟨(1, k), rfl⟩
      map_one' := rfl
      map_mul' := fun _ _ => Subtype.ext (Prod.ext (by simp) rfl)
    }
    apply isAmenable_of_surjective includeK _ hK
    rintro ⟨⟨g, k⟩, hg⟩
    change g = 1 at hg
    subst g
    exact ⟨k, rfl⟩
  · exact isAmenable_of_injective projection.range.subtype Subtype.val_injective hG

variable {ι G : Type*} [Group G]

/-- The pointwise group of functions that are one off a finite set. -/
def finiteSupportSubgroup (ι G : Type*) [Group G] : Subgroup (ι → G) where
  carrier := {f | HasFiniteMulSupport f}
  one_mem' := hasFiniteMulSupport_fun_one
  mul_mem' hf hg := hf.mul hg
  inv_mem' hf := hf.inv

private def supportOn (s : Finset ι) : Subgroup (ι → G) where
  carrier := {f | ∀ i ∉ s, f i = 1}
  one_mem' := fun _ _ => rfl
  mul_mem' {f g} hf hg := fun i hi => by change f i * g i = 1; rw [hf i hi, hg i hi, mul_one]
  inv_mem' {f} hf := fun i hi => by change (f i)⁻¹ = 1; rw [hf i hi, inv_one]

private theorem supportOn_monotone {s t : Finset ι} (h : s ⊆ t) :
    supportOn (G := G) s ≤ supportOn t := fun _ hf i hi => hf i (fun hs => hi (h hs))

private theorem supportOn_le_finiteSupport (s : Finset ι) :
    supportOn (G := G) s ≤ finiteSupportSubgroup ι G := by
  intro f hf
  exact s.finite_toSet.subset fun i hi => by
    by_contra h
    exact hi (hf i h)

private theorem amenable_supportOn (hG : IsAmenable G) (s : Finset ι) :
    IsAmenable (supportOn (G := G) s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : Subsingleton (supportOn (G := G) (∅ : Finset ι)) := by
      constructor
      intro f g
      apply Subtype.ext
      funext i
      exact (f.property i (Finset.notMem_empty i)).trans (g.property i (Finset.notMem_empty i)).symm
    exact Lib.isAmenable_of_finite' _
  | insert a s ha ih =>
    let rest (f : ι → G) : ι → G := fun i => if i = a then 1 else f i
    let F : supportOn (G := G) (insert a s) →* (G × supportOn (G := G) s) := {
      toFun := fun f => (f.val a, ⟨rest f.val, by
        intro i hi
        by_cases he : i = a
        · simp [rest, he]
        · change (if i = a then 1 else f.val i) = 1
          rw [if_neg he]
          exact f.property i (by simp [he, hi])⟩)
      map_one' := by
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          funext i
          simp [rest]
      map_mul' := by
        intro f g
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          funext i
          change rest (f.val * g.val) i = rest f.val i * rest g.val i
          by_cases hi : i = a <;> simp [rest, hi]
    }
    apply isAmenable_of_injective F _ (isAmenable_prod hG ih)
    intro f g he
    have h₀ := congrArg Prod.fst he
    have h₁ := congrArg (fun e : G × supportOn (G := G) s => e.2.val) he
    apply Subtype.ext
    funext i
    by_cases hi : i = a
    · subst i
      exact h₀
    · have h := congrFun h₁ i
      change rest f.val i = rest g.val i at h
      simpa [rest, hi] using h

theorem isAmenable_finiteSupport (hG : IsAmenable G) :
    IsAmenable (finiteSupportSubgroup ι G) := by
  classical
  let H := finiteSupportSubgroup ι G
  let K : Finset ι → Subgroup H := fun s => (supportOn (G := G) s).comap H.subtype
  have hdir : Directed (· ≤ ·) K := fun s t =>
    ⟨s ∪ t, fun f hf => supportOn_monotone Finset.subset_union_left hf,
      fun f hf => supportOn_monotone Finset.subset_union_right hf⟩
  have hsup : ⨆ s, K s = ⊤ := by
    apply top_unique
    intro f _
    have hf : (Function.mulSupport f.val).Finite := f.property
    apply (Subgroup.mem_iSup_of_directed hdir).mpr
    refine ⟨hf.toFinset, fun i hi => ?_⟩
    by_contra he
    exact hi (hf.mem_toFinset.mpr he)
  apply Lib.isAmenable_directed K hdir hsup
  intro s
  let φ : K s →* supportOn (G := G) s :=
    (H.subtype.comp (K s).subtype).codRestrict _ fun f => f.property
  exact isAmenable_of_injective φ
    (fun _ _ he => Subtype.ext (Subtype.ext
      (congrArg (fun f : supportOn (G := G) s => f.val) he))) (amenable_supportOn hG s)

end Garrido

end

section

namespace SelfWreathAutomata

open Function

variable {X P : Type} [DecidableEq X] [Group P]
variable {ρ : P →* Equiv.Perm X} {a b : X}

private theorem firstLevelKer_amenable (n : ℕ)
    (hprev : Garrido.IsAmenable (finitaryDepth ρ a b n)) :
    Garrido.IsAmenable ((firstLevel ρ a b).comp (finitaryDepth ρ a b (n + 1)).subtype).ker := by
  let F := (firstLevel ρ a b).comp (finitaryDepth ρ a b (n + 1)).subtype
  let K := F.ker
  let D := finitaryDepth ρ a b n
  let sections (g : K) (x : X) : D :=
    ⟨generatedSection g.val.val [x], firstSection_finitaryDepth g.val x⟩
  have hF (g : K) (x : X) : g.val.val.val [x] = [x] := by
    have he : firstLevel ρ a b g.val.val = 1 := g.property
    rw [image_singleton_firstLevel, he]
    rfl
  let f : K →* (X → D) := {
    toFun := sections
    map_one' := by
      funext x
      apply Subtype.ext
      exact generatedSection_one [x]
    map_mul' g h := by
      funext x
      apply Subtype.ext
      change generatedSection (g.val.val * h.val.val) [x] =
        generatedSection g.val.val [x] * generatedSection h.val.val [x]
      rw [generatedSection_mul, hF h x]
  }
  have hf (g : K) : f g ∈ Garrido.finiteSupportSubgroup X D := by
    change (mulSupport (sections g)).Finite
    apply (firstSections_finite g.val.val).subset
    intro x hx he
    exact hx (Subtype.ext he)
  have hinj : Injective f := by
    intro g h he
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro u
    cases u with
    | nil =>
      have hg := (generated_le_treeSubgroup ρ a b g.val.val.property).1 ([] : List X)
      have hh := (generated_le_treeSubgroup ρ a b h.val.val.property).1 ([] : List X)
      rw [List.length_nil, List.length_eq_zero_iff] at hg hh
      exact hg.trans hh.symm
    | cons x xs =>
      have hg := generatedSection_spec g.val.val [x] xs
      have hh := generatedSection_spec h.val.val [x] xs
      rw [hF g x] at hg
      rw [hF h x] at hh
      change g.val.val.val ([x] ++ xs) = h.val.val.val ([x] ++ xs)
      rw [hg, hh]
      have hv : sections g x = sections h x := congrFun he x
      have hsame : (generatedSection g.val.val [x]).val =
          (generatedSection h.val.val [x]).val :=
        congrArg (fun v : D => v.val.val) hv
      rw [hsame]
  exact Garrido.isAmenable_of_injective (f.codRestrict _ hf)
    (fun _ _ he => hinj (congrArg (fun k : Garrido.finiteSupportSubgroup X D => k.val) he))
    (Garrido.isAmenable_finiteSupport hprev)

/-- Words of bounded depth with finitely many nontrivial sections at each level
form amenable subgroups. -/
theorem finitaryDepth_amenable (hP : Garrido.IsAmenable P) (n : ℕ) :
    Garrido.IsAmenable (finitaryDepth ρ a b n) := by
  induction n with
  | zero =>
    have : Subsingleton (finitaryDepth ρ a b 0) := by
      constructor
      intro g h
      apply Subtype.ext
      apply Subtype.ext
      apply Equiv.ext
      intro u
      have hg := g.property [] rfl u
      have hh := h.property [] rfl u
      have hg₀ := (generated_le_treeSubgroup ρ a b g.val.property).1 ([] : List X)
      have hh₀ := (generated_le_treeSubgroup ρ a b h.val.property).1 ([] : List X)
      rw [List.length_nil, List.length_eq_zero_iff] at hg₀ hh₀
      simpa only [List.nil_append, hg₀, hh₀] using hg.trans (by
        simpa only [List.nil_append, hg₀, hh₀] using hh.symm)
    exact Garrido.Lib.isAmenable_of_finite' _
  | succ n ih =>
    let F := (firstLevel ρ a b).comp (finitaryDepth ρ a b (n + 1)).subtype
    apply Garrido.isAmenable_of_kernel_range F (firstLevelKer_amenable n ih)
    have hle : F.range ≤ ρ.range := by
      rintro _ ⟨g, rfl⟩
      exact firstLevel_range_le ⟨g.val, rfl⟩
    have hr : Garrido.IsAmenable ρ.range :=
      Garrido.isAmenable_of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective hP
    exact Garrido.isAmenable_of_injective (Subgroup.inclusion hle)
      (Subgroup.inclusion_injective hle) hr

variable [TopologicalSpace X] [DiscreteTopology X]

theorem generatedConstantTail_fullGroup_amenable (hP : Garrido.IsAmenable P) :
    Garrido.IsAmenable
      ((GermGroupoid.fullGroup (tailGroupoid (Subtype.val : ConstantTail a → _))).comap
        (generatedConstantTail ρ a b).range.subtype) := by
  let G := generatedConstantTail ρ a b
  let T := GermGroupoid.fullGroup (tailGroupoid (Subtype.val : ConstantTail a → _))
  let H := T.comap G
  let D : ℕ → Subgroup H := fun n => (finitaryDepth ρ a b n).comap H.subtype
  have hdir : Directed (· ≤ ·) D := by
    intro n m
    refine ⟨max n m, ?_, ?_⟩
    · exact Subgroup.comap_mono (finitaryDepth_mono n _ (le_max_left _ _))
    · exact Subgroup.comap_mono (finitaryDepth_mono m _ (le_max_right _ _))
  have hH : Garrido.IsAmenable H := by
    apply Garrido.Lib.isAmenable_directed D hdir
    · apply top_unique
      intro g _
      obtain ⟨n, hn⟩ := (fullTail_iff_finitary g.val).mp g.property
      exact (Subgroup.mem_iSup_of_directed hdir).mpr ⟨n, hn⟩
    · intro n
      let f : D n →* finitaryDepth ρ a b n :=
        (H.subtype.comp (D n).subtype).codRestrict _ fun g => g.property
      exact Garrido.isAmenable_of_injective f (fun g h he =>
        Subtype.ext (Subtype.ext (congrArg (fun z : finitaryDepth ρ a b n => z.val) he)))
        (finitaryDepth_amenable hP n)
  let φ : H →* T.comap G.range.subtype :=
    (G.rangeRestrict.comp H.subtype).codRestrict _ fun g => g.property
  apply Garrido.isAmenable_of_surjective φ _ hH
  rintro ⟨⟨g, f, rfl⟩, hg⟩
  exact ⟨⟨f, hg⟩, rfl⟩

end SelfWreathAutomata

end

section

-- Prove2me | solution 1 for GermGroupoid.isAmenable_of_isExtensivelyAmenableOn
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-10-06T17:13:05.042355+00:00
-- url     : https://prove2.me/submissions/d93b996b-cc54-447d-b17d-e06f424cbaee



section
section
/-!
# A JMMS-type criterion, generic in the lamp group

Parts A, B1, B2, B3 of the Chornyi child (`Solutions/FAmenChild`, assembled in
`f-amenability-mission/solutions/Sol_isAmenable_F_of_isExtensivelyAmenableOn.lean`), with the
lamp group `ℤ` replaced by an arbitrary additive commutative group `L`.

* (A) A free action with an invariant finitely additive probability makes the group amenable.
* (B) Extensive amenability of `G ↷ Y ⊆ X` gives a finitely additive probability on
  `Set (X →₀ L)` invariant under the linear action of `G` and under translations supported
  in `Y`.
-/

open scoped ENNReal Pointwise

namespace FAmenHZ.Lib

variable {L : Type*} [AddCommGroup L]

/-! ## Part A -/


namespace PartA
open scoped ENNReal Pointwise

/-- The chosen representative of the orbit of `y`. -/
noncomputable def rep (G : Type*) {Y : Type*} [Group G] [MulAction G Y] (y : Y) : Y :=
  (Quotient.mk (MulAction.orbitRel G Y) y).out

lemma exists_smul_rep {G Y : Type*} [Group G] [MulAction G Y] (y : Y) :
    ∃ g : G, g • rep G y = y := by
  have h : rep G y ∈ MulAction.orbit G y := by
    have := Quotient.mk_out (s := MulAction.orbitRel G Y) y
    exact (MulAction.orbitRel_apply).1 this
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 h
  exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩

lemma rep_smul {G Y : Type*} [Group G] [MulAction G Y] (h : G) (y : Y) :
    rep G (h • y) = rep G y := by
  unfold rep
  congr 1
  exact Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit y h))

/-- The coordinate of `y`: the group element carrying the representative to `y`. -/
noncomputable def coord (G : Type*) {Y : Type*} [Group G] [MulAction G Y] (y : Y) : G :=
  (exists_smul_rep (G := G) y).choose

lemma coord_smul_rep {G Y : Type*} [Group G] [MulAction G Y] (y : Y) :
    coord G y • rep G y = y :=
  (exists_smul_rep (G := G) y).choose_spec

end PartA

/-! ## Part B1: integrating `[0,1]`-valued functions against a finitely additive probability -/

/-- `∑_{k < 2^n} 2^{-n} m {f ≥ (k+1)/2^n}`: the integral of `⌊2^n f⌋ / 2^n`. -/
noncomputable def layerSum {α : Type*} (m : Set α → ℝ≥0∞) (f : α → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n), (m {a | ((k + 1 : ℕ) : ℝ) / 2 ^ n ≤ f a}).toReal / 2 ^ n

/-- The integral: the supremum of the layer sums. -/
noncomputable def integ {α : Type*} (m : Set α → ℝ≥0∞) (f : α → ℝ) : ℝ := ⨆ n, layerSum m f n


namespace PartB1
open scoped ENNReal

open FAmenHZ.Lib

variable {α : Type*} {m : Set α → ℝ≥0∞}

/-! ### Elementary facts about a finitely additive probability -/

lemma fa_mono (hm : Garrido.IsFinitelyAdditiveMeasure m) {S T : Set α} (h : S ⊆ T) :
    m S ≤ m T := by
  have hd : Disjoint S (T \ S) := Set.disjoint_sdiff_right
  have := hm.2 S (T \ S) hd
  rw [Set.union_sdiff_cancel h] at this
  rw [this]
  exact le_self_add

lemma fa_le_one (hm : Garrido.IsFinitelyAdditiveMeasure m) (h1 : m Set.univ = 1) (S : Set α) :
    m S ≤ 1 := h1 ▸ fa_mono hm (Set.subset_univ S)

lemma fa_ne_top (hm : Garrido.IsFinitelyAdditiveMeasure m) (h1 : m Set.univ = 1) (S : Set α) :
    m S ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (fa_le_one hm h1 S)

lemma fa_union_le (hm : Garrido.IsFinitelyAdditiveMeasure m) (S T : Set α) :
    m (S ∪ T) ≤ m S + m T := by
  have hd : Disjoint S (T \ S) := Set.disjoint_sdiff_right
  have := hm.2 S (T \ S) hd
  rw [Set.union_sdiff_self] at this
  rw [this]
  gcongr
  exact fa_mono hm Set.sdiff_subset

lemma fa_toReal_union (hm : Garrido.IsFinitelyAdditiveMeasure m) (h1 : m Set.univ = 1)
    {S T : Set α} (h : Disjoint S T) :
    (m (S ∪ T)).toReal = (m S).toReal + (m T).toReal := by
  rw [hm.2 S T h, ENNReal.toReal_add (fa_ne_top hm h1 S) (fa_ne_top hm h1 T)]

lemma fa_toReal_mono (hm : Garrido.IsFinitelyAdditiveMeasure m) (h1 : m Set.univ = 1)
    {S T : Set α} (h : S ⊆ T) : (m S).toReal ≤ (m T).toReal :=
  ENNReal.toReal_mono (fa_ne_top hm h1 T) (fa_mono hm h)

lemma fa_toReal_le_one (hm : Garrido.IsFinitelyAdditiveMeasure m) (h1 : m Set.univ = 1)
    (S : Set α) : (m S).toReal ≤ 1 := by
  have := fa_toReal_mono hm h1 (Set.subset_univ S)
  rwa [h1, ENNReal.toReal_one] at this

/-! ### Bounds on the layer sums -/

lemma layerSum_nonneg (f : α → ℝ) (n : ℕ) : 0 ≤ layerSum m f n := by
  unfold layerSum
  exact Finset.sum_nonneg fun k _ => div_nonneg ENNReal.toReal_nonneg (by positivity)

lemma layerSum_le_one (hm : Garrido.IsFinitelyAdditiveMeasure m) (h1 : m Set.univ = 1)
    (f : α → ℝ) (n : ℕ) : layerSum m f n ≤ 1 := by
  unfold layerSum
  calc ∑ k ∈ Finset.range (2 ^ n), (m {a | ((k + 1 : ℕ) : ℝ) / 2 ^ n ≤ f a}).toReal / 2 ^ n
      ≤ ∑ _k ∈ Finset.range (2 ^ n), (1 : ℝ) / 2 ^ n := by
        gcongr with k
        exact fa_toReal_le_one hm h1 _
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        field_simp

lemma bddAbove_layerSum (hm : Garrido.IsFinitelyAdditiveMeasure m) (h1 : m Set.univ = 1)
    (f : α → ℝ) : BddAbove (Set.range (layerSum m f)) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact layerSum_le_one hm h1 f n⟩

/-! ### The four easy lemmas -/

theorem integ_indicator (hm : Garrido.IsFinitelyAdditiveMeasure m) (h1 : m Set.univ = 1)
    (S : Set α) : integ m (S.indicator 1) = (m S).toReal := by
  have key : ∀ n, layerSum m (S.indicator 1) n = (m S).toReal := by
    intro n
    unfold layerSum
    have hset : ∀ k ∈ Finset.range (2 ^ n),
        {a | ((k + 1 : ℕ) : ℝ) / 2 ^ n ≤ S.indicator 1 a} = S := by
      intro k hk
      have hk' : k + 1 ≤ 2 ^ n := Finset.mem_range.1 hk
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / 2 ^ n := by positivity
      have hle : ((k + 1 : ℕ) : ℝ) / 2 ^ n ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast hk'
      push_cast at hpos hle
      ext a
      by_cases ha : a ∈ S
      · simp [ha, hle]
      · simp [ha, hpos]
    rw [Finset.sum_congr rfl fun k hk => by rw [hset k hk], Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp
  unfold integ
  simp only [key, ciSup_const]

theorem integ_congr (hm : Garrido.IsFinitelyAdditiveMeasure m) (h1 : m Set.univ = 1)
    {f g : α → ℝ} (h : m {a | f a ≠ g a} = 0) : integ m f = integ m g := by
  have hle : ∀ (f g : α → ℝ), m {a | f a ≠ g a} = 0 → ∀ c : ℝ,
      m {a | c ≤ f a} ≤ m {a | c ≤ g a} := by
    intro f g h c
    calc m {a | c ≤ f a} ≤ m ({a | c ≤ g a} ∪ {a | f a ≠ g a}) := by
          apply fa_mono hm
          intro a ha
          by_cases hfg : f a = g a
          · left; simp only [Set.mem_ofPred_eq] at ha ⊢; rwa [← hfg]
          · right; exact hfg
      _ ≤ m {a | c ≤ g a} + m {a | f a ≠ g a} := fa_union_le hm _ _
      _ = m {a | c ≤ g a} := by rw [h, add_zero]
  have h' : m {a | g a ≠ f a} = 0 := by
    simpa only [ne_comm] using h
  have heq : ∀ c : ℝ, m {a | c ≤ f a} = m {a | c ≤ g a} := fun c =>
    le_antisymm (hle f g h c) (hle g f h' c)
  unfold integ layerSum
  simp only [heq]

theorem integ_comp_equiv (τ : α ≃ α) (hτ : ∀ S : Set α, m (τ '' S) = m S) (f : α → ℝ) :
    integ m (f ∘ τ) = integ m f := by
  have heq : ∀ c : ℝ, m {a | c ≤ (f ∘ τ) a} = m {a | c ≤ f a} := by
    intro c
    have : {a | c ≤ (f ∘ τ) a} = τ ⁻¹' {a | c ≤ f a} := rfl
    rw [this, ← hτ (τ ⁻¹' {a | c ≤ f a}), Equiv.image_preimage]
  unfold integ layerSum
  simp only [heq]

theorem integ_nonneg_le_one (hm : Garrido.IsFinitelyAdditiveMeasure m) (h1 : m Set.univ = 1)
    {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) : 0 ≤ integ m f ∧ integ m f ≤ 1 :=
  ⟨Real.iSup_nonneg fun n => layerSum_nonneg f n,
    Real.iSup_le (fun n => layerSum_le_one hm h1 f n) zero_le_one⟩

/-! ### `ℕ`-valued layer sums: the integral of a finitely-valued function -/

/-- `∑_{k<N} m{φ ≥ k+1}`: the integral of an `ℕ`-valued function `φ ≤ N`. -/
noncomputable def J (m : Set α → ℝ≥0∞) (φ : α → ℕ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (m {a | k + 1 ≤ φ a}).toReal

lemma J_mono (hm : Garrido.IsFinitelyAdditiveMeasure m) (h1 : m Set.univ = 1)
    {φ ψ : α → ℕ} (h : ∀ a, φ a ≤ ψ a) (N : ℕ) : J m φ N ≤ J m ψ N := by
  unfold J
  exact Finset.sum_le_sum fun k _ => fa_toReal_mono hm h1 fun a ha => le_trans ha (h a)

lemma J_extend (hm : Garrido.IsFinitelyAdditiveMeasure m) {φ : α → ℕ} {N : ℕ}
    (h : ∀ a, φ a ≤ N) (N' : ℕ) (hN' : N ≤ N') : J m φ N' = J m φ N := by
  induction N', hN' using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    unfold J at ih ⊢
    rw [Finset.sum_range_succ, ih]
    have : {a | n + 1 ≤ φ a} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact Nat.lt_succ_of_le ((h a).trans hn)
    rw [this, hm.1, ENNReal.toReal_zero, add_zero]

lemma sum_level (hm : Garrido.IsFinitelyAdditiveMeasure m) (h1 : m Set.univ = 1)
    (A : Set α) (φ : α → ℕ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (m {a | a ∈ A ∧ φ a = k}).toReal =
      (m {a | a ∈ A ∧ φ a < N}).toReal := by
  induction N with
  | zero => simp [hm.1]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ← fa_toReal_union hm h1]
    · congr 2
      ext a
      by_cases ha : a ∈ A <;> (simp [ha]; try omega)
    · rw [Set.disjoint_left]
      rintro a ⟨_, ha⟩ ⟨_, hb⟩
      omega

/-- Adding a `{0,1}`-valued function adds the measure of its support. -/
lemma J_add_le_one (hm : Garrido.IsFinitelyAdditiveMeasure m) (h1 : m Set.univ = 1)
    (φ χ : α → ℕ) (N : ℕ) (hχ : ∀ a, χ a ≤ 1) (h : ∀ a, φ a + χ a ≤ N) :
    J m (φ + χ) N = J m φ N + (m {a | 1 ≤ χ a}).toReal := by
  have hterm : ∀ k, (m {a | k + 1 ≤ (φ + χ) a}).toReal =
      (m {a | k + 1 ≤ φ a}).toReal + (m {a | a ∈ {a | 1 ≤ χ a} ∧ φ a = k}).toReal := by
    intro k
    rw [← fa_toReal_union hm h1]
    · congr 2
      ext a
      have := hχ a
      simp only [Pi.add_apply, Set.mem_ofPred_eq, Set.mem_union]
      omega
    · rw [Set.disjoint_left]
      rintro a ha ⟨hb, hc⟩
      simp only [Set.mem_ofPred_eq] at ha hb
      omega
  unfold J
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib, sum_level hm h1]
  congr 3
  ext a
  simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
  intro ha
  have := h a
  omega

lemma J_zero (hm : Garrido.IsFinitelyAdditiveMeasure m) (N : ℕ) : J m 0 N = 0 := by
  unfold J
  refine Finset.sum_eq_zero fun k _ => ?_
  have : {a : α | k + 1 ≤ (0 : α → ℕ) a} = ∅ := by
    ext a; simp
  rw [this, hm.1, ENNReal.toReal_zero]

/-- Additivity of `J` (induction on a bound for `ψ`). -/
lemma J_add (hm : Garrido.IsFinitelyAdditiveMeasure m) (h1 : m Set.univ = 1) (N : ℕ) :
    ∀ (M : ℕ) (φ ψ : α → ℕ), (∀ a, ψ a ≤ M) → (∀ a, φ a + ψ a ≤ N) →
      J m (φ + ψ) N = J m φ N + J m ψ N := by
  intro M
  induction M with
  | zero =>
    intro φ ψ hψ _
    have hψ0 : ψ = 0 := funext fun a => Nat.le_zero.1 (hψ a)
    subst hψ0
    rw [add_zero, J_zero hm, add_zero]
  | succ M ih =>
    intro φ ψ hψ h
    have hsplit : ψ = (fun a => min (ψ a) M) + (fun a => ψ a - M) :=
      funext fun a => by simp only [Pi.add_apply]; omega
    have hχ : ∀ a, (fun a => ψ a - M) a ≤ 1 := fun a => by
      have := hψ a; try dsimp only
      omega
    rw [hsplit, ← add_assoc, J_add_le_one hm h1 _ _ N hχ, ih φ _ (fun a => min_le_right _ _),
      J_add_le_one hm h1 _ _ N hχ]
    · ring
    all_goals
      intro a; have := h a; have := hψ a
      try dsimp only [Pi.add_apply]
      omega

/-! ### The layer sums through `J` -/

lemma layerSum_eq (f : α → ℝ) (n : ℕ) :
    layerSum m f n = J m (fun a => ⌊2 ^ n * f a⌋₊) (2 ^ n) / 2 ^ n := by
  unfold layerSum J
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 3
  ext a
  simp only [Set.mem_ofPred_eq]
  rw [← Nat.cast_succ, Nat.le_floor_iff' (Nat.succ_ne_zero k), div_le_iff₀ (by positivity),
    mul_comm]

lemma floor_le_pow {f : α → ℝ} (hf1 : ∀ a, f a ≤ 1) (n : ℕ) (a : α) :
    ⌊2 ^ n * f a⌋₊ ≤ 2 ^ n := by
  apply Nat.floor_le_of_le
  push_cast
  have : (0 : ℝ) < 2 ^ n := by positivity
  nlinarith [hf1 a]

lemma layerSum_mono (hm : Garrido.IsFinitelyAdditiveMeasure m) (h1 : m Set.univ = 1)
    {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) : Monotone (layerSum m f) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [layerSum_eq, layerSum_eq]
  set φ : α → ℕ := fun a => ⌊2 ^ n * f a⌋₊ with hφdef
  have hφ : ∀ a, φ a ≤ 2 ^ n := floor_le_pow hf1 n
  have h2 : ∀ a, (φ + φ) a ≤ ⌊2 ^ (n + 1) * f a⌋₊ := by
    intro a
    apply Nat.le_floor
    have := Nat.floor_le (show 0 ≤ (2 : ℝ) ^ n * f a by have := hf a; positivity)
    simp only [Pi.add_apply, hφdef]
    push_cast
    rw [pow_succ]
    linarith
  have key : 2 * J m φ (2 ^ n) ≤ J m (fun a => ⌊2 ^ (n + 1) * f a⌋₊) (2 ^ (n + 1)) := by
    calc 2 * J m φ (2 ^ n) = J m φ (2 ^ (n + 1)) + J m φ (2 ^ (n + 1)) := by
          rw [J_extend hm hφ (2 ^ (n + 1)) (Nat.pow_le_pow_right (by norm_num) (by omega))]
          ring
      _ = J m (φ + φ) (2 ^ (n + 1)) :=
          (J_add hm h1 _ (2 ^ n) φ φ hφ fun a => by have := hφ a; rw [pow_succ]; omega).symm
      _ ≤ _ := J_mono hm h1 h2 _
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_le_div_iff₀ hp (by positivity)]
  have e : J m φ (2 ^ n) * (2 : ℝ) ^ (n + 1) = 2 * J m φ (2 ^ n) * 2 ^ n := by
    rw [pow_succ]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right key hp.le

/-! ### Additivity -/

theorem integ_add (hm : Garrido.IsFinitelyAdditiveMeasure m) (h1 : m Set.univ = 1)
    {f g : α → ℝ} (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) (hfg : ∀ a, f a + g a ≤ 1) :
    integ m (f + g) = integ m f + integ m g := by
  have hfg0 : ∀ a, 0 ≤ (f + g) a := fun a => add_nonneg (hf a) (hg a)
  have hf1 : ∀ a, f a ≤ 1 := fun a => by linarith [hfg a, hg a]
  have hg1 : ∀ a, g a ≤ 1 := fun a => by linarith [hfg a, hf a]
  have hfg1 : ∀ a, (f + g) a ≤ 1 := hfg
  have tf := tendsto_atTop_ciSup (layerSum_mono hm h1 hf hf1) (bddAbove_layerSum hm h1 f)
  have tg := tendsto_atTop_ciSup (layerSum_mono hm h1 hg hg1) (bddAbove_layerSum hm h1 g)
  have tfg := tendsto_atTop_ciSup (layerSum_mono hm h1 hfg0 hfg1) (bddAbove_layerSum hm h1 (f + g))
  have hbound : ∀ n, layerSum m f n + layerSum m g n ≤ layerSum m (f + g) n ∧
      layerSum m (f + g) n ≤ layerSum m f n + layerSum m g n + (1 / 2) ^ n := by
    intro n
    rw [layerSum_eq, layerSum_eq, layerSum_eq]
    set φ : α → ℕ := fun a => ⌊2 ^ n * f a⌋₊ with hφdef
    set ψ : α → ℕ := fun a => ⌊2 ^ n * g a⌋₊ with hψdef
    set χ : α → ℕ := fun a => ⌊2 ^ n * (f + g) a⌋₊ with hχdef
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have hlow : ∀ a, (φ + ψ) a ≤ χ a := by
      intro a
      apply Nat.le_floor
      have := Nat.floor_le (show 0 ≤ (2 : ℝ) ^ n * f a by have := hf a; positivity)
      have := Nat.floor_le (show 0 ≤ (2 : ℝ) ^ n * g a by have := hg a; positivity)
      simp only [Pi.add_apply, hφdef, hψdef]
      push_cast
      linarith
    have hup : ∀ a, χ a ≤ (φ + ψ + 1) a := by
      intro a
      have hlt : χ a < φ a + ψ a + 2 := by
        apply (Nat.floor_lt (by have := hfg0 a; positivity)).2
        have := Nat.lt_floor_add_one ((2 : ℝ) ^ n * f a)
        have := Nat.lt_floor_add_one ((2 : ℝ) ^ n * g a)
        simp only [Pi.add_apply, hφdef, hψdef]
        push_cast
        linarith
      simp only [Pi.add_apply, Pi.one_apply]
      omega
    have hχ : ∀ a, χ a ≤ 2 ^ n := floor_le_pow hfg1 n
    have hφ : ∀ a, φ a ≤ 2 ^ n := floor_le_pow hf1 n
    have hφψ : ∀ a, φ a + ψ a ≤ 2 ^ n := fun a => le_trans (hlow a) (hχ a)
    have hadd := J_add hm h1 (2 ^ n) (2 ^ n) φ ψ (floor_le_pow hg1 n) hφψ
    have h_lower : J m φ (2 ^ n) + J m ψ (2 ^ n) ≤ J m χ (2 ^ n) :=
      hadd ▸ J_mono hm h1 hlow (2 ^ n)
    have h_upper : J m χ (2 ^ n) ≤ J m φ (2 ^ n) + J m ψ (2 ^ n) + 1 := by
      rw [← J_extend hm hχ (2 ^ n + 1) (by omega)]
      calc J m χ (2 ^ n + 1) ≤ J m (φ + ψ + 1) (2 ^ n + 1) := J_mono hm h1 hup _
        _ = J m (φ + ψ) (2 ^ n + 1) + (m {a | 1 ≤ (1 : α → ℕ) a}).toReal :=
            J_add_le_one hm h1 _ _ _ (fun a => le_refl _)
              (fun a => by have := hφψ a; simp only [Pi.add_apply, Pi.one_apply]; omega)
        _ ≤ J m (φ + ψ) (2 ^ n + 1) + 1 := by gcongr; exact fa_toReal_le_one hm h1 _
        _ = J m φ (2 ^ n) + J m ψ (2 ^ n) + 1 := by
            rw [J_extend hm (N := 2 ^ n) (fun a => by simpa only [Pi.add_apply] using hφψ a)
              (2 ^ n + 1) (by omega), hadd]
    rw [one_div_pow, ← add_div, ← add_div]
    exact ⟨div_le_div_of_nonneg_right h_lower hp.le, div_le_div_of_nonneg_right h_upper hp.le⟩
  have hd : Filter.Tendsto (fun n => layerSum m (f + g) n - (layerSum m f n + layerSum m g n))
      Filter.atTop (nhds 0) :=
    squeeze_zero (fun n => by linarith [(hbound n).1]) (fun n => by linarith [(hbound n).2])
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have := tendsto_nhds_unique (tfg.sub (tf.add tg)) hd
  unfold integ
  linarith

end PartB1

section B1
variable {α : Type*} {m : Set α → ℝ≥0∞}

alias integ_indicator := PartB1.integ_indicator

alias integ_add := PartB1.integ_add

alias integ_congr := PartB1.integ_congr

alias integ_comp_equiv := PartB1.integ_comp_equiv

alias integ_nonneg_le_one := PartB1.integ_nonneg_le_one

end B1

/-! ## Part B2: symmetric translation-invariant means on finitely supported `L`-functions -/


namespace PartB2
open scoped ENNReal Pointwise

end PartB2


namespace PartB2
open scoped ENNReal Pointwise
section B2
variable {X : Type*}

end B2

end PartB2

section B2
variable {X : Type*}

end B2

/-! ## Part B3: the mean on `X →₀ L` from extensive amenability -/


namespace PartB3
open scoped ENNReal Pointwise

lemma fam_mono {α : Type*} {m : Set α → ℝ≥0∞} (hm : Garrido.IsFinitelyAdditiveMeasure m)
    {s t : Set α} (hst : s ⊆ t) : m s ≤ m t := by
  have := hm.2 s (t \ s) disjoint_sdiff_self_right
  rw [Set.union_sdiff_cancel hst] at this
  rw [this]
  exact le_self_add

lemma fam_compl_eq_zero {α : Type*} {m : Set α → ℝ≥0∞}
    (hm : Garrido.IsFinitelyAdditiveMeasure m) (h1 : m Set.univ = 1) {s : Set α}
    (hs : m s = 1) : m sᶜ = 0 := by
  have := hm.2 s sᶜ disjoint_compl_right
  rw [Set.union_compl_self, h1, hs] at this
  have h' : (1 : ℝ≥0∞) + m sᶜ = 1 + 0 := by rw [← this, add_zero]
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 h'

end PartB3

end FAmenHZ.Lib

end
end

section
section
section
open scoped ENNReal Pointwise
namespace GermGroupoid.JN.PartA
open FAmenHZ.Lib FAmenHZ.Lib.PartA
/-!
# Part A: amenability bookkeeping

Transport of amenability along isomorphisms and injective homomorphisms, and JNdlS
Proposition 2.3: a group with an invariant mean on a set it acts on, all of whose stabilizers are
amenable, is amenable.
-/
theorem isAmenable_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hG : Garrido.IsAmenable G) : Garrido.IsAmenable H := by
  obtain ⟨m, hm, h1, hinv⟩ := hG
  refine ⟨fun S => m (e ⁻¹' S), ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa using hm.1
  · intro s t hst
    simpa [Set.preimage_union] using hm.2 _ _ (hst.preimage _)
  · simpa using h1
  · intro h S
    have : e ⁻¹' (h • S) = e.symm h • (e ⁻¹' S) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
      rw [map_mul, map_inv, MulEquiv.apply_symm_apply]
    simp only
    rw [this, hinv]

end GermGroupoid.JN.PartA
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN
/-!
# Blueprint: the Juschenko–Nekrashevych–de la Salle theorem, extensive amenability form

JMMS (arXiv:1503.04977) Theorem 6.5, from JNdlS (arXiv:1305.2637) Theorem 3.1. Every lemma below
is `sorry`; the main theorem `chk_isAmenable_of_isExtensivelyAmenableOn` is proved from them.

Proof outline (JNdlS §3.2 with recurrence replaced by extensive amenability):
* the lamp space `Lamp G 𝓗`: germs of `G` modulo right multiplication by germs in `𝓗`,
  as the quotient of `G × X` (the germ of `g` at `y`); `G` acts on the left; `base x` is the class
  of the identity germ at `x`, and `h • base x = base (h x)` exactly when the germ of `h` at `x`
  lies in `𝓗`;
* `FinSec`: functions `ψ : X → Lamp` with `ψ x = base x` for all but finitely many `x`, with `G`
  acting by `(h • ψ) x = h • ψ (h⁻¹ x)` (finite support is kept by condition (i));
* a `G`-invariant mean on `FinSec` (fiber means from amenable germ groups, symmetrised iterated
  products, integrated against the extensive-amenability mean);
* every stabilizer `G_ψ` is amenable (de Cornulier's induction over the support, then the germ
  filtration with kernel in `[[𝓗]]`);
* amenable action + amenable stabilizers ⇒ amenable group.
-/
/-! ## Part A: amenability bookkeeping -/
alias isAmenable_of_mulEquiv := GermGroupoid.JN.PartA.isAmenable_of_mulEquiv

end GermGroupoid.JN
end

section
open scoped ENNReal Pointwise
namespace GermGroupoid.JN.PartA
open FAmenHZ.Lib FAmenHZ.Lib.PartA
theorem isAmenable_of_injective {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) (hH : Garrido.IsAmenable H) : Garrido.IsAmenable G :=
  isAmenable_of_mulEquiv (MonoidHom.ofInjective hf).symm
    (Garrido.isAmenable_subgroup hH f.range)

end GermGroupoid.JN.PartA
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN
alias isAmenable_of_injective := GermGroupoid.JN.PartA.isAmenable_of_injective

end GermGroupoid.JN
end

section
open scoped ENNReal Pointwise
namespace GermGroupoid.JN.PartA
open FAmenHZ.Lib FAmenHZ.Lib.PartA
/-- JNdlS Proposition 2.3: an action with an invariant mean and amenable stabilizers. -/
theorem isAmenable_of_invariant_of_stabilizer {G Y : Type*} [Group G] [MulAction G Y]
    (m : Set Y → ℝ≥0∞) (hm : Garrido.IsFinitelyAdditiveMeasure m) (h1 : m Set.univ = 1)
    (hinv : Garrido.IsInvariant G m)
    (hstab : ∀ y : Y, Garrido.IsAmenable (MulAction.stabilizer G y)) :
    Garrido.IsAmenable G := by
  choose mr hmr hmr1 hmrinv using hstab
  have mr_ne_top : ∀ r (A : Set (MulAction.stabilizer G r)), mr r A ≠ ∞ := fun r A =>
    PartB1.fa_ne_top (hmr r) (hmr1 r) A
  have mr_le_one : ∀ r (A : Set (MulAction.stabilizer G r)), (mr r A).toReal ≤ 1 := fun r A =>
    PartB1.fa_toReal_le_one (hmr r) (hmr1 r) A
  -- the integrand
  let f : Set G → Y → ℝ := fun S y =>
    (mr (rep G y) {k : MulAction.stabilizer G (rep G y) | coord G y * (k : G) ∈ S}).toReal
  have f0 : ∀ S y, 0 ≤ f S y := fun _ _ => ENNReal.toReal_nonneg
  have f1 : ∀ S y, f S y ≤ 1 := fun _ _ => mr_le_one _ _
  have fadd : ∀ s t : Set G, Disjoint s t → f (s ∪ t) = f s + f t := by
    intro s t hst
    funext y
    simp only [f, Pi.add_apply]
    rw [← ENNReal.toReal_add (mr_ne_top _ _) (mr_ne_top _ _), ← (hmr _).2]
    · rfl
    · rw [Set.disjoint_left]
      intro k hk hk'
      exact Set.disjoint_left.1 hst hk hk'
  refine ⟨fun S => ENNReal.ofReal (integ m (f S)), ⟨?_, ?_⟩, ?_, ?_⟩
  · have h0 : f ∅ = (∅ : Set Y).indicator 1 := by
      funext y
      simp only [f, Set.mem_empty_iff_false, Set.ofPred_false, (hmr _).1, Set.indicator_empty]
      rfl
    simp only
    rw [h0, integ_indicator hm h1, hm.1]
    simp
  · intro s t hst
    have hle : ∀ y, f s y + f t y ≤ 1 := fun y => by
      have := f1 (s ∪ t) y
      rwa [fadd s t hst] at this
    simp only
    rw [fadd s t hst, integ_add hm h1 (f0 s) (f0 t) hle,
      ENNReal.ofReal_add (integ_nonneg_le_one hm h1 (f0 s) (f1 s)).1
        (integ_nonneg_le_one hm h1 (f0 t) (f1 t)).1]
  · have hu : f Set.univ = (Set.univ : Set Y).indicator 1 := by
      funext y
      simp only [f, Set.mem_univ, Set.ofPred_true, hmr1, Set.indicator_univ]
      rfl
    simp only
    rw [hu, integ_indicator hm h1, h1]
    simp
  · intro g S
    simp only
    congr 1
    let τ : Y ≃ Y := MulAction.toPerm g⁻¹
    have hτ : ∀ T : Set Y, m (τ '' T) = m T := fun T => hinv g⁻¹ T
    -- moving the representative-indexed mean along an equality of representatives
    have transport : ∀ (r r' : Y), r' = r → ∀ c : G,
        mr r' {k : MulAction.stabilizer G r' | c * (k : G) ∈ S} =
          mr r {k : MulAction.stabilizer G r | c * (k : G) ∈ S} := by
      rintro r _ rfl c; rfl
    have hfun : f (g • S) = f S ∘ τ := by
      funext y
      simp only [f, Function.comp_apply]
      congr 1
      have hy : τ y = g⁻¹ • y := rfl
      rw [hy, transport (rep G y) (rep G (g⁻¹ • y)) (rep_smul g⁻¹ y)]
      set r := rep G y
      set c := coord G y
      set c' := coord G (g⁻¹ • y)
      have hc : c • r = y := coord_smul_rep y
      have hc' : c' • r = g⁻¹ • y := by
        have := coord_smul_rep (G := G) (g⁻¹ • y)
        rwa [rep_smul] at this
      have hsmem : c'⁻¹ * g⁻¹ * c ∈ MulAction.stabilizer G r := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hc, ← hc', inv_smul_smul]
      set s : MulAction.stabilizer G r := ⟨_, hsmem⟩
      have hset : {k : MulAction.stabilizer G r | c * (k : G) ∈ g • S} =
          s⁻¹ • {k : MulAction.stabilizer G r | c' * (k : G) ∈ S} := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, inv_inv,
          Subgroup.coe_mul, s]
        constructor <;> intro hk <;> convert hk using 1 <;> group
      rw [hset, hmrinv]
    rw [hfun, integ_comp_equiv τ hτ]

end GermGroupoid.JN.PartA
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN
alias isAmenable_of_invariant_of_stabilizer := GermGroupoid.JN.PartA.isAmenable_of_invariant_of_stabilizer

end GermGroupoid.JN
end

section
open scoped ENNReal Pointwise
namespace GermGroupoid.JN.PartB
open FAmenHZ.Lib
/-!
# Part B: extensive amenability is hereditary

Restriction of an extensively amenable action to a subgroup, and the invariant mean on an orbit
`O = G v` (`v ∈ Y`) obtained by averaging the uniform measures on `E ∩ O` against the mean of the
definition.
-/
theorem isExtensivelyAmenableOn_subgroup {G X : Type*} [Group G] [MulAction G X] {Y : Set X}
    (h : ThompsonAmenability.IsExtensivelyAmenableOn G X Y) (K : Subgroup G) :
    ThompsonAmenability.IsExtensivelyAmenableOn K X Y := by
  obtain ⟨m, hm, hY, h1, hinv, hfull⟩ := h
  exact ⟨m, hm, hY, h1, fun g S => hinv (g : G) S, hfull⟩

end GermGroupoid.JN.PartB
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN
/-! ## Part B: extensive amenability is hereditary -/
alias isExtensivelyAmenableOn_subgroup := GermGroupoid.JN.PartB.isExtensivelyAmenableOn_subgroup

end GermGroupoid.JN
end

section
open scoped ENNReal Pointwise
namespace GermGroupoid.JN.PartB
open FAmenHZ.Lib
open Classical in
/-- The points of `E` lying in the orbit `O`. -/
noncomputable def inOrbit {G X : Type*} [Group G] [MulAction G X] (v : X) (E : Finset X) :
    Finset (MulAction.orbit G v) :=
  E.subtype (· ∈ MulAction.orbit G v)

open Classical in
/-- The proportion of `E ∩ O` lying in `A` (`0` when `E ∩ O = ∅`). -/
noncomputable def frac {G X : Type*} [Group G] [MulAction G X] (v : X)
    (A : Set (MulAction.orbit G v)) (E : Finset X) : ℝ :=
  (((inOrbit (G := G) v E).filter (· ∈ A)).card : ℝ) / ((inOrbit (G := G) v E).card : ℝ)

open Classical in
lemma card_filter_map {G X : Type*} [Group G] [MulAction G X] (v : X) (g : G)
    (A : Set (MulAction.orbit G v)) (E : Finset X) :
    ((inOrbit (G := G) v (E.map (MulAction.toPerm g⁻¹ : Equiv.Perm X).toEmbedding)).filter
        (· ∈ A)).card = ((inOrbit (G := G) v E).filter (· ∈ g • A)).card := by
  refine Finset.card_bij' (fun x _ => g • x) (fun x _ => g⁻¹ • x) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [inOrbit, Finset.mem_filter, Finset.mem_subtype, Finset.mem_map_equiv] at hx ⊢
    refine ⟨?_, Set.smul_mem_smul_set hx.2⟩
    have := hx.1
    simpa [MulAction.orbit.coe_smul] using this
  · intro x hx
    simp only [inOrbit, Finset.mem_filter, Finset.mem_subtype, Finset.mem_map_equiv] at hx ⊢
    refine ⟨?_, ?_⟩
    · simpa [MulAction.orbit.coe_smul] using hx.1
    · exact (Set.mem_smul_set_iff_inv_smul_mem).1 hx.2
  · intro x _; simp
  · intro x _; simp

lemma frac_smul {G X : Type*} [Group G] [MulAction G X] (v : X) (g : G)
    (A : Set (MulAction.orbit G v)) (E : Finset X) :
    frac (G := G) v (g • A) E =
      frac (G := G) v A (E.map (MulAction.toPerm g⁻¹ : Equiv.Perm X).toEmbedding) := by
  classical
  unfold frac
  have h1 := card_filter_map (G := G) v g A E
  have h2 := card_filter_map (G := G) v g Set.univ E
  simp only [Set.mem_univ, Finset.filter_true, Set.smul_set_univ] at h2
  rw [h1, h2]

theorem exists_orbit_mean {G X : Type*} [Group G] [MulAction G X] {Y : Set X}
    (h : ThompsonAmenability.IsExtensivelyAmenableOn G X Y) {v : X} (hv : v ∈ Y) :
    ∃ m : Set (MulAction.orbit G v) → ℝ≥0∞, Garrido.IsFinitelyAdditiveMeasure m ∧
      m Set.univ = 1 ∧ Garrido.IsInvariant G m := by
  classical
  obtain ⟨m, hm, -, h1, hinv, hfull⟩ := h
  have f0 : ∀ A E, 0 ≤ frac (G := G) v A E := fun A E => by unfold frac; positivity
  have f1 : ∀ A E, frac (G := G) v A E ≤ 1 := fun A E => by
    unfold frac
    exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
  have fadd : ∀ s t : Set (MulAction.orbit G v), Disjoint s t →
      frac (G := G) v (s ∪ t) = frac (G := G) v s + frac (G := G) v t := by
    intro s t hst
    funext E
    simp only [frac, Pi.add_apply]
    rw [← add_div]
    congr 1
    rw [← Nat.cast_add, ← Finset.card_union_of_disjoint]
    · congr 2
      ext x
      simp [Finset.mem_filter, Finset.mem_union, Set.mem_union, and_or_left]
    · rw [Finset.disjoint_left]
      intro x hx hx'
      exact Set.disjoint_left.1 hst (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hx').2
  -- the null set where `E` misses `v`
  have hnull : m {E : Finset X | {v} ⊆ E}ᶜ = 0 :=
    PartB3.fam_compl_eq_zero hm h1 (hfull {v} (by simpa using hv))
  refine ⟨fun A => ENNReal.ofReal (integ m (frac (G := G) v A)), ⟨?_, ?_⟩, ?_, ?_⟩
  · have h0 : frac (G := G) v ∅ = (∅ : Set (Finset X)).indicator 1 := by
      funext E
      simp [frac]
    simp only
    rw [h0, integ_indicator hm h1, hm.1]
    simp
  · intro s t hst
    have hle : ∀ E, frac (G := G) v s E + frac (G := G) v t E ≤ 1 := fun E => by
      have := f1 (s ∪ t) E
      rwa [fadd s t hst] at this
    simp only
    rw [fadd s t hst, integ_add hm h1 (f0 s) (f0 t) hle,
      ENNReal.ofReal_add (integ_nonneg_le_one hm h1 (f0 s) (f1 s)).1
        (integ_nonneg_le_one hm h1 (f0 t) (f1 t)).1]
  · have hu : integ m (frac (G := G) v Set.univ) =
        integ m ((Set.univ : Set (Finset X)).indicator 1) := by
      apply integ_congr hm h1
      have hsub : {E | frac (G := G) v Set.univ E ≠ (Set.univ : Set (Finset X)).indicator 1 E}
          ⊆ {E : Finset X | {v} ⊆ E}ᶜ := by
        intro E hE hvE
        apply hE
        have hvE' : v ∈ E := by simpa using hvE
        have hne : (inOrbit (G := G) v E).card ≠ 0 := by
          rw [Finset.card_ne_zero]
          exact ⟨⟨v, MulAction.mem_orbit_self v⟩, by simp [inOrbit, hvE']⟩
        simp only [frac, Set.mem_univ, Finset.filter_true, Set.indicator_univ, Pi.one_apply]
        exact div_self (by exact_mod_cast hne)
      exact le_antisymm (hnull ▸ PartB3.fam_mono hm hsub) bot_le
    simp only
    rw [hu, integ_indicator hm h1, h1]
    simp
  · intro g A
    simp only
    congr 1
    let τ : Finset X ≃ Finset X := (MulAction.toPerm g⁻¹ : Equiv.Perm X).finsetCongr
    have hτ : ∀ T : Set (Finset X), m (τ '' T) = m T := fun T => hinv g⁻¹ T
    have hfun : frac (G := G) v (g • A) = frac (G := G) v A ∘ τ := by
      funext E
      exact frac_smul v g A E
    rw [hfun, integ_comp_equiv τ hτ]

end GermGroupoid.JN.PartB
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN
alias exists_orbit_mean := GermGroupoid.JN.PartB.exists_orbit_mean

end GermGroupoid.JN
end

section
open scoped ENNReal Pointwise
namespace GermGroupoid.JN.PartC
/-- One step of de Cornulier's induction: if `K'` acts on the orbit of `v` with an invariant mean,
and the conjugate `k⁻¹ s k` of every stabilizer element `s` of `k • v` lies in an amenable `L`,
then `K'` is amenable. -/
theorem step {G X : Type*} [Group G] [MulAction G X] {Y : Set X}
    (h : ThompsonAmenability.IsExtensivelyAmenableOn G X Y) {v : X} (hv : v ∈ Y)
    (K' L : Subgroup G) (hL : Garrido.IsAmenable L)
    (hmap : ∀ k ∈ K', ∀ s ∈ K', s • (k • v) = k • v → k⁻¹ * s * k ∈ L) :
    Garrido.IsAmenable K' := by
  obtain ⟨m, hm, hm1, hinv⟩ :=
    GermGroupoid.JN.exists_orbit_mean (GermGroupoid.JN.isExtensivelyAmenableOn_subgroup h K') hv
  refine GermGroupoid.JN.isAmenable_of_invariant_of_stabilizer m hm hm1 hinv ?_
  intro y
  obtain ⟨k, hk⟩ := y.2
  let f : MulAction.stabilizer K' y →* L :=
    { toFun := fun s => ⟨(k : G)⁻¹ * ((s : K') : G) * (k : G), by
        apply hmap _ k.2 _ (s : K').2
        have hs : (s : K') • y = y := s.2
        have hs' := congrArg Subtype.val hs
        have hk' : (k : G) • v = (y : X) := hk
        rw [hk']
        exact hs'⟩
      map_one' := by ext; simp
      map_mul' := by intro a b; ext; simp [mul_assoc] }
  refine GermGroupoid.JN.isAmenable_of_injective f ?_ hL
  intro a b hab
  have := congrArg (fun z : L => (z : G)) hab
  simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, mul_left_inj, mul_right_inj] at this
  exact Subtype.ext (Subtype.ext this)

theorem isAmenable_of_isAmenable_inf_fixingSubgroup {G X : Type*} [Group G] [MulAction G X]
    {Y : Set X} (h : ThompsonAmenability.IsExtensivelyAmenableOn G X Y) (F : Finset X)
    (hF : (F : Set X) ⊆ Y) (K : Subgroup G)
    (hK : Garrido.IsAmenable (K ⊓ fixingSubgroup G (F : Set X) : Subgroup G)) :
    Garrido.IsAmenable K := by
  classical
  induction F using Finset.induction_on generalizing K with
  | empty =>
    have : (K ⊓ fixingSubgroup G ((∅ : Finset X) : Set X) : Subgroup G) = K := by
      ext g; simp
    rw [this] at hK; exact hK
  | insert v F' _ ih =>
    have hv : v ∈ Y := hF (by simp)
    have hF' : (F' : Set X) ⊆ Y := fun x hx => hF (by simp [hx])
    apply ih hF' K
    apply step h hv _ _ hK
    intro k hk s hs hsk
    simp only [Subgroup.mem_inf, mem_fixingSubgroup_iff] at hk hs ⊢
    refine ⟨K.mul_mem (K.mul_mem (K.inv_mem hk.1) hs.1) hk.1, ?_⟩
    intro w hw
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hw
    rcases hw with rfl | hw
    · rw [mul_smul, mul_smul, hsk, inv_smul_smul]
    · rw [mul_smul, mul_smul, hk.2 w hw, hs.2 w hw, inv_smul_eq_iff, hk.2 w hw]

end GermGroupoid.JN.PartC
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN
/-! ## Part C: de Cornulier's induction over a finite set -/
alias isAmenable_of_isAmenable_inf_fixingSubgroup := GermGroupoid.JN.PartC.isAmenable_of_isAmenable_inf_fixingSubgroup

end GermGroupoid.JN
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN.PartD
variable {X : Type*} [TopologicalSpace X]
/-!
# Part D: the germ filtration

Induction on the finite set `F`: the germ at the new point `y` gives a homomorphism
`K → GermGroup G y` (using `hfix`); its kernel is handled by the induction hypothesis and its image
is a subgroup of an amenable group.
-/
/-- The germ homomorphism at a point `y` fixed by every element of `K`. -/
def germHom (G : Subgroup (X ≃ₜ X)) (K : Subgroup G) (y : X)
    (hy : ∀ k ∈ K, ((k : G) : X ≃ₜ X) y = y) : K →* GermGroup G y :=
  (QuotientGroup.mk' (germKernel G y)).comp
    { toFun := fun k => ⟨(k : G), hy k k.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

theorem isAmenable_of_germs_fixing (G : Subgroup (X ≃ₜ X)) (𝓗 : StructureGroupoid X)
    (h2 : ∀ x, Garrido.IsAmenable (GermGroup G x)) (h4 : Garrido.IsAmenable ((fullGroup 𝓗).comap G.subtype))
    (K : Subgroup G) (F : Finset X) (hfix : ∀ k ∈ K, ∀ y ∈ F, ((k : G) : X ≃ₜ X) y = y)
    (hker : ∀ k ∈ K, (∀ y ∈ F, ∀ᶠ z in 𝓝 y, ((k : G) : X ≃ₜ X) z = z) →
      ((k : G) : X ≃ₜ X) ∈ fullGroup 𝓗) :
    Garrido.IsAmenable K := by
  classical
  induction F using Finset.induction_on generalizing K with
  | empty =>
    let f : K →* (fullGroup 𝓗).comap G.subtype :=
      { toFun := fun k => ⟨(k : G), hker k k.2 (by simp)⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    refine GermGroupoid.JN.isAmenable_of_injective f ?_ h4
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun z : (fullGroup 𝓗).comap G.subtype => (z : G)) hab
  | insert y F' hyF ih =>
    have hy : ∀ k ∈ K, ((k : G) : X ≃ₜ X) y = y := fun k hk => hfix k hk y (by simp)
    set φ := germHom G K y hy
    -- the kernel, as a subgroup of `G`
    let K' : Subgroup G := φ.ker.map K.subtype
    have memK' : ∀ g : G, g ∈ K' ↔ ∃ hg : g ∈ K, (⟨g, hg⟩ : K) ∈ φ.ker := by
      intro g
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k.2, hk⟩
      · rintro ⟨hg, hk⟩
        exact ⟨_, hk, rfl⟩
    have memKer : ∀ k : K, k ∈ φ.ker ↔ ∀ᶠ z in 𝓝 y, ((k : G) : X ≃ₜ X) z = z := by
      intro k
      rw [MonoidHom.mem_ker]
      show (QuotientGroup.mk _ : GermGroup G y) = 1 ↔ _
      rw [QuotientGroup.eq_one_iff]
      rfl
    have hK' : Garrido.IsAmenable K' := by
      refine ih K' (fun k hk z hz => ?_) (fun k hk hev => ?_)
      · obtain ⟨hkK, -⟩ := (memK' k).1 hk
        exact hfix k hkK z (by simp [hz])
      · obtain ⟨hkK, hker'⟩ := (memK' k).1 hk
        refine hker k hkK fun z hz => ?_
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact (memKer _).1 hker'
        · exact hev z hz
    have hker_am : Garrido.IsAmenable φ.ker :=
      GermGroupoid.JN.isAmenable_of_mulEquiv
        (Subgroup.equivMapOfInjective φ.ker K.subtype K.subtype_injective).symm hK'
    have hQ : Garrido.IsAmenable (K ⧸ φ.ker) :=
      GermGroupoid.JN.isAmenable_of_mulEquiv
        (QuotientGroup.quotientKerEquivRange φ).symm
        (Garrido.isAmenable_subgroup (h2 y) φ.range)
    exact Garrido.isAmenable_of_isAmenable_of_isAmenable_quotient φ.ker hker_am hQ

end GermGroupoid.JN.PartD
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN
variable {X : Type*} [TopologicalSpace X]
/-! ## Part D: the germ filtration -/
alias isAmenable_of_germs_fixing := GermGroupoid.JN.PartD.isAmenable_of_germs_fixing

end GermGroupoid.JN
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN.PartE
open GermGroupoid GermGroupoid.JN
variable {X : Type*} [TopologicalSpace X]
/-!
# Part E: germ calculus and the lamp space
-/
theorem germMem_one (𝓗 : StructureGroupoid X) (x : X) : GermMem 𝓗 1 x :=
  ⟨OpenPartialHomeomorph.refl X, 𝓗.id_mem, by simp, Filter.Eventually.of_forall fun _ => rfl⟩

end GermGroupoid.JN.PartE
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN
variable {X : Type*} [TopologicalSpace X]
/-! ## Part E: germ calculus and the lamp space -/

end GermGroupoid.JN
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN.PartE
open GermGroupoid GermGroupoid.JN
variable {X : Type*} [TopologicalSpace X]
theorem germMem_mul {𝓗 : StructureGroupoid X} {f g : X ≃ₜ X} {x : X}
    (hf : GermMem 𝓗 f (g x)) (hg : GermMem 𝓗 g x) : GermMem 𝓗 (f * g) x := by
  obtain ⟨e₂, he₂, hx₂, hg₂⟩ := hg
  obtain ⟨e₁, he₁, hx₁, hf₁⟩ := hf
  have hgx : g x = e₂ x := hg₂.self_of_nhds
  refine ⟨e₂.trans e₁, 𝓗.trans he₂ he₁, ?_, ?_⟩
  · simp only [OpenPartialHomeomorph.trans_source, Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨hx₂, hgx ▸ hx₁⟩
  · have hcont : Filter.Tendsto g (𝓝 x) (𝓝 (g x)) := g.continuous.tendsto x
    filter_upwards [hg₂, hcont.eventually hf₁] with y hy hfy
    change f (g y) = e₁ (e₂ y)
    rw [hfy, hy]

end GermGroupoid.JN.PartE
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN
variable {X : Type*} [TopologicalSpace X]

end GermGroupoid.JN
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN.PartE
open GermGroupoid GermGroupoid.JN
variable {X : Type*} [TopologicalSpace X]
theorem germMem_inv {𝓗 : StructureGroupoid X} {f : X ≃ₜ X} {x : X}
    (hf : GermMem 𝓗 f x) : GermMem 𝓗 f⁻¹ (f x) := by
  obtain ⟨e, he, hxe, hfe⟩ := hf
  have hfx : f x = e x := hfe.self_of_nhds
  refine ⟨e.symm, 𝓗.symm he, ?_, ?_⟩
  · simp only [OpenPartialHomeomorph.symm_source]
    rw [hfx]
    exact e.map_source hxe
  · have hU : {y | f y = e y} ∩ e.source ∈ 𝓝 x :=
      Filter.inter_mem hfe (e.open_source.mem_nhds hxe)
    have hV : f '' ({y | f y = e y} ∩ e.source) ∈ 𝓝 (f x) :=
      f.isOpenMap.image_mem_nhds hU
    filter_upwards [hV] with z hz
    obtain ⟨y, ⟨hy, hys⟩, rfl⟩ := hz
    show f.symm (f y) = e.symm (f y)
    rw [Homeomorph.symm_apply_apply, show f y = e y from hy, e.left_inv hys]

end GermGroupoid.JN.PartE
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN
variable {X : Type*} [TopologicalSpace X]

end GermGroupoid.JN
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN.PartE
open GermGroupoid GermGroupoid.JN
variable {X : Type*} [TopologicalSpace X]
theorem germMem_of_eventually_id {𝓗 : StructureGroupoid X} {f : X ≃ₜ X} {x : X}
    (hf : ∀ᶠ y in 𝓝 x, f y = y) : GermMem 𝓗 f x :=
  ⟨OpenPartialHomeomorph.refl X, 𝓗.id_mem, by simp, hf⟩

end GermGroupoid.JN.PartE
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN
variable {X : Type*} [TopologicalSpace X]
alias germMem_of_eventually_id := GermGroupoid.JN.PartE.germMem_of_eventually_id

end GermGroupoid.JN
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN
variable {X : Type*} [TopologicalSpace X]
variable (G : Subgroup (X ≃ₜ X)) (𝓗 : StructureGroupoid X)
/-- Two germs `(g, y)` and `(g', y')` of `G` (from `y` to `g y`) are equivalent when they have the
same target and `(g', y')⁻¹ (g, y)`, the germ of `g'⁻¹ g` at `y`, lies in `𝓗`. -/
def lampRel (p q : G × X) : Prop :=
  ((p.1 : G) : X ≃ₜ X) p.2 = ((q.1 : G) : X ≃ₜ X) q.2 ∧
    GermMem 𝓗 (((q.1 : G) : X ≃ₜ X)⁻¹ * ((p.1 : G) : X ≃ₜ X)) p.2

end GermGroupoid.JN
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN.PartE
open GermGroupoid GermGroupoid.JN
variable {X : Type*} [TopologicalSpace X]
variable (G : Subgroup (X ≃ₜ X)) (𝓗 : StructureGroupoid X)
theorem lampRel_equivalence : Equivalence (lampRel G 𝓗) := by
  refine ⟨fun p => ⟨rfl, ?_⟩, fun {p q} hpq => ⟨hpq.1.symm, ?_⟩, fun {p q r} hpq hqr =>
    ⟨hpq.1.trans hqr.1, ?_⟩⟩
  · show GermMem 𝓗 (((p.1 : G) : X ≃ₜ X)⁻¹ * ((p.1 : G) : X ≃ₜ X)) p.2
    rw [inv_mul_cancel]; exact germMem_one 𝓗 _
  · have h := germMem_inv hpq.2
    have e : (((q.1 : G) : X ≃ₜ X)⁻¹ * ((p.1 : G) : X ≃ₜ X)) p.2 = q.2 := by
      change ((q.1 : G) : X ≃ₜ X).symm (((p.1 : G) : X ≃ₜ X) p.2) = _
      rw [hpq.1]; exact Homeomorph.symm_apply_apply _ _
    rw [e] at h
    convert h using 1
    group
  · have e : (((q.1 : G) : X ≃ₜ X)⁻¹ * ((p.1 : G) : X ≃ₜ X)) p.2 = q.2 := by
      change ((q.1 : G) : X ≃ₜ X).symm (((p.1 : G) : X ≃ₜ X) p.2) = _
      rw [hpq.1]; exact Homeomorph.symm_apply_apply _ _
    have h := germMem_mul (e ▸ hqr.2) hpq.2
    convert h using 1
    group

end GermGroupoid.JN.PartE
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN
variable {X : Type*} [TopologicalSpace X]
variable (G : Subgroup (X ≃ₜ X)) (𝓗 : StructureGroupoid X)
alias lampRel_equivalence := GermGroupoid.JN.PartE.lampRel_equivalence

/-- The setoid of `lampRel`. -/
def lampSetoid : Setoid (G × X) := ⟨lampRel G 𝓗, lampRel_equivalence G 𝓗⟩

/-- The lamp space: germs of `G` modulo right multiplication by germs in `𝓗`. -/
def Lamp : Type _ := Quotient (lampSetoid G 𝓗)

end GermGroupoid.JN
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN.PartE
open GermGroupoid GermGroupoid.JN
variable {X : Type*} [TopologicalSpace X]
variable (G : Subgroup (X ≃ₜ X)) (𝓗 : StructureGroupoid X)
theorem lampRel_smul (h : G) {p q : G × X} (hpq : lampRel G 𝓗 p q) :
    lampRel G 𝓗 (h * p.1, p.2) (h * q.1, q.2) := by
  refine ⟨?_, ?_⟩
  · change ((h : G) : X ≃ₜ X) (((p.1 : G) : X ≃ₜ X) p.2) =
      ((h : G) : X ≃ₜ X) (((q.1 : G) : X ≃ₜ X) q.2)
    rw [hpq.1]
  · convert hpq.2 using 1
    simp only [Subgroup.coe_mul]
    group

end GermGroupoid.JN.PartE
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN
variable {X : Type*} [TopologicalSpace X]
variable (G : Subgroup (X ≃ₜ X)) (𝓗 : StructureGroupoid X)
alias lampRel_smul := GermGroupoid.JN.PartE.lampRel_smul

noncomputable instance lampAction : MulAction G (Lamp G 𝓗) where
  smul h := Quotient.map (fun p : G × X => (h * p.1, p.2)) fun _ _ hpq => lampRel_smul G 𝓗 h hpq
  one_smul z := by
    induction z using Quotient.inductionOn with
    | h p => exact congrArg (Quotient.mk _) (by simp)
  mul_smul a b z := by
    induction z using Quotient.inductionOn with
    | h p => exact congrArg (Quotient.mk _) (by simp [mul_assoc])

/-- The class of the identity germ at `x`. -/
def base (x : X) : Lamp G 𝓗 := Quotient.mk (lampSetoid G 𝓗) (1, x)

end GermGroupoid.JN
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN.PartE
open GermGroupoid GermGroupoid.JN
variable {X : Type*} [TopologicalSpace X]
variable (G : Subgroup (X ≃ₜ X)) (𝓗 : StructureGroupoid X)
theorem smul_base_eq_iff (h : G) (x : X) :
    h • base G 𝓗 x = base G 𝓗 (((h : G) : X ≃ₜ X) x) ↔ GermMem 𝓗 ((h : G) : X ≃ₜ X) x := by
  change Quotient.mk (lampSetoid G 𝓗) (h * 1, x) = Quotient.mk (lampSetoid G 𝓗) (1, _) ↔ _
  rw [Quotient.eq]
  change lampRel G 𝓗 _ _ ↔ _
  simp [lampRel]

end GermGroupoid.JN.PartE
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN
variable {X : Type*} [TopologicalSpace X]
variable (G : Subgroup (X ≃ₜ X)) (𝓗 : StructureGroupoid X)
alias smul_base_eq_iff := GermGroupoid.JN.PartE.smul_base_eq_iff

/-- Condition (i) of the theorem. -/
abbrev CondOne : Prop := ∀ g ∈ G, {x | ¬ GermMem 𝓗 g x}.Finite

/-- The sections `ψ : X → Lamp` equal to `base` off a finite set. -/
def FinSec (_h1 : CondOne G 𝓗) : Type _ :=
  {ψ : X → Lamp G 𝓗 // {x | ψ x ≠ base G 𝓗 x}.Finite}

end GermGroupoid.JN
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN.PartE
open GermGroupoid GermGroupoid.JN
variable {X : Type*} [TopologicalSpace X]
variable (G : Subgroup (X ≃ₜ X)) (𝓗 : StructureGroupoid X)
theorem finSec_smul_finite (h1 : CondOne G 𝓗) (h : G) (ψ : X → Lamp G 𝓗)
    (hψ : {x | ψ x ≠ base G 𝓗 x}.Finite) :
    {x | h • ψ ((h⁻¹ : G) • x) ≠ base G 𝓗 x}.Finite := by
  refine ((hψ.union (h1 _ h.2)).image ((h : G) : X ≃ₜ X)).subset ?_
  intro x hx
  refine ⟨(h⁻¹ : G) • x, ?_, ?_⟩
  · by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
    apply hx
    rw [hc.1, (smul_base_eq_iff G 𝓗 h _).2 hc.2]
    congr 1
    exact smul_inv_smul h x
  · exact smul_inv_smul h x

end GermGroupoid.JN.PartE
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN
variable {X : Type*} [TopologicalSpace X]
variable (G : Subgroup (X ≃ₜ X)) (𝓗 : StructureGroupoid X)
alias finSec_smul_finite := GermGroupoid.JN.PartE.finSec_smul_finite

noncomputable instance finSecAction (h1 : CondOne G 𝓗) : MulAction G (FinSec G 𝓗 h1) where
  smul h ψ := ⟨fun x => h • ψ.1 ((h⁻¹ : G) • x), finSec_smul_finite G 𝓗 h1 h ψ.1 ψ.2⟩
  one_smul ψ := Subtype.ext (funext fun x =>
    show (1 : G) • ψ.1 ((1 : G)⁻¹ • x) = ψ.1 x by simp)
  mul_smul a b ψ := Subtype.ext (funext fun x =>
    show (a * b) • ψ.1 ((a * b)⁻¹ • x) = a • (b • ψ.1 (b⁻¹ • (a⁻¹ • x))) by
      rw [mul_inv_rev, mul_smul, mul_smul])

theorem finSec_smul_apply (h1 : CondOne G 𝓗) (h : G) (ψ : FinSec G 𝓗 h1) (x : X) :
    (h • ψ).1 x = h • ψ.1 ((h⁻¹ : G) • x) := rfl

end GermGroupoid.JN
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN.PartF
open GermGroupoid GermGroupoid.JN FAmenHZ.Lib.PartA
variable {X : Type*} [TopologicalSpace X]
variable (G : Subgroup (X ≃ₜ X)) (𝓗 : StructureGroupoid X)
/-!
# Part F: fiber means from amenable germ groups

For each `r : X`, a left-invariant mean `m_r` on the germ group `GermGroup G r` is pushed to the
lamp space along `γ ↦ γ ⋆ base r` (`[k] ↦ ⟦(k, r)⟧`); the resulting mean `λ_r` is invariant under
the stabilizer of `r`. It is transported along the orbit by the coordinates of Lib's `PartA`:
`λ_x(S) = λ_{rep x}((coord x)⁻¹ • S)`.
-/
/-- `γ ⋆ base r`: the lamp `⟦(k, r)⟧` for a representative `k` of the germ `γ` at `r`. -/
noncomputable def germLamp (r : X) : GermGroup G r → Lamp G 𝓗 :=
  Quotient.lift (fun k : MulAction.stabilizer G r => Quotient.mk (lampSetoid G 𝓗) ((k : G), r))
    (by
      intro a b hab
      apply Quotient.sound
      replace hab : a⁻¹ * b ∈ germKernel G r := QuotientGroup.leftRel_apply.1 hab
      refine ⟨?_, ?_⟩
      · change ((a : G) : X ≃ₜ X) r = ((b : G) : X ≃ₜ X) r
        have ha : ((a : G) : X ≃ₜ X) r = r := a.2
        have hb : ((b : G) : X ≃ₜ X) r = r := b.2
        rw [ha, hb]
      · apply germMem_of_eventually_id
        have hk' : ∀ᶠ y in 𝓝 r,
            (((a⁻¹ * b : MulAction.stabilizer G r)⁻¹ : MulAction.stabilizer G r) :
              X ≃ₜ X) y = y :=
          (germKernel G r).inv_mem hab
        filter_upwards [hk'] with y hy
        convert hy using 2
        simp)

theorem germLamp_mul (r : X) (s : MulAction.stabilizer G r) (γ : GermGroup G r) :
    germLamp G 𝓗 r ((QuotientGroup.mk s : GermGroup G r) * γ) = (s : G) • germLamp G 𝓗 r γ := by
  induction γ using QuotientGroup.induction_on with
  | H k => rfl

/-- The chosen invariant mean on the germ group at `r`. -/
noncomputable def germMean (h2 : ∀ x, Garrido.IsAmenable (GermGroup G x)) (r : X) :
    Set (GermGroup G r) → ℝ≥0∞ :=
  (h2 r).choose

/-- The fiber mean at `r`, invariant under the stabilizer of `r`. -/
noncomputable def lamR (h2 : ∀ x, Garrido.IsAmenable (GermGroup G x)) (r : X)
    (S : Set (Lamp G 𝓗)) : ℝ≥0∞ :=
  germMean G h2 r (germLamp G 𝓗 r ⁻¹' S)

theorem lamR_fa (h2 : ∀ x, Garrido.IsAmenable (GermGroup G x)) (r : X) :
    Garrido.IsFinitelyAdditiveMeasure (lamR G 𝓗 h2 r) ∧ lamR G 𝓗 h2 r Set.univ = 1 := by
  obtain ⟨⟨h0, hadd⟩, h1, -⟩ := (h2 r).choose_spec
  refine ⟨⟨?_, fun s t hst => ?_⟩, ?_⟩
  · exact h0
  · exact hadd _ _ (hst.preimage _)
  · exact h1

theorem lamR_inv (h2 : ∀ x, Garrido.IsAmenable (GermGroup G x)) (r : X)
    (s : MulAction.stabilizer G r) (S : Set (Lamp G 𝓗)) :
    lamR G 𝓗 h2 r ((s : G) • S) = lamR G 𝓗 h2 r S := by
  obtain ⟨-, -, hinv⟩ := (h2 r).choose_spec
  have e : germLamp G 𝓗 r ⁻¹' ((s : G) • S) =
      (QuotientGroup.mk s : GermGroup G r) • (germLamp G 𝓗 r ⁻¹' S) := by
    ext γ
    rw [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem,
      Set.mem_preimage, smul_eq_mul, ← QuotientGroup.mk_inv, germLamp_mul]
    rfl
  unfold lamR
  rw [e]
  exact hinv _ _

theorem exists_fiber_means (h2 : ∀ x, Garrido.IsAmenable (GermGroup G x)) :
    ∃ lam : X → Set (Lamp G 𝓗) → ℝ≥0∞,
      (∀ x, Garrido.IsFinitelyAdditiveMeasure (lam x) ∧ lam x Set.univ = 1) ∧
      ∀ (h : G) (x : X) (S : Set (Lamp G 𝓗)), lam ((h : G) • x) (h • S) = lam x S := by
  refine ⟨fun x S => lamR G 𝓗 h2 (rep G x) ((coord G x)⁻¹ • S), fun x => ?_, ?_⟩
  · obtain ⟨⟨h0, hadd⟩, h1⟩ := lamR_fa G 𝓗 h2 (rep G x)
    refine ⟨⟨?_, fun s t hst => ?_⟩, ?_⟩
    · simp only [Set.smul_set_empty]; exact h0
    · simp only [Set.smul_set_union]
      exact hadd _ _ (Set.disjoint_smul_set.2 hst)
    · simp only [Set.smul_set_univ]; exact h1
  · intro h x S
    simp only
    have hr : rep G (h • x) = rep G x := rep_smul h x
    -- `s = coord(hx)⁻¹ * h * coord x` fixes `rep x`
    have key : ∀ (r : X) (hr' : rep G (h • x) = r),
        lamR G 𝓗 h2 r ((coord G (h • x))⁻¹ • h • S) =
          lamR G 𝓗 h2 r ((coord G x)⁻¹ • S) := by
      intro r hr'
      have hrx : rep G x = r := hr ▸ hr'
      let s : G := (coord G (h • x))⁻¹ * h * coord G x
      have hs : s ∈ MulAction.stabilizer G r := by
        rw [MulAction.mem_stabilizer_iff]
        have e1 := coord_smul_rep (G := G) (h • x)
        have e2 := coord_smul_rep (G := G) x
        rw [hr'] at e1
        rw [hrx] at e2
        simp only [s, mul_smul, e2]
        rw [inv_smul_eq_iff]
        exact e1.symm
      have := lamR_inv G 𝓗 h2 r ⟨s, hs⟩ ((coord G x)⁻¹ • S)
      rw [← this, smul_smul, smul_smul]
      congr 2
      simp only [s]
      group
    rw [hr]
    exact key _ hr

end GermGroupoid.JN.PartF
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN
variable {X : Type*} [TopologicalSpace X]
variable (G : Subgroup (X ≃ₜ X)) (𝓗 : StructureGroupoid X)
/-! ## Part F: fiber means from amenable germ groups -/
alias exists_fiber_means := GermGroupoid.JN.PartF.exists_fiber_means

end GermGroupoid.JN
end

section
open scoped ENNReal Pointwise Topology
open FAmenHZ.Lib
namespace GermGroupoid.JN.PartG
variable {α β : Type*}
/-!
# Part G: the invariant mean on `FinSec`

Iterated fiber means `iter l σ` along a list `l` of points (each step integrates the fiber mean at
the head of the list), symmetrised over all orderings of a finite set `E` (`symIter`), then
integrated against the extensive-amenability mean on finite subsets.
-/
/-! ### Mixtures of finitely additive probabilities -/
lemma integ_one {m : Set α → ℝ≥0∞} (hm : Garrido.IsFinitelyAdditiveMeasure m)
    (h1 : m Set.univ = 1) : integ m (fun _ => (1 : ℝ)) = 1 := by
  have := integ_indicator hm h1 Set.univ
  rw [Set.indicator_univ, h1, ENNReal.toReal_one] at this
  exact this

lemma integ_comp_of_preimage {γ : Type*} {m : Set α → ℝ≥0∞} {m' : Set γ → ℝ≥0∞} (τ : γ → α)
    (hτ : ∀ T : Set α, m' (τ ⁻¹' T) = m T) (f : α → ℝ) : integ m' (f ∘ τ) = integ m f := by
  have heq : ∀ c : ℝ, m' {a | c ≤ (f ∘ τ) a} = m {a | c ≤ f a} := fun c => hτ {a | c ≤ f a}
  unfold integ layerSum
  simp only [heq]

/-- The mixture `S ↦ ∫ ν_a(S) dm(a)`. -/
noncomputable def mix (m : Set α → ℝ≥0∞) (ν : α → Set β → ℝ≥0∞) (S : Set β) : ℝ≥0∞ :=
  ENNReal.ofReal (integ m (fun a => (ν a S).toReal))

lemma mix_spec {m : Set α → ℝ≥0∞} (hm : Garrido.IsFinitelyAdditiveMeasure m)
    (h1 : m Set.univ = 1) {ν : α → Set β → ℝ≥0∞}
    (hν : ∀ a, Garrido.IsFinitelyAdditiveMeasure (ν a) ∧ ν a Set.univ = 1) :
    Garrido.IsFinitelyAdditiveMeasure (mix m ν) ∧ mix m ν Set.univ = 1 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h0 : (fun a => (ν a ∅).toReal) = (∅ : Set α).indicator 1 := by
      funext a
      rw [(hν a).1.1, Set.indicator_empty]
      rfl
    unfold mix
    rw [h0, integ_indicator hm h1, hm.1]
    simp
  · intro s t hst
    have hne : ∀ a (u : Set β), ν a u ≠ ∞ := fun a u =>
      PartB1.fa_ne_top (hν a).1 (hν a).2 u
    have hadd : ∀ a, ν a (s ∪ t) = ν a s + ν a t := fun a => (hν a).1.2 s t hst
    have hfun : (fun a => (ν a (s ∪ t)).toReal)
        = (fun a => (ν a s).toReal) + (fun a => (ν a t).toReal) := by
      funext a
      rw [hadd a, Pi.add_apply, ENNReal.toReal_add (hne a s) (hne a t)]
    have hle : ∀ a, (ν a s).toReal + (ν a t).toReal ≤ 1 := by
      intro a
      rw [← ENNReal.toReal_add (hne a s) (hne a t), ← hadd a]
      exact PartB1.fa_toReal_le_one (hν a).1 (hν a).2 _
    have hf0 : ∀ a, 0 ≤ (ν a s).toReal := fun a => ENNReal.toReal_nonneg
    have hg0 : ∀ a, 0 ≤ (ν a t).toReal := fun a => ENNReal.toReal_nonneg
    have hf1 : ∀ a, (ν a s).toReal ≤ 1 := fun a =>
      le_trans (le_add_of_nonneg_right (hg0 a)) (hle a)
    have hg1 : ∀ a, (ν a t).toReal ≤ 1 := fun a =>
      le_trans (le_add_of_nonneg_left (hf0 a)) (hle a)
    unfold mix
    rw [hfun, integ_add hm h1 hf0 hg0 hle,
      ENNReal.ofReal_add (integ_nonneg_le_one hm h1 hf0 hf1).1
        (integ_nonneg_le_one hm h1 hg0 hg1).1]
  · have hu : (fun a => (ν a Set.univ).toReal) = fun _ => (1 : ℝ) := by
      funext a
      rw [(hν a).2, ENNReal.toReal_one]
    unfold mix
    rw [hu, integ_one hm h1, ENNReal.ofReal_one]

lemma mix_eq_one {m : Set α → ℝ≥0∞} (hm : Garrido.IsFinitelyAdditiveMeasure m)
    (h1 : m Set.univ = 1) {ν : α → Set β → ℝ≥0∞} {S : Set β} (hS : ∀ a, ν a S = 1) :
    mix m ν S = 1 := by
  have hu : (fun a => (ν a S).toReal) = fun _ => (1 : ℝ) := by
    funext a
    rw [hS a, ENNReal.toReal_one]
  unfold mix
  rw [hu, integ_one hm h1, ENNReal.ofReal_one]

end GermGroupoid.JN.PartG
end

section
open scoped ENNReal Pointwise Topology
open FAmenHZ.Lib
namespace GermGroupoid.JN.PartG
open Classical
variable {X L : Type*} (lam : X → Set L → ℝ≥0∞)
/-! ### Iterated means along a list -/
/-- `iter [] σ S = 𝟙_S(σ)`, `iter (x :: l) σ S = ∫ iter l (σ[x ↦ z]) S d(lam x)(z)`. -/
noncomputable def iter : List X → (X → L) → Set (X → L) → ℝ≥0∞
  | [], σ, S => S.indicator (fun _ => (1 : ℝ≥0∞)) σ
  | x :: l, σ, S => mix (lam x) (fun z => iter l (Function.update σ x z)) S

lemma iter_nil (σ : X → L) (S : Set (X → L)) :
    iter lam [] σ S = S.indicator (fun _ => (1 : ℝ≥0∞)) σ := rfl

lemma iter_cons (x : X) (l : List X) (σ : X → L) :
    iter lam (x :: l) σ = mix (lam x) (fun z => iter lam l (Function.update σ x z)) := rfl

end GermGroupoid.JN.PartG
end

section
open scoped ENNReal Pointwise Topology
open FAmenHZ.Lib
namespace GermGroupoid.JN.PartG
open Classical
variable {X L : Type*} (lam : X → Set L → ℝ≥0∞)
variable {lam}
lemma iter_spec (hlam : ∀ x, Garrido.IsFinitelyAdditiveMeasure (lam x) ∧ lam x Set.univ = 1)
    (l : List X) : ∀ σ : X → L,
    Garrido.IsFinitelyAdditiveMeasure (iter lam l σ) ∧ iter lam l σ Set.univ = 1 := by
  induction l with
  | nil =>
    intro σ
    refine ⟨⟨by simp [iter_nil], fun s t hst => ?_⟩, by simp [iter_nil]⟩
    simp only [iter_nil]
    rw [Set.indicator_union_of_disjoint hst]
  | cons x l ih =>
    intro σ
    rw [iter_cons]
    exact mix_spec (hlam x).1 (hlam x).2 fun z => ih _

lemma iter_eq_one (hlam : ∀ x, Garrido.IsFinitelyAdditiveMeasure (lam x) ∧ lam x Set.univ = 1)
    (l : List X) : ∀ (σ : X → L) (S : Set (X → L)),
    (∀ τ : X → L, (∀ y, y ∉ l → τ y = σ y) → τ ∈ S) → iter lam l σ S = 1 := by
  induction l with
  | nil =>
    intro σ S hS
    rw [iter_nil, Set.indicator_of_mem (hS σ fun _ _ => rfl)]
  | cons x l ih =>
    intro σ S hS
    rw [iter_cons]
    refine mix_eq_one (hlam x).1 (hlam x).2 fun z => ih _ S fun τ hτ => hS τ fun y hy => ?_
    have hyx : y ≠ x := fun h => hy (h ▸ List.mem_cons_self)
    have hyl : y ∉ l := fun h => hy (List.mem_cons_of_mem x h)
    rw [hτ y hyl, Function.update_of_ne hyx]

lemma iter_local (l : List X) : ∀ (σ σ' : X → L) (S : Set (X → L)),
    (∀ y, y ∉ l → σ y = σ' y) → iter lam l σ S = iter lam l σ' S := by
  induction l with
  | nil =>
    intro σ σ' S h
    have : σ = σ' := funext fun y => h y List.not_mem_nil
    rw [this]
  | cons x l ih =>
    intro σ σ' S h
    rw [iter_cons, iter_cons]
    unfold mix
    congr 2
    funext z
    show (iter lam l (Function.update σ x z) S).toReal
      = (iter lam l (Function.update σ' x z) S).toReal
    rw [ih _ (Function.update σ' x z) S]
    intro y hy
    by_cases hyx : y = x
    · subst hyx
      simp
    · rw [Function.update_of_ne hyx, Function.update_of_ne hyx]
      exact h y fun hm => (List.mem_cons.1 hm).elim hyx hy

end GermGroupoid.JN.PartG
end

section
open scoped ENNReal Pointwise Topology
open FAmenHZ.Lib
namespace GermGroupoid.JN.PartG
open Classical
variable {X L : Type*} (lam : X → Set L → ℝ≥0∞)
variable {lam}
variable {K : Type*} [Group K] [MulAction K X] [MulAction K L]
/-! ### Equivariance -/
/-- `(h ⋆ σ) x = h • σ (h⁻¹ • x)`. -/
def star (h : K) (σ : X → L) : X → L := fun x => h • σ (h⁻¹ • x)

lemma star_inv_star (h : K) (σ : X → L) : star h⁻¹ (star h σ) = σ := by
  funext x
  simp [star]

lemma star_injective (h : K) : Function.Injective (star (X := X) (L := L) h) := by
  intro a b hab
  rw [← star_inv_star h a, hab, star_inv_star]

lemma update_star (h : K) (σ : X → L) (x : X) (z : L) :
    Function.update (star h σ) (h • x) z = star h (Function.update σ x (h⁻¹ • z)) := by
  funext y
  by_cases hy : y = h • x
  · subst hy
    simp [star]
  · have hne : h⁻¹ • y ≠ x := fun e => hy (by rw [← e, smul_inv_smul])
    simp only [star, Function.update_of_ne hy, Function.update_of_ne hne]

lemma iter_star (hlaminv : ∀ (h : K) (x : X) (T : Set L), lam (h • x) (h • T) = lam x T)
    (h : K) (l : List X) : ∀ (σ : X → L) (S : Set (X → L)),
    iter lam (l.map (fun x => h • x)) (star h σ) (star h '' S) = iter lam l σ S := by
  induction l with
  | nil =>
    intro σ S
    simp only [List.map_nil, iter_nil, Set.indicator_apply, (star_injective h).mem_set_image]
  | cons x l ih =>
    intro σ S
    rw [List.map_cons, iter_cons, iter_cons]
    unfold mix
    congr 1
    have hfun : (fun z => (iter lam (l.map (fun x => h • x))
          (Function.update (star h σ) (h • x) z) (star h '' S)).toReal)
        = (fun z => (iter lam l (Function.update σ x z) S).toReal) ∘ (fun z => h⁻¹ • z) := by
      funext z
      simp only [Function.comp, update_star, ih]
    rw [hfun]
    exact integ_comp_of_preimage _ (fun T => by rw [Set.preimage_smul_inv]; exact hlaminv h x T) _

/-! ### Symmetrisation over the orderings of a finite set -/
lemma lists_map {α β : Type*} (f : α → β) (s : Multiset α) :
    (s.map f).lists = s.lists.map (List.map f) := by
  obtain ⟨l, rfl⟩ : ∃ l : List α, (l : Multiset α) = s := ⟨s.toList, Multiset.coe_toList s⟩
  rw [Multiset.map_coe, Multiset.lists_coe, Multiset.lists_coe, Multiset.map_coe,
    List.map_permutations]

lemma lists_card_ne_zero (E : Finset X) : Multiset.card E.val.lists ≠ 0 := by
  rw [Ne, Multiset.card_eq_zero]
  intro h
  have hm : E.val.toList ∈ E.val.lists := by
    rw [Multiset.mem_lists_iff]
    exact (Multiset.coe_toList E.val).symm
  rw [h] at hm
  exact Multiset.notMem_zero _ hm

lemma avg_const {γ : Type*} (s : Multiset γ) (hs : Multiset.card s ≠ 0) (f : γ → ℝ≥0∞) (c : ℝ≥0∞)
    (hf : ∀ a ∈ s, f a = c) : ((Multiset.card s : ℕ) : ℝ≥0∞)⁻¹ * (s.map f).sum = c := by
  rw [Multiset.map_congr rfl hf, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hs) (ENNReal.natCast_ne_top _),
    one_mul]

variable (lam) in
/-- The average of `iter l σ₀` over all orderings `l` of `E`. -/
noncomputable def symIter (σ₀ : X → L) (E : Finset X) (S : Set (X → L)) : ℝ≥0∞ :=
  ((Multiset.card E.val.lists : ℕ) : ℝ≥0∞)⁻¹ * (E.val.lists.map (fun l => iter lam l σ₀ S)).sum

lemma symIter_eq_one (σ₀ : X → L) (E : Finset X) (S : Set (X → L))
    (hS : ∀ l ∈ E.val.lists, iter lam l σ₀ S = 1) : symIter lam σ₀ E S = 1 :=
  avg_const _ (lists_card_ne_zero E) _ _ hS

lemma symIter_spec (hlam : ∀ x, Garrido.IsFinitelyAdditiveMeasure (lam x) ∧ lam x Set.univ = 1)
    (σ₀ : X → L) (E : Finset X) :
    Garrido.IsFinitelyAdditiveMeasure (symIter lam σ₀ E) ∧ symIter lam σ₀ E Set.univ = 1 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact avg_const _ (lists_card_ne_zero E) _ _ fun l _ => (iter_spec hlam l σ₀).1.1
  · intro s t hst
    unfold symIter
    rw [Multiset.map_congr rfl fun l _ => (iter_spec hlam l σ₀).1.2 s t hst,
      Multiset.sum_map_add, mul_add]
  · exact symIter_eq_one σ₀ E _ fun l _ => (iter_spec hlam l σ₀).2

lemma symIter_star (hlaminv : ∀ (h : K) (x : X) (T : Set L), lam (h • x) (h • T) = lam x T)
    (σ₀ : X → L) (h : K) (E : Finset X) (T : Set (X → L))
    (hloc : ∀ x, x ∉ E → h • σ₀ x = σ₀ (h • x)) :
    symIter lam σ₀ (E.map (MulAction.toPerm h : Equiv.Perm X).toEmbedding) (star h '' T)
      = symIter lam σ₀ E T := by
  unfold symIter
  rw [Finset.map_val, lists_map, Multiset.card_map, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun l hl => ?_
  show iter lam (l.map (fun x => h • x)) σ₀ (star h '' T) = iter lam l σ₀ T
  have hlE : ∀ x, x ∈ l ↔ x ∈ E := by
    intro x
    rw [Multiset.mem_lists_iff] at hl
    rw [← Finset.mem_val, hl]
    rfl
  rw [iter_local _ σ₀ (star h σ₀) _ ?_, iter_star hlaminv]
  intro y hy
  have hy' : h⁻¹ • y ∉ E := by
    rw [← hlE]
    intro hm
    exact hy (List.mem_map.2 ⟨_, hm, smul_inv_smul h y⟩)
  simp only [star]
  rw [hloc _ hy', smul_inv_smul]

end GermGroupoid.JN.PartG
end

section
open scoped ENNReal Pointwise Topology
open FAmenHZ.Lib
namespace GermGroupoid.JN.PartG
variable {X : Type*} [TopologicalSpace X]
variable (G : Subgroup (X ≃ₜ X)) (𝓗 : StructureGroupoid X)
/-! ### The mean on `FinSec` -/
theorem exists_finSec_mean (h1 : CondOne G 𝓗)
    (lam : X → Set (Lamp G 𝓗) → ℝ≥0∞)
    (hlam : ∀ x, Garrido.IsFinitelyAdditiveMeasure (lam x) ∧ lam x Set.univ = 1)
    (hlaminv : ∀ (h : G) (x : X) (S : Set (Lamp G 𝓗)), lam ((h : G) • x) (h • S) = lam x S)
    (h3 : ThompsonAmenability.IsExtensivelyAmenableOn G X Set.univ) :
    ∃ m : Set (FinSec G 𝓗 h1) → ℝ≥0∞, Garrido.IsFinitelyAdditiveMeasure m ∧
      m Set.univ = 1 ∧ Garrido.IsInvariant G m := by
  classical
  obtain ⟨μ, hμ, -, hμ1, hμinv, hfull⟩ := h3
  let v : FinSec G 𝓗 h1 → (X → Lamp G 𝓗) := fun ψ => ψ.1
  have hv : Function.Injective v := fun a b hab => Subtype.ext hab
  let ν : Finset X → Set (FinSec G 𝓗 h1) → ℝ≥0∞ :=
    fun E T => symIter lam (base G 𝓗) E (v '' T)
  have hν : ∀ E, Garrido.IsFinitelyAdditiveMeasure (ν E) ∧ ν E Set.univ = 1 := by
    intro E
    obtain ⟨⟨h0, hadd⟩, -⟩ := symIter_spec hlam (base G 𝓗) E
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show symIter lam (base G 𝓗) E (v '' ∅) = 0
      rw [Set.image_empty]
      exact h0
    · intro s t hst
      show symIter lam (base G 𝓗) E (v '' (s ∪ t)) = _
      rw [Set.image_union]
      exact hadd _ _ ((Set.disjoint_image_iff hv).2 hst)
    · refine symIter_eq_one _ E _ fun l _ => iter_eq_one hlam l _ _ fun τ hτ => ?_
      refine ⟨⟨τ, (List.finite_toSet l).subset fun y hy => ?_⟩, Set.mem_univ _, rfl⟩
      by_contra hyl
      exact hy (hτ y hyl)
  refine ⟨mix μ ν, (mix_spec hμ hμ1 hν).1, (mix_spec hμ hμ1 hν).2, ?_⟩
  intro g S
  have himg : v '' (g • S) = star g '' (v '' S) := by
    ext σ
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, hφ, rfl⟩
      obtain ⟨ψ, hψ, rfl⟩ := Set.mem_smul_set.1 hφ
      exact ⟨ψ.1, ⟨ψ, hψ, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
      exact ⟨g • ψ, Set.smul_mem_smul_set hψ, rfl⟩
  unfold mix
  congr 1
  let τ : Finset X ≃ Finset X := (MulAction.toPerm g : Equiv.Perm X).finsetCongr
  have hτ : ∀ T : Set (Finset X), μ (τ '' T) = μ T := fun T => hμinv g T
  rw [← integ_comp_equiv τ hτ (fun E => (ν E (g • S)).toReal)]
  apply integ_congr hμ hμ1
  set F : Finset X := (h1 ((g : G) : X ≃ₜ X) g.2).toFinset with hF
  have hsub : {E : Finset X | ((fun E => (ν E (g • S)).toReal) ∘ τ) E ≠ (ν E S).toReal}
      ⊆ {E : Finset X | F ⊆ E}ᶜ := by
    intro E hE hFE
    apply hE
    show (symIter lam (base G 𝓗) (τ E) (v '' (g • S))).toReal
      = (symIter lam (base G 𝓗) E (v '' S)).toReal
    rw [himg, Equiv.finsetCongr_apply, symIter_star hlaminv]
    intro x hx
    have hgx : GermMem 𝓗 ((g : G) : X ≃ₜ X) x := by
      by_contra hn
      exact hx (hFE (by rw [hF, Set.Finite.mem_toFinset]; exact hn))
    exact (smul_base_eq_iff G 𝓗 g x).2 hgx
  have hc : μ {E : Finset X | F ⊆ E}ᶜ = 0 :=
    PartB3.fam_compl_eq_zero hμ hμ1 (hfull F (Set.subset_univ _))
  exact le_antisymm (hc ▸ PartB1.fa_mono hμ hsub) bot_le

end GermGroupoid.JN.PartG
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN
variable {X : Type*} [TopologicalSpace X]
variable (G : Subgroup (X ≃ₜ X)) (𝓗 : StructureGroupoid X)
/-! ## Part G: the invariant mean on `FinSec` -/
alias exists_finSec_mean := GermGroupoid.JN.PartG.exists_finSec_mean

end GermGroupoid.JN
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN.PartH
variable {X : Type*} [TopologicalSpace X]
variable (G : Subgroup (X ≃ₜ X)) (𝓗 : StructureGroupoid X)
/-!
# Part H: stabilizers of finite sections are amenable

`F` is the finite support of `ψ`. De Cornulier's induction (Part C) reduces to the elements of the
stabilizer fixing `F` pointwise; the germ filtration (Part D) handles those, since off `F` such an
element maps `base x = ψ x` to `ψ (k x) = base (k x)`, so its germ lies in `𝓗`.
-/
theorem isAmenable_stabilizer (h1 : CondOne G 𝓗) (h2 : ∀ x, Garrido.IsAmenable (GermGroup G x))
    (h3 : ThompsonAmenability.IsExtensivelyAmenableOn G X Set.univ)
    (h4 : Garrido.IsAmenable ((fullGroup 𝓗).comap G.subtype)) (ψ : FinSec G 𝓗 h1) :
    Garrido.IsAmenable (MulAction.stabilizer G ψ) := by
  classical
  set F : Finset X := ψ.2.toFinset with hFdef
  have memF : ∀ x, x ∈ F ↔ ψ.1 x ≠ base G 𝓗 x := fun x => by simp [hFdef]
  set K := MulAction.stabilizer G ψ
  refine GermGroupoid.JN.isAmenable_of_isAmenable_inf_fixingSubgroup h3 F (Set.subset_univ _) K ?_
  refine GermGroupoid.JN.isAmenable_of_germs_fixing G 𝓗 h2 h4 _ F ?_ ?_
  · intro k hk y hy
    exact (mem_fixingSubgroup_iff G).1 (Subgroup.mem_inf.1 hk).2 y (Finset.mem_coe.2 hy)
  · intro k hk hev x
    obtain ⟨hkK, hkF⟩ := Subgroup.mem_inf.1 hk
    have hfixF : ∀ y ∈ F, ((k : G) : X ≃ₜ X) y = y := fun y hy =>
      (mem_fixingSubgroup_iff G).1 hkF y (Finset.mem_coe.2 hy)
    by_cases hx : x ∈ F
    · exact GermGroupoid.JN.germMem_of_eventually_id (hev x hx)
    · have hkx : ((k : G) : X ≃ₜ X) x ∉ F := by
        intro hkx
        have h := hfixF _ hkx
        exact hx (((k : G) : X ≃ₜ X).injective h ▸ hkx)
      have hψx : ψ.1 x = base G 𝓗 x := by
        by_contra h; exact hx ((memF x).2 h)
      have hψkx : ψ.1 (((k : G) : X ≃ₜ X) x) = base G 𝓗 (((k : G) : X ≃ₜ X) x) := by
        by_contra h; exact hkx ((memF _).2 h)
      have hkψ : k • ψ = ψ := hkK
      have happ := congrArg (fun φ : FinSec G 𝓗 h1 => φ.1 (((k : G) : X ≃ₜ X) x)) hkψ
      simp only [GermGroupoid.JN.finSec_smul_apply] at happ
      have hinv : (k⁻¹ : G) • (((k : G) : X ≃ₜ X) x) = x := by
        show ((k : G) : X ≃ₜ X)⁻¹ (((k : G) : X ≃ₜ X) x) = x
        exact ((k : G) : X ≃ₜ X).symm_apply_apply x
      rw [hinv, hψx, hψkx] at happ
      exact (GermGroupoid.JN.smul_base_eq_iff G 𝓗 k x).1 happ

end GermGroupoid.JN.PartH
end

section
open scoped ENNReal Pointwise Topology
namespace GermGroupoid.JN
variable {X : Type*} [TopologicalSpace X]
variable (G : Subgroup (X ≃ₜ X)) (𝓗 : StructureGroupoid X)
/-! ## Part H: stabilizers are amenable -/
alias isAmenable_stabilizer := GermGroupoid.JN.PartH.isAmenable_stabilizer

/-! ## The theorem -/
theorem chk_isAmenable_of_isExtensivelyAmenableOn
    (h1 : ∀ g ∈ G, {x | ¬ GermMem 𝓗 g x}.Finite)
    (h2 : ∀ x, Garrido.IsAmenable (GermGroup G x))
    (h3 : ThompsonAmenability.IsExtensivelyAmenableOn G X Set.univ)
    (h4 : Garrido.IsAmenable ((fullGroup 𝓗).comap G.subtype)) :
    Garrido.IsAmenable G := by
  obtain ⟨lam, hlam, hlaminv⟩ := exists_fiber_means G 𝓗 h2
  obtain ⟨m, hm, hm1, hminv⟩ := exists_finSec_mean G 𝓗 h1 lam hlam hlaminv h3
  exact isAmenable_of_invariant_of_stabilizer m hm hm1 hminv
    (isAmenable_stabilizer G 𝓗 h1 h2 h3 h4)

end GermGroupoid.JN
end

end
end

section
section
namespace GermGroupoid

theorem isAmenable_of_isExtensivelyAmenableOn {X : Type*} [TopologicalSpace X]
    (G : Subgroup (X ≃ₜ X)) (𝓗 : StructureGroupoid X)
    (h1 : ∀ g ∈ G, {x | ¬ GermMem 𝓗 g x}.Finite)
    (h2 : ∀ x, Garrido.IsAmenable (GermGroup G x))
    (h3 : ThompsonAmenability.IsExtensivelyAmenableOn G X Set.univ)
    (h4 : Garrido.IsAmenable ((fullGroup 𝓗).comap G.subtype)) :
    Garrido.IsAmenable G :=
  JN.chk_isAmenable_of_isExtensivelyAmenableOn G 𝓗 h1 h2 h3 h4

end GermGroupoid

end
end

end

section

open scoped Pointwise symmDiff

namespace SelfWreathAutomata

theorem oma_amenable_of_invariant_measure {G : Type} [Group G] (h : Garrido.IsAmenable G) :
    OMA.S_mo_212907.IsAmenable G := by
  classical
  intro E ε hε
  obtain ⟨F, hF, hnonempty, hbounds⟩ :=
    Garrido.satisfiesFoelnerCondition_of_isAmenable G h (↑E : Set G) E.finite_toSet ε hε
  refine ⟨hF.toFinset, ?_, ?_⟩
  · exact hF.toFinset_nonempty.mpr hnonempty
  · intro g hg
    have hpos : 0 < (F.ncard : ℝ) := by
      exact_mod_cast (Set.ncard_pos hF).mpr hnonempty
    have hb := (div_le_iff₀ hpos).mp (hbounds g hg)
    let Fg := (fun x => g * x) '' F
    change (((Fg \ F) ∪ (F \ Fg)).ncard : ℝ) ≤ ε * (F.ncard : ℝ) at hb
    simpa only [← Set.ncard_coe_finset, Finset.coe_union, Finset.coe_sdiff, Finset.coe_image,
      Set.Finite.coe_toFinset] using hb

end SelfWreathAutomata

end

section

namespace SelfWreathAutomata.FiveTracks

open scoped HomeomorphAction

local instance : TopologicalSpace Alphabet := ⊥
local instance : DiscreteTopology Alphabet := ⟨rfl⟩

theorem candidate_amenable : OMA.S_mo_212907.IsAmenable Candidate := by
  let a : Alphabet := (0, 0)
  let b : Alphabet := (1, 0)
  let ρ := AlphabetGroup.subtype
  let F := generatedConstantTail ρ a b
  let T := tailGroupoid (Subtype.val : ConstantTail a → _)
  have hC : Energy.HasCutoffs (generated ρ a b) (ConstantTail a) :=
    Energy.hasCutoffs_of_generatorCutoffs ρ a b _
      (Energy.constantTail_hasGeneratorCutoffs (by decide : a ≠ b) alphabet_word_hasGeneratorCutoffs)
  have hExt : ThompsonAmenability.IsExtensivelyAmenableOn F.range (ConstantTail a) Set.univ :=
    Energy.isExtensivelyAmenableOn_of_hasCutoffs (Energy.constantTail_range_hasCutoffs hC)
  have hG : Garrido.IsAmenable F.range :=
    GermGroupoid.isAmenable_of_isExtensivelyAmenableOn F.range T
      (generatedConstantTail_finite_singular ρ a b)
      (generatedConstantTail_germ_amenable ρ a b alphabet_amenable)
      hExt (generatedConstantTail_fullGroup_amenable alphabet_amenable)
  exact oma_amenable_of_invariant_measure <| Garrido.isAmenable_of_injective F.rangeRestrict
    (fun g h he => generatedConstantTail_injective ρ a b
      (congrArg (fun f : F.range => f.val) he)) hG

end SelfWreathAutomata.FiveTracks

theorem OMA.solution : type_of% @OMA.S_mo_212907.main :=
  SelfWreathAutomata.FiveTracks.candidate_solution_of_amenability
    SelfWreathAutomata.FiveTracks.candidate_amenable

end
