import OMAStatements.S_mo_424474

-- Author: Romechenko
-- Source: https://mathoverflow.net/questions/424474/space-of-continuous-paths-up-to-strict-reparametrization

open Set
open scoped unitInterval

namespace PathReparametrization

private def RationalTime := {q : ℚ // (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ 1}

private instance : Countable RationalTime :=
  inferInstanceAs (Countable {q : ℚ // (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ 1})

private def RationalTime.toInterval (q : RationalTime) : I := ⟨q.1, q.2⟩

/-- A continuous family whose labeled plateaus distinguish their own label from all
other labels can realize only countably many labels. -/
theorem countable_labels {T : Type*} [TopologicalSpace T] [SecondCountableTopology T]
    (b : T → ℝ) (r : T → I → ℝ) (z : ℝ → T → I → ℝ)
    (hz : ∀ a u, Continuous (fun s => z a s u))
    (plateau : ∀ s, ∃ u v : I, u < v ∧ ∀ t ∈ Icc u v, r s t = b s)
    (detect : ∀ s (u v : I) a, u < v → r s u = b s → r s v = b s →
      (z a s u ≠ z a s v ↔ b s = a)) :
    (range b).Countable := by
  classical
  let E (p : RationalTime × RationalTime) : Set T :=
    {s | p.1.toInterval < p.2.toInterval ∧
      r s p.1.toInterval = b s ∧ r s p.2.toInterval = b s}
  have hE (p : RationalTime × RationalTime) : (b '' E p).Countable := by
    let V (a : ℝ) : Set (E p) := {s | b s.val = a}
    have hOpen (a : ℝ) : IsOpen (V a) := by
      have eq : V a = {s : E p | z a s.val p.1.toInterval ≠ z a s.val p.2.toInterval} := by
        ext s
        exact (detect s.val _ _ a s.prop.1 s.prop.2.1 s.prop.2.2).symm
      rw [eq]
      exact isOpen_ne_fun ((hz a _).comp continuous_subtype_val)
        ((hz a _).comp continuous_subtype_val)
    have hd : (b '' E p).PairwiseDisjoint V := by
      intro a _ a' _ hn
      refine Set.disjoint_left.mpr ?_
      intro s hs hs'
      exact hn (hs.symm.trans hs')
    exact hd.countable_of_isOpen (fun a _ => hOpen a)
      (fun a ⟨s, hs, hb⟩ => ⟨⟨s, hs⟩, hb⟩)
  refine (countable_iUnion hE).mono ?_
  rintro _ ⟨s, rfl⟩
  obtain ⟨u, v, huv, he⟩ := plateau s
  obtain ⟨q, huq, hqv⟩ := exists_rat_btwn (show (u : ℝ) < (v : ℝ) from huv)
  obtain ⟨q', hqq', hq'v⟩ := exists_rat_btwn hqv
  let x : RationalTime := ⟨q, u.prop.1.trans huq.le, hqv.le.trans v.prop.2⟩
  let y : RationalTime := ⟨q', u.prop.1.trans (huq.trans hqq').le, hq'v.le.trans v.prop.2⟩
  exact mem_iUnion.mpr ⟨(x, y), s,
    ⟨hqq', he _ ⟨huq.le, hqv.le⟩, he _ ⟨(huq.trans hqq').le, hq'v.le⟩⟩, rfl⟩

/-- On a connected parameter space a continuous label with such plateaus is constant. -/
theorem label_eq_of_continuous {T : Type*} [TopologicalSpace T]
    [SecondCountableTopology T] [PreconnectedSpace T]
    (b : T → ℝ) (hb : Continuous b) (r : T → I → ℝ) (z : ℝ → T → I → ℝ)
    (hz : ∀ a u, Continuous (fun s => z a s u))
    (plateau : ∀ s, ∃ u v : I, u < v ∧ ∀ t ∈ Icc u v, r s t = b s)
    (detect : ∀ s (u v : I) a, u < v → r s u = b s → r s v = b s →
      (z a s u ≠ z a s v ↔ b s = a)) (s t : T) : b s = b t := by
  have hc := countable_labels b r z hz plateau detect
  apply le_antisymm
  · by_contra! h
    have h' := hc.mono (Ioo_subset_Icc_self.trans (intermediate_value_univ t s hb))
    exact (not_le_of_gt h) ((Cardinal.Real.Ioo_countable_iff).mp h')
  · by_contra! h
    have h' := hc.mono (Ioo_subset_Icc_self.trans (intermediate_value_univ s t hb))
    exact (not_le_of_gt h) ((Cardinal.Real.Ioo_countable_iff).mp h')

end PathReparametrization


namespace PathReparametrization

open OMA.S_mo_424474

/-- Applied to the exact quotient, the obstruction disproves injectivity on path components. -/
theorem quotient_not_weakly_equivalent {X : Type} [TopologicalSpace X]
    (U : Set (ContinuousMap I X))
    (b : U → ℝ) (hb : Continuous b) (r : U → I → ℝ) (z : ℝ → U → I → ℝ)
    (hz : ∀ a u, Continuous (fun p => z a p u))
    (plateau : ∀ p, ∃ u v : I, u < v ∧ ∀ t ∈ Icc u v, r p t = b p)
    (detect : ∀ p (u v : I) a, u < v → r p u = b p → r p v = b p →
      (z a p u ≠ z a p v ↔ b p = a))
    (p q : U) (hbneq : b p ≠ b q)
    (hquot : Joined (quotientProjection U p) (quotientProjection U q)) :
    ¬ IsWeakHomotopyEquivalence (quotientProjection U) := by
  intro h
  obtain ⟨γ⟩ := h.2.1 p q hquot
  have eq := label_eq_of_continuous (b ∘ γ) (hb.comp γ.continuous)
    (r ∘ γ) (fun a s => z a (γ s)) (fun a u => (hz a u).comp γ.continuous)
    (fun s => plateau (γ s)) (fun s u v a => detect (γ s) u v a) 0 1
  exact hbneq (by simpa only [Function.comp_apply, γ.source, γ.target] using eq)

end PathReparametrization

open Set
open scoped unitInterval

namespace PathReparametrization

abbrev Label := Icc (1 / 3 : ℝ) (2 / 3)
abbrev Ambient := ℝ × ℝ × (Label → ℝ)

noncomputable def clip (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clip_monotone : Monotone clip :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

theorem continuous_clip : Continuous clip :=
  continuous_const.max (continuous_const.min continuous_id)

noncomputable def firstCoordinate (b : Label) (t : I) : ℝ :=
  min (2 * t.val) b.val + max (2 * t.val - 1 - b.val) 0

noncomputable def verticalCoordinate (b : Label) (t : I) : ℝ := clip (2 * t.val - b.val)

noncomputable def transition (a b : Label) (x : ℝ) : ℝ :=
  clip (1 / 2 + (x - a.val) / |b.val - a.val|)

noncomputable def coordinate (b a : Label) (t : I) : ℝ :=
  if a = b then verticalCoordinate b t else transition a b (firstCoordinate b t)

theorem continuous_firstCoordinate (b : Label) : Continuous (firstCoordinate b) := by
  unfold firstCoordinate
  fun_prop

theorem continuous_verticalCoordinate (b : Label) : Continuous (verticalCoordinate b) := by
  unfold verticalCoordinate
  exact continuous_clip.comp (by fun_prop)

theorem continuous_transition (a b : Label) : Continuous (transition a b) := by
  unfold transition
  exact continuous_clip.comp (by fun_prop)

theorem continuous_coordinate (b a : Label) : Continuous (coordinate b a) := by
  classical
  change Continuous (fun t : I =>
    if a = b then verticalCoordinate b t else transition a b (firstCoordinate b t))
  by_cases h : a = b
  · simpa only [if_pos h] using continuous_verticalCoordinate b
  · simp only [if_neg h]
    exact (continuous_transition a b).comp (continuous_firstCoordinate b)

noncomputable def arc (b : Label) : ContinuousMap I Ambient where
  toFun t := (firstCoordinate b t, 4 * b.val * firstCoordinate b t *
    (1 - firstCoordinate b t), (fun a => coordinate b a t))
  continuous_toFun := (continuous_firstCoordinate b).prodMk
    (((continuous_const.mul (continuous_firstCoordinate b)).mul
      (continuous_const.sub (continuous_firstCoordinate b))).prodMk
      (continuous_pi (continuous_coordinate b)))

theorem firstCoordinate_monotone (b : Label) : Monotone (firstCoordinate b) := by
  intro t u h
  have h' : t.val ≤ u.val := h
  exact add_le_add (min_le_min (by linarith) le_rfl)
    (max_le_max (by linarith) le_rfl)

theorem verticalCoordinate_monotone (b : Label) : Monotone (verticalCoordinate b) := by
  intro t u h
  have h' : t.val ≤ u.val := h
  exact clip_monotone (by linarith)

theorem firstCoordinate_middle (b : Label) (t : I)
    (ht : b.val ≤ 2 * t.val) (ht' : 2 * t.val ≤ 1 + b.val) :
    firstCoordinate b t = b.val := by
  unfold firstCoordinate
  rw [min_eq_right ht, max_eq_right (by linarith), add_zero]

theorem verticalCoordinate_middle (b : Label) (t : I)
    (ht : b.val ≤ 2 * t.val) (ht' : 2 * t.val ≤ 1 + b.val) :
    verticalCoordinate b t = 2 * t.val - b.val := by
  unfold verticalCoordinate clip
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- The first and vertical coordinates recover the parameter by addition. -/
theorem first_add_vertical (b : Label) (t : I) :
    firstCoordinate b t + verticalCoordinate b t = 2 * t.val := by
  by_cases h₁ : 2 * t.val ≤ b.val
  · unfold firstCoordinate verticalCoordinate clip
    rw [min_eq_left h₁, max_eq_right (show 2 * t.val - 1 - b.val ≤ 0 by linarith),
      min_eq_right (show 2 * t.val - b.val ≤ 1 by linarith),
      max_eq_left (show 2 * t.val - b.val ≤ 0 by linarith)]
    ring
  · by_cases h₂ : 2 * t.val ≤ 1 + b.val
    · rw [firstCoordinate_middle _ _ (le_of_not_ge h₁) h₂,
        verticalCoordinate_middle _ _ (le_of_not_ge h₁) h₂]
      ring
    · unfold firstCoordinate verticalCoordinate clip
      rw [min_eq_right (le_of_not_ge h₁),
        max_eq_left (show 0 ≤ 2 * t.val - 1 - b.val by linarith),
        min_eq_left (show 1 ≤ 2 * t.val - b.val by linarith),
        max_eq_right zero_le_one]
      ring

theorem arc_injective (b : Label) : Function.Injective (arc b) := by
  intro t u h
  have hr : firstCoordinate b t = firstCoordinate b u := congrArg Prod.fst h
  have hz := congrArg (fun p : Ambient => p.2.2 b) h
  change coordinate b b t = coordinate b b u at hz
  simp [coordinate] at hz
  apply Subtype.ext
  have ht := first_add_vertical b t
  have hu := first_add_vertical b u
  linarith

end PathReparametrization


namespace PathReparametrization

theorem first_zero (b : Label) : firstCoordinate b 0 = 0 := by
  have hb : 0 ≤ b.val := le_trans (by norm_num) b.prop.1
  change min (2 * 0) b.val + max (2 * 0 - 1 - b.val) 0 = 0
  rw [mul_zero, min_eq_left hb, max_eq_right (by linarith), add_zero]

theorem first_one (b : Label) : firstCoordinate b 1 = 1 := by
  have hb : b.val ≤ 1 := b.prop.2.trans (by norm_num)
  change min (2 * 1) b.val + max (2 * 1 - 1 - b.val) 0 = 1
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  ring

theorem first_mem_interval (b : Label) (t : I) : firstCoordinate b t ∈ Icc (0 : ℝ) 1 := by
  exact ⟨first_zero b ▸ firstCoordinate_monotone b (show 0 ≤ t from t.prop.1),
    first_one b ▸ firstCoordinate_monotone b (show t ≤ 1 from t.prop.2)⟩

theorem vertical_zero (b : Label) : verticalCoordinate b 0 = 0 := by
  have := first_add_vertical b 0
  rw [first_zero] at this
  norm_num at this
  exact this

theorem vertical_one (b : Label) : verticalCoordinate b 1 = 1 := by
  have h := first_add_vertical b 1
  rw [first_one] at h
  change 1 + verticalCoordinate b 1 = 2 * 1 at h
  linarith

theorem transition_zero (a b : Label) (h : a ≠ b) : transition a b 0 = 0 := by
  have ha := a.prop.1
  have haa := a.prop.2
  have hb := b.prop.1
  have hbb := b.prop.2
  have hd : 0 < |b.val - a.val| := abs_pos.mpr (sub_ne_zero.mpr fun eq => h (Subtype.ext eq.symm))
  have hdiff : |b.val - a.val| ≤ (1 / 3 : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiv : (0 - a.val) / |b.val - a.val| ≤ -(1 / 2 : ℝ) :=
    (div_le_iff₀ hd).2 (by linarith)
  unfold transition clip
  exact max_eq_left (le_trans (min_le_right _ _) (by linarith))

theorem transition_one (a b : Label) (h : a ≠ b) : transition a b 1 = 1 := by
  have ha := a.prop.1
  have haa := a.prop.2
  have hb := b.prop.1
  have hbb := b.prop.2
  have hd : 0 < |b.val - a.val| := abs_pos.mpr (sub_ne_zero.mpr fun eq => h (Subtype.ext eq.symm))
  have hdiff : |b.val - a.val| ≤ (1 / 3 : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiv : (1 / 2 : ℝ) ≤ (1 - a.val) / |b.val - a.val| :=
    (le_div_iff₀ hd).2 (by linarith)
  unfold transition clip
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem coordinate_zero (b a : Label) : coordinate b a 0 = 0 := by
  by_cases h : a = b
  · simp [coordinate, h, vertical_zero]
  · simpa [coordinate, h, first_zero] using transition_zero a b h

theorem coordinate_one (b a : Label) : coordinate b a 1 = 1 := by
  by_cases h : a = b
  · simp [coordinate, h, vertical_one]
  · simpa [coordinate, h, first_one] using transition_one a b h

def startPoint : Ambient := (0, 0, fun _ => 0)
def endPoint : Ambient := (1, 0, fun _ => 1)

theorem arc_zero (b : Label) : arc b 0 = startPoint := by
  change (firstCoordinate b 0, _, fun a => coordinate b a 0) = startPoint
  simp [startPoint, first_zero, coordinate_zero]

theorem arc_one (b : Label) : arc b 1 = endPoint := by
  change (firstCoordinate b 1, _, fun a => coordinate b a 1) = endPoint
  simp [endPoint, first_one, coordinate_one]

end PathReparametrization


namespace PathReparametrization

open OMA.S_mo_424474

noncomputable def reparam (e : I ≃o I) : ContinuousMap I I :=
  ⟨e.toHomeomorph, e.toHomeomorph.continuous⟩

def ArcFamily : Set (ContinuousMap I Ambient) :=
  {p | ∃ (b : Label) (e : I ≃o I), p = (arc b).comp (reparam e)}

theorem arc_mem (b : Label) : arc b ∈ ArcFamily :=
  ⟨b, OrderIso.refl _, ContinuousMap.ext fun _ => rfl⟩

theorem family_closed (p : ContinuousMap I Ambient) (hp : p ∈ ArcFamily) (e : I ≃o I) :
    p.comp (reparam e) ∈ ArcFamily := by
  obtain ⟨b, d, rfl⟩ := hp
  exact ⟨b, e.trans d, ContinuousMap.ext fun _ => rfl⟩

theorem family_endpoints (p : ContinuousMap I Ambient) (hp : p ∈ ArcFamily) :
    p 0 = startPoint ∧ p 1 = endPoint ∧ Function.Injective p := by
  obtain ⟨b, e, rfl⟩ := hp
  exact ⟨by change arc b (e 0) = _; rw [show e 0 = 0 from e.map_bot, arc_zero],
    by change arc b (e 1) = _; rw [show e 1 = 1 from e.map_top, arc_one],
    (arc_injective b).comp e.injective⟩

def marker : ContinuousMap Ambient ℝ := ⟨fun p => p.2.1, continuous_snd.fst⟩

noncomputable def familyLabel (p : ArcFamily) : ℝ := ‖marker.comp p.val‖

theorem continuous_familyLabel : Continuous familyLabel :=
  (marker.continuous_postcomp.comp continuous_subtype_val).norm

theorem familyLabel_eq (b : Label) (e : I ≃o I) (p : ArcFamily)
    (hp : p.val = (arc b).comp (reparam e)) : familyLabel p = b.val := by
  unfold familyLabel
  rw [hp]
  let g := marker.comp ((arc b).comp (reparam e))
  change ‖g‖ = b.val
  have hb : 0 ≤ b.val := le_trans (by norm_num) b.prop.1
  apply le_antisymm
  · apply (ContinuousMap.norm_le g hb).2
    intro t
    let x := firstCoordinate b (e t)
    change |4 * b.val * x * (1 - x)| ≤ b.val
    have hx := first_mem_interval b (e t)
    change x ∈ Icc (0 : ℝ) 1 at hx
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) hx.1) (by linarith [hx.2]))]
    have hmul := mul_nonneg hb (sq_nonneg (2 * x - 1))
    linarith [show b.val * (2 * x - 1) ^ 2 =
      b.val - 4 * b.val * x * (1 - x) by ring]
  · have hmid : (1 / 2 : ℝ) ∈ Icc (firstCoordinate b 0) (firstCoordinate b 1) := by
      rw [first_zero, first_one]
      norm_num
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 (continuous_firstCoordinate b) hmid
    obtain ⟨s, hs⟩ := e.surjective t
    have hs' : g s = b.val := by
      change 4 * b.val * firstCoordinate b (e s) * (1 - firstCoordinate b (e s)) = _
      rw [hs, ht]
      ring
    have h := g.norm_coe_le_norm s
    rwa [hs', Real.norm_eq_abs, abs_of_nonneg hb] at h

def familyFirst (p : ArcFamily) (t : I) : ℝ := (p.val t).1

noncomputable def familyTest (a : ℝ) (p : ArcFamily) (t : I) : ℝ :=
  if ha : a ∈ Icc (1 / 3 : ℝ) (2 / 3) then (p.val t).2.2 ⟨a, ha⟩ else 0

theorem continuous_familyTest (a : ℝ) (t : I) : Continuous (fun p => familyTest a p t) := by
  by_cases h : a ∈ Icc (1 / 3 : ℝ) (2 / 3)
  · simp only [familyTest, dif_pos h]
    exact (continuous_apply (⟨a, h⟩ : Label)).comp
      ((continuous_eval_const t).comp continuous_subtype_val).snd.snd
  · simp only [familyTest, dif_neg h]
    exact continuous_const

theorem family_plateau (p : ArcFamily) :
    ∃ u v : I, u < v ∧ ∀ t ∈ Icc u v, familyFirst p t = familyLabel p := by
  obtain ⟨b, e, he⟩ := p.prop
  have hb₀ := b.prop.1
  have hb₁ := b.prop.2
  let u : I := ⟨b.val / 2, by change 0 ≤ b.val / 2 ∧ b.val / 2 ≤ 1; constructor <;> linarith⟩
  let v : I := ⟨(1 + b.val) / 2, by
    change 0 ≤ (1 + b.val) / 2 ∧ (1 + b.val) / 2 ≤ 1
    constructor <;> linarith⟩
  refine ⟨e.symm u, e.symm v, e.symm.strictMono (show u.val < v.val by dsimp [u, v]; linarith), ?_⟩
  intro t ht
  have h₀ := e.monotone ht.1
  have h₁ := e.monotone ht.2
  rw [e.apply_symm_apply] at h₀ h₁
  have h₀' : u.val ≤ (e t).val := h₀
  have h₁' : (e t).val ≤ v.val := h₁
  rw [familyLabel_eq b e p he]
  unfold familyFirst
  rw [he]
  exact firstCoordinate_middle b (e t) (by dsimp [u] at h₀'; linarith)
    (by dsimp [v] at h₁'; linarith)

theorem family_detect (p : ArcFamily) (u v : I) (a : ℝ) (huv : u < v)
    (hu : familyFirst p u = familyLabel p) (hv : familyFirst p v = familyLabel p) :
    (familyTest a p u ≠ familyTest a p v ↔ familyLabel p = a) := by
  obtain ⟨b, e, he⟩ := p.prop
  rw [familyLabel_eq b e p he] at hu hv ⊢
  unfold familyFirst at hu hv
  rw [he] at hu hv
  change firstCoordinate b (e u) = b.val at hu
  change firstCoordinate b (e v) = b.val at hv
  by_cases ha : a ∈ Icc (1 / 3 : ℝ) (2 / 3)
  · unfold familyTest
    rw [dif_pos ha, dif_pos ha, he]
    let c : Label := ⟨a, ha⟩
    change coordinate b c (e u) ≠ coordinate b c (e v) ↔ b.val = c.val
    by_cases hc : c = b
    · rw [hc]
      simp only [coordinate, if_true, iff_true]
      intro heq
      have hlt : (e u).val < (e v).val := e.strictMono huv
      have h'u := first_add_vertical b (e u)
      have h'v := first_add_vertical b (e v)
      linarith
    · have hab : b.val ≠ c.val := fun h => hc (Subtype.ext h.symm)
      simp [coordinate, hc, hu, hv, hab]
  · have hab : b.val ≠ a := fun h => ha (h ▸ b.prop)
    simp only [familyTest, dif_neg ha, hab, ne_eq, not_true_eq_false]

end PathReparametrization


namespace PathReparametrization

theorem coordinate_monotone (b a : Label) : Monotone (coordinate b a) := by
  intro t u h
  unfold coordinate
  split_ifs
  · exact verticalCoordinate_monotone b h
  · unfold transition
    exact clip_monotone (add_le_add_right (div_le_div_of_nonneg_right
      (sub_le_sub_right (firstCoordinate_monotone b h) _) (abs_nonneg _)) _)

noncomputable def calibratedTimeValue (a b : Label) (t : I) : ℝ :=
  (firstCoordinate b t + coordinate b a t + |b.val - a.val| * verticalCoordinate b t) /
    (2 + |b.val - a.val|)

theorem calibratedTimeValue_self (a : Label) (t : I) : calibratedTimeValue a a t = t.val := by
  unfold calibratedTimeValue
  simp [coordinate, first_add_vertical]

theorem calibratedTimeValue_zero (a b : Label) : calibratedTimeValue a b 0 = 0 := by
  simp [calibratedTimeValue, first_zero, coordinate_zero, vertical_zero]

theorem calibratedTimeValue_one (a b : Label) : calibratedTimeValue a b 1 = 1 := by
  simpa [calibratedTimeValue, first_one, coordinate_one, vertical_one, one_add_one_eq_two] using
    div_self (show (2 : ℝ) + |b.val - a.val| ≠ 0 by positivity)

theorem calibratedTimeValue_strictMono (a b : Label) : StrictMono (calibratedTimeValue a b) := by
  by_cases h : a = b
  · subst a
    intro t u hu
    rwa [calibratedTimeValue_self, calibratedTimeValue_self]
  intro t u hu
  have hu' : t.val < u.val := hu
  have hd : 0 < |b.val - a.val| := abs_pos.mpr (sub_ne_zero.mpr fun eq => h (Subtype.ext eq.symm))
  have hr := firstCoordinate_monotone b hu.le
  have hz := coordinate_monotone b a hu.le
  have hw := verticalCoordinate_monotone b hu.le
  have hsumt := first_add_vertical b t
  have hsumu := first_add_vertical b u
  unfold calibratedTimeValue
  apply (div_lt_div_iff_of_pos_right (show (0 : ℝ) < 2 + |b.val - a.val| by positivity)).2
  by_cases ht : firstCoordinate b t < firstCoordinate b u
  · exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le ht hz)
      (mul_le_mul_of_nonneg_left hw hd.le)
  · have hw' : verticalCoordinate b t < verticalCoordinate b u := by linarith
    exact add_lt_add_of_le_of_lt (add_le_add hr hz) (mul_lt_mul_of_pos_left hw' hd)

theorem continuous_calibratedTimeValue (a b : Label) :
    Continuous (calibratedTimeValue a b) := by
  unfold calibratedTimeValue
  exact (((continuous_firstCoordinate b).add (continuous_coordinate b a)).add
    ((continuous_verticalCoordinate b).const_mul _)).div_const _

noncomputable def calibratedTime (a b : Label) (t : I) : I :=
  ⟨calibratedTimeValue a b t,
    calibratedTimeValue_zero a b ▸ (calibratedTimeValue_strictMono a b).monotone
      (show 0 ≤ t from t.prop.1),
    calibratedTimeValue_one a b ▸ (calibratedTimeValue_strictMono a b).monotone
      (show t ≤ 1 from t.prop.2)⟩

noncomputable def calibration (a b : Label) : I ≃o I :=
  StrictMono.orderIsoOfSurjective (calibratedTime a b)
    (calibratedTimeValue_strictMono a b) (by
      intro t
      have h : t.val ∈ Icc (calibratedTimeValue a b 0) (calibratedTimeValue a b 1) := by
        simpa only [calibratedTimeValue_zero, calibratedTimeValue_one] using t.prop
      obtain ⟨s, hs⟩ := intermediate_value_univ 0 1 (continuous_calibratedTimeValue a b) h
      exact ⟨s, Subtype.ext hs⟩)

theorem calibration_self (a : Label) : calibration a a = OrderIso.refl _ := by
  ext t
  exact calibratedTimeValue_self a t

noncomputable def representative (a b : Label) : ContinuousMap I Ambient :=
  (arc b).comp (reparam (calibration a b).symm)

theorem representative_mem (a b : Label) : representative a b ∈ ArcFamily :=
  ⟨b, (calibration a b).symm, rfl⟩

theorem representative_time (a b : Label) (t : I) :
    calibratedTimeValue a b ((calibration a b).symm t) = t.val :=
  congrArg Subtype.val ((calibration a b).apply_symm_apply t)

end PathReparametrization


namespace PathReparametrization

theorem vertical_mem_interval (b : Label) (t : I) : verticalCoordinate b t ∈ Icc (0 : ℝ) 1 :=
  ⟨vertical_zero b ▸ verticalCoordinate_monotone b (show 0 ≤ t from t.prop.1),
    vertical_one b ▸ verticalCoordinate_monotone b (show t ≤ 1 from t.prop.2)⟩

private theorem clip_mem_interval (x : ℝ) : clip x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem arc_coordinates_of_graph (a : Label) (r z : ℝ) (hr : r ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (0 : ℝ) 1)
    (h : (r ≤ a.val ∧ z = 0) ∨ r = a.val ∨ (a.val ≤ r ∧ z = 1)) :
    ∃ t : I, firstCoordinate a t = r ∧ verticalCoordinate a t = z := by
  let t : I := ⟨(r + z) / 2, ⟨by linarith [hr.1, hz.1], by linarith [hr.2, hz.2]⟩⟩
  have ht : 2 * t.val = r + z := by dsimp [t]; ring
  have hr' : firstCoordinate a t = r := by
    rcases h with ⟨hra, hz₀⟩ | hra | ⟨hra, hz₁⟩
    · unfold firstCoordinate
      rw [ht, hz₀, add_zero, min_eq_left hra, max_eq_right (by linarith), add_zero]
    · exact (firstCoordinate_middle a t (by linarith [hz.1]) (by linarith [hz.2])).trans hra.symm
    · unfold firstCoordinate
      rw [ht, hz₁, min_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  refine ⟨t, hr', ?_⟩
  have hsum := first_add_vertical a t
  linarith

private theorem projection_near_graph (a b : Label) (u : I) :
    ∃ s : I, verticalCoordinate a s = coordinate b a u ∧
      |firstCoordinate b u - firstCoordinate a s| ≤ |b.val - a.val| / 2 := by
  by_cases hab : a = b
  · subst b
    exact ⟨u, by simp [coordinate], by simp⟩
  let x := firstCoordinate b u
  let d := |b.val - a.val|
  let z := transition a b x
  have hzEq : coordinate b a u = z := if_neg hab
  have hx := first_mem_interval b u
  have ha : a.val ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by norm_num) a.prop.1,
    a.prop.2.trans (by norm_num)⟩
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr fun eq => hab (Subtype.ext eq.symm))
  have hz : z ∈ Icc (0 : ℝ) 1 := clip_mem_interval _
  have exists_on_graph (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1)
      (h : (r ≤ a.val ∧ z = 0) ∨ r = a.val ∨ (a.val ≤ r ∧ z = 1))
      (hnear : |x - r| ≤ d / 2) :
      ∃ s : I, verticalCoordinate a s = coordinate b a u ∧
        |firstCoordinate b u - firstCoordinate a s| ≤ |b.val - a.val| / 2 := by
    obtain ⟨s, hs, hs'⟩ := arc_coordinates_of_graph a r z hr hz h
    refine ⟨s, hs'.trans hzEq.symm, ?_⟩
    rw [hs]
    exact hnear
  have hnearsame : |x - x| ≤ d / 2 := by rw [sub_self, abs_zero]; positivity
  by_cases hlo : x ≤ a.val - d / 2
  · have hdiv : (x - a.val) / d ≤ -(1 / 2 : ℝ) :=
      (div_le_iff₀ hd).2 (by linarith)
    have hz₀ : z = 0 := by
      change max 0 (min 1 (1 / 2 + (x - a.val) / d)) = 0
      exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
    exact exists_on_graph x hx (Or.inl ⟨by linarith, hz₀⟩) hnearsame
  · by_cases hhi : a.val + d / 2 ≤ x
    · have hdiv : (1 / 2 : ℝ) ≤ (x - a.val) / d :=
        (le_div_iff₀ hd).2 (by linarith)
      have hz₁ : z = 1 := by
        change max 0 (min 1 (1 / 2 + (x - a.val) / d)) = 1
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      exact exists_on_graph x hx (Or.inr (Or.inr ⟨by linarith, hz₁⟩)) hnearsame
    · exact exists_on_graph a.val ha (Or.inr (Or.inl rfl)) (abs_le.mpr ⟨by linarith, by linarith⟩)

private theorem arc_coordinates_lipschitz (a : Label) (s t : I) :
    |firstCoordinate a s - firstCoordinate a t| ≤ |2 * s.val - 2 * t.val| ∧
    |verticalCoordinate a s - verticalCoordinate a t| ≤ |2 * s.val - 2 * t.val| := by
  have aux (s t : I) (h : s ≤ t) :
      |firstCoordinate a s - firstCoordinate a t| ≤ |2 * s.val - 2 * t.val| ∧
      |verticalCoordinate a s - verticalCoordinate a t| ≤ |2 * s.val - 2 * t.val| := by
    have hr := firstCoordinate_monotone a h
    have hz := verticalCoordinate_monotone a h
    have ht : s.val ≤ t.val := h
    rw [abs_of_nonpos (sub_nonpos.mpr hr), abs_of_nonpos (sub_nonpos.mpr hz),
      abs_of_nonpos (by linarith)]
    have hs := first_add_vertical a s
    have ht' := first_add_vertical a t
    constructor <;> linarith
  rcases le_total s t with h | h
  · exact aux s t h
  · rw [abs_sub_comm (firstCoordinate a s), abs_sub_comm (verticalCoordinate a s),
      abs_sub_comm (2 * s.val)]
    exact aux t s h

/-- Uniform control as a calibrated representative approaches its anchor arc. -/
theorem representative_anchor_bound (a b : Label) (t : I) :
    |(representative a b t).1 - firstCoordinate a t| ≤ 2 * |b.val - a.val| ∧
    |(representative a b t).2.2 a - verticalCoordinate a t| ≤ 2 * |b.val - a.val| := by
  let u := (calibration a b).symm t
  let d := |b.val - a.val|
  let x := firstCoordinate b u
  let z := coordinate b a u
  let w := verticalCoordinate b u
  obtain ⟨s, hz, hnear⟩ := projection_near_graph a b u
  change verticalCoordinate a s = z at hz
  change |x - firstCoordinate a s| ≤ d / 2 at hnear
  have htime := representative_time a b t
  change (x + z + d * w) / (2 + d) = t.val at htime
  have heq := (div_eq_iff (show 2 + d ≠ 0 by dsimp [d]; positivity)).mp htime
  have hsum := first_add_vertical a s
  have hdiff : 2 * s.val - 2 * t.val = (firstCoordinate a s - x) + d * (t.val - w) := by
    rw [← hsum, hz]
    linarith [show t.val * (2 + d) = 2 * t.val + d * t.val by ring]
  have hd : 0 ≤ d := abs_nonneg _
  have hw := vertical_mem_interval b u
  have ht := t.prop
  have habs : |t.val - w| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1, hw.2],
    by linarith [ht.2, hw.1]⟩
  have htimeNear : |2 * s.val - 2 * t.val| ≤ 3 * d / 2 := by
    rw [hdiff]
    apply (abs_add_le _ _).trans
    rw [abs_sub_comm (firstCoordinate a s), abs_mul, abs_of_nonneg hd]
    linarith [mul_le_mul_of_nonneg_left habs hd]
  obtain ⟨hfirst, hvertical⟩ := arc_coordinates_lipschitz a s t
  change |x - firstCoordinate a t| ≤ 2 * d ∧ |z - verticalCoordinate a t| ≤ 2 * d
  constructor
  · exact (abs_sub_le _ (firstCoordinate a s) _).trans (by linarith)
  · rw [← hz]
    exact hvertical.trans (htimeNear.trans (by linarith))

end PathReparametrization


open Filter
open scoped Topology

namespace PathReparametrization

theorem representative_self (a : Label) : representative a a = arc a := by
  rw [representative, calibration_self]
  exact ContinuousMap.ext fun _ => rfl

private theorem uniformly_of_anchor_bound (a : Label) (F : Label → I → ℝ) (f : I → ℝ)
    (h : ∀ b t, |F b t - f t| ≤ 2 * |b.val - a.val|) :
    TendstoUniformly F f (𝓝 a) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds a (half_pos hε)] with b hb t
  change dist b.val a.val < ε / 2 at hb
  rw [Real.dist_eq] at hb
  rw [dist_comm, Real.dist_eq]
  linarith [h b t]

theorem representative_continuousAt (a : Label) : ContinuousAt (representative a) a := by
  let R (b : Label) : ContinuousMap I ℝ :=
    ⟨fun t => (representative a b t).1, (representative a b).continuous.fst⟩
  let Z (c b : Label) : ContinuousMap I ℝ :=
    ⟨fun t => (representative a b t).2.2 c,
      (continuous_apply c).comp (representative a b).continuous.snd.snd⟩
  let M (b : Label) : ContinuousMap I ℝ := marker.comp (representative a b)
  have hRunif : TendstoUniformly (fun b t => R b t) (R a) (𝓝 a) := by
    change TendstoUniformly (fun b t => (representative a b t).1)
      (fun t => (representative a a t).1) (𝓝 a)
    rw [representative_self]
    exact uniformly_of_anchor_bound a _ _ (fun b t => (representative_anchor_bound a b t).1)
  have hR : ContinuousAt R a := ContinuousMap.tendsto_iff_tendstoUniformly.mpr hRunif
  have hMunif : TendstoUniformly (fun b t => M b t) (M a) (𝓝 a) := by
    apply ContinuousMap.tendsto_iff_tendstoUniformly.mp
    have hLabel : ContinuousAt (fun b : Label => (4 * b.val : ℝ)) a := by fun_prop
    have hM : M = fun b =>
        ((4 * b.val : ℝ) • R b) * (ContinuousMap.const I 1 - R b) := by
      funext b
      ext t
      rfl
    rw [hM]
    exact (hLabel.smul hR).mul (continuousAt_const.sub hR)
  have hZunif (c : Label) : TendstoUniformly (fun b t => Z c b t) (Z c a) (𝓝 a) := by
    by_cases hc : c = a
    · subst c
      change TendstoUniformly (fun b t => (representative a b t).2.2 a)
        (fun t => (representative a a t).2.2 a) (𝓝 a)
      rw [representative_self]
      have h : (fun t => (arc a t).2.2 a) = verticalCoordinate a := by
        funext t
        change coordinate a a t = _
        simp [coordinate]
      rw [h]
      exact uniformly_of_anchor_bound a _ _ (fun b t => (representative_anchor_bound a b t).2)
    let clipMap : ContinuousMap ℝ ℝ := ⟨clip, continuous_clip⟩
    let A (b : Label) : ContinuousMap I ℝ := clipMap.comp
      (ContinuousMap.const I (1 / 2) + (|b.val - c.val|⁻¹ : ℝ) •
        (R b - ContinuousMap.const I c.val))
    have hEq (b : Label) (hb : c ≠ b) : Z c b = A b := by
      ext t
      let u := (calibration a b).symm t
      change coordinate b c u = clip
        (1 / 2 + |b.val - c.val|⁻¹ * (firstCoordinate b u - c.val))
      simp only [coordinate, if_neg hb, transition, div_eq_mul_inv]
      congr 1
      ring
    have hInv : ContinuousAt (fun b : Label => |b.val - c.val|⁻¹) a := by
      have ha : ContinuousAt (fun b : Label => |b.val - c.val|) a := by fun_prop
      exact ha.inv₀ (abs_ne_zero.mpr (sub_ne_zero.mpr fun h => hc (Subtype.ext h.symm)))
    have hA : ContinuousAt A a := clipMap.continuous_postcomp.continuousAt.comp
      (continuousAt_const.add (hInv.smul (hR.sub continuousAt_const)))
    have ev : ∀ᶠ b : Label in 𝓝 a, c ≠ b := by
      filter_upwards [isOpen_ne.mem_nhds (Ne.symm hc)] with b hb
      exact (show b ≠ c from hb).symm
    apply ContinuousMap.tendsto_iff_tendstoUniformly.mp
    rw [hEq a hc]
    exact hA.tendsto.congr' (ev.mono fun b hb => (hEq b hb).symm)
  have hZall : TendstoUniformly (fun b t c => Z c b t) (fun t c => Z c a t) (𝓝 a) := by
    have hpi : Tendsto (fun b c => UniformFun.ofFun (fun t => Z c b t)) (𝓝 a)
        (𝓝 (fun c => UniformFun.ofFun (fun t => Z c a t))) :=
      tendsto_pi_nhds.2 (fun c => UniformFun.tendsto_iff_tendstoUniformly.mpr (hZunif c))
    exact UniformFun.tendsto_iff_tendstoUniformly.mp
      (((UniformFun.uniformEquivPiComm I (fun _ : Label => ℝ)).symm.continuous.tendsto _).comp hpi)
  have hd : Tendsto (fun b : Label => (b, b, b)) (𝓝 a) (𝓝 a ×ˢ 𝓝 a ×ˢ 𝓝 a) :=
    tendsto_id.prodMk (tendsto_id.prodMk tendsto_id)
  have hProd := hRunif.prodMk (hMunif.prodMk hZall)
  apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
  exact fun s hs => hd.eventually (hProd s hs)

end PathReparametrization

open Set Filter
open scoped unitInterval Topology

namespace PathReparametrization

open OMA.S_mo_424474

noncomputable def arcPoint (b : Label) : ArcFamily := ⟨arc b, arc_mem b⟩

noncomputable def shape (b : Label) : Quotient (reparametrization ArcFamily) :=
  quotientProjection ArcFamily (arcPoint b)

theorem representative_shape (a b : Label) :
    quotientProjection ArcFamily ⟨representative a b, representative_mem a b⟩ = shape b := by
  apply Quotient.sound
  exact ⟨(calibration a b).symm, fun _ => rfl⟩

theorem continuous_shape : Continuous shape := by
  rw [continuous_iff_continuousAt]
  intro a
  let r (b : Label) : ArcFamily := ⟨representative a b, representative_mem a b⟩
  have hr : ContinuousAt r a := tendsto_subtype_rng.2 (representative_continuousAt a)
  have he : shape = (quotientProjection ArcFamily) ∘ r :=
    funext (fun b => (representative_shape a b).symm)
  rw [he]
  exact (quotientProjection ArcFamily).continuous.continuousAt.comp hr

private noncomputable def labelAlong (t : I) : Label :=
  ⟨(1 + t.val) / 3, by
    have ht := t.prop
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

private theorem continuous_labelAlong : Continuous labelAlong := by
  unfold labelAlong
  exact (show Continuous (fun t : I => (1 + t.val) / 3) by fun_prop).subtype_mk _

theorem quotient_not_weak :
    ¬ IsWeakHomotopyEquivalence (quotientProjection ArcFamily) := by
  let b₀ := labelAlong 0
  let b₁ := labelAlong 1
  have hneq : familyLabel (arcPoint b₀) ≠ familyLabel (arcPoint b₁) := by
    rw [familyLabel_eq b₀ (OrderIso.refl _) _ (ContinuousMap.ext fun _ => rfl),
      familyLabel_eq b₁ (OrderIso.refl _) _ (ContinuousMap.ext fun _ => rfl)]
    change (1 + 0 : ℝ) / 3 ≠ (1 + 1 : ℝ) / 3
    norm_num
  have hjoined : Joined (shape b₀) (shape b₁) :=
    ⟨⟨⟨shape ∘ labelAlong, continuous_shape.comp continuous_labelAlong⟩, rfl, rfl⟩⟩
  exact quotient_not_weakly_equivalent ArcFamily familyLabel continuous_familyLabel familyFirst
    familyTest continuous_familyTest family_plateau family_detect (arcPoint b₀) (arcPoint b₁)
    hneq hjoined

end PathReparametrization

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424474.main) := by
  intro h
  open PathReparametrization in
  have hne : startPoint ≠ endPoint := by
    intro eq
    have hf : (0 : ℝ) = 1 := congrArg Prod.fst eq
    exact zero_ne_one hf
  exact PathReparametrization.quotient_not_weak (h PathReparametrization.Ambient
    PathReparametrization.startPoint PathReparametrization.endPoint hne
    PathReparametrization.ArcFamily PathReparametrization.family_endpoints
    PathReparametrization.family_closed)
