import OMAStatements.S_mo_82810

namespace EquivariantRing

open Complex
open scoped ComplexConjugate

noncomputable section

private abbrev Sphere := {p : ℂ × ℂ // normSq p.1 + normSq p.2 = 1}

private noncomputable def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * I)

private theorem phase_add (t s : ℝ) : phase (t + s) = phase t * phase s := by
  simp [phase, add_mul, Complex.exp_add]

private theorem phase_period (t : ℝ) : phase (t + 2 * Real.pi) = phase t := by
  rw [phase_add]
  simp [phase, Complex.exp_two_pi_mul_I]

private theorem phase_normSq (t : ℝ) : normSq (phase t) = 1 := by
  rw [← Complex.sq_norm, phase, Complex.norm_exp_ofReal_mul_I, one_pow]

private noncomputable def δ : ℝ := 2 * Real.pi / 3
private noncomputable def ω : ℂ := phase δ

private theorem omega_ne_one : ω ≠ 1 := by
  intro h
  have h' : Complex.exp (2 * Real.pi * I * (1 : ℕ) / (3 : ℕ)) = 1 := by
    convert h using 1
    unfold ω phase δ
    push_cast
    congr 1
    ring
  have := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := 1) (N := 3) (by decide)).1 h'
  norm_num at this

private theorem conj_omega_sq : conj ω * conj ω = ω := by
  have hconj : conj ω = phase (-δ) := by
    simp [ω, phase, ← Complex.exp_conj]
  rw [hconj, ← phase_add, ω]
  rw [show -δ + -δ = δ - 2 * Real.pi by unfold δ; ring]
  simpa only [sub_add_cancel] using (phase_period (δ - 2 * Real.pi)).symm

private noncomputable def rotate (p : Sphere) : Sphere :=
  ⟨(ω * p.1.1, ω * p.1.2), by
    simpa only [Complex.normSq_mul, ω, phase_normSq, one_mul] using p.2⟩

private noncomputable def parameter (u : ℝ × ℝ) : Sphere :=
  ⟨((Real.cos u.1 : ℂ) * phase u.2, (Real.sin u.1 : ℂ)), by
    change normSq ((Real.cos u.1 : ℂ) * phase u.2) + normSq (Real.sin u.1 : ℂ) = 1
    rw [normSq_mul, phase_normSq, mul_one]
    simp only [normSq_apply, ofReal_re, ofReal_im, ← pow_two]
    nlinarith [Real.sin_sq_add_cos_sq u.1]⟩

private theorem continuous_parameter : Continuous parameter := by
  apply Continuous.subtype_mk
  exact ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_fst)).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))).prodMk
    (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst))

private theorem parameter_period (t s : ℝ) : parameter (t, s + 2 * Real.pi) = parameter (t, s) := by
  apply Subtype.ext
  simp only [parameter, phase_period]

private theorem parameter_pole (s : ℝ) : parameter (Real.pi / 2, s) = parameter (Real.pi / 2, 0) := by
  apply Subtype.ext
  simp [parameter]

private theorem parameter_rotate (s : ℝ) : parameter (0, s + δ) = rotate (parameter (0, s)) := by
  apply Subtype.ext
  simp [parameter, rotate, phase_add, ω, mul_comm]

private theorem equivariant_has_zero (f : Sphere → ℂ) (hf : Continuous f)
    (heq : ∀ p, f (rotate p) = ω * f p) : ∃ p, f p = 0 := by
  by_contra! hne
  let g : C(ℝ × ℝ, {z : ℂ // z ≠ 0}) :=
    ⟨fun u => ⟨f (parameter u), hne _⟩, (hf.comp continuous_parameter).subtype_mk _⟩
  obtain ⟨F, ⟨_, hF⟩, _⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts g (0, 0)
    (Complex.log (f (parameter (0, 0)))) (Subtype.ext (Complex.exp_log (hne _)))
  have hLift (u : ℝ × ℝ) : Complex.exp (F u) = f (parameter u) :=
    congrArg Subtype.val (congr_fun hF u)
  let cov := Complex.isCoveringMap_exp
  have pole (s : ℝ) : F (Real.pi / 2, s) = F (Real.pi / 2, 0) := by
    apply cov.const_of_comp (g := fun s : ℝ => F (Real.pi / 2, s))
      (F.continuous.comp (continuous_const.prodMk continuous_id))
    intro a b
    apply Subtype.ext
    simp only [hLift, parameter_pole]
  let P (u : ℝ × ℝ) := F (u.1, u.2 + 2 * Real.pi) - F u
  have hp : Continuous P :=
    (F.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub F.continuous
  have hpExp (u : ℝ × ℝ) : Complex.exp (P u) = 1 := by
    rcases u with ⟨t, s⟩
    simp [P, Complex.exp_sub, hLift, parameter_period, hne]
  have periodic (u : ℝ × ℝ) : P u = 0 := by
    have h := cov.const_of_comp hp (fun a b => Subtype.ext ((hpExp a).trans (hpExp b).symm))
      u (Real.pi / 2, 0)
    exact h.trans (by simp [P, pole])
  let D (s : ℝ) := F (0, s + δ) - F (0, s)
  have hd : Continuous D :=
    (F.continuous.comp (continuous_const.prodMk (continuous_id.add continuous_const))).sub
      (F.continuous.comp (continuous_const.prodMk continuous_id))
  have hdExp (s : ℝ) : Complex.exp (D s) = ω := by
    change Complex.exp (F (0, s + δ) - F (0, s)) = ω
    rw [Complex.exp_sub, hLift, hLift, parameter_rotate, heq, mul_div_cancel_right₀ _ (hne _)]
  have hconst (s : ℝ) : D s = D 0 :=
    cov.const_of_comp hd (fun a b => Subtype.ext ((hdExp a).trans (hdExp b).symm)) s 0
  have hperiod : F (0, δ + δ + δ) - F (0, 0) = 0 := by
    simpa [P, (show δ + δ + δ = 2 * Real.pi by unfold δ; ring)] using periodic (0, 0)
  have hfirst : F (0, δ) - F (0, 0) = D 0 := by simp [D]
  have hsecond : F (0, δ + δ) - F (0, δ) = D 0 := hconst δ
  have hthird : F (0, δ + δ + δ) - F (0, δ + δ) = D 0 := hconst (δ + δ)
  have hmul : (3 : ℂ) * D 0 = 0 := by linear_combination hperiod - hfirst - hsecond - hthird
  have hz : D 0 = 0 := (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  exact omega_ne_one (by simpa [hz] using (hdExp 0).symm)

private def TwistedComplex : Type := ℂ

private def value (x : TwistedComplex) : ℂ := x

local instance : NonUnitalNonAssocRing TwistedComplex where
  toAddCommGroup := inferInstanceAs (AddCommGroup ℂ)
  mul x y := (starRingEnd ℂ) (value x * value y)
  zero_mul x := by change conj (0 * value x) = 0; simp
  mul_zero x := by change conj (value x * 0) = 0; simp
  left_distrib x y z := by
    change conj (value x * (value y + value z)) =
      conj (value x * value y) + conj (value x * value z)
    rw [mul_add, map_add]
  right_distrib x y z := by
    change conj ((value x + value y) * value z) =
      conj (value x * value z) + conj (value y * value z)
    rw [add_mul, map_add]

private def first (p : Sphere) : TwistedComplex := p.1.1
private def second (p : Sphere) : TwistedComplex := p.1.2

private def A : NonUnitalSubring (Sphere → TwistedComplex) :=
  NonUnitalSubring.closure {first, second}

private def x : A := ⟨first, NonUnitalSubring.subset_closure (Set.mem_insert _ _)⟩
private def y : A := ⟨second, NonUnitalSubring.subset_closure (Set.mem_insert_of_mem _ rfl)⟩

private theorem continuous_equivariant (a : A) :
    Continuous (fun p => value (a.1 p)) ∧ ∀ p, value (a.1 (rotate p)) = ω * value (a.1 p) := by
  obtain ⟨f, hf⟩ := a
  refine NonUnitalSubring.closure_induction (s := {first, second}) ?_ ?_ ?_ ?_ ?_ hf
  · intro f hf
    rcases Set.mem_insert_iff.mp hf with rfl | hf
    · exact ⟨continuous_fst.comp continuous_subtype_val, fun _ => rfl⟩
    · rw [Set.mem_singleton_iff] at hf
      subst f
      exact ⟨continuous_snd.comp continuous_subtype_val, fun _ => rfl⟩
  · exact ⟨continuous_const, fun _ => by change (0 : ℂ) = ω * 0; simp⟩
  · intro f g _ _ hf hg
    refine ⟨hf.1.add hg.1, fun p => ?_⟩
    change value (f (rotate p)) + value (g (rotate p)) = ω * (value (f p) + value (g p))
    rw [hf.2, hg.2, mul_add]
  · intro f _ hf
    refine ⟨hf.1.neg, fun p => ?_⟩
    change -value (f (rotate p)) = ω * -value (f p)
    rw [hf.2, mul_neg]
  · intro f g _ _ hf hg
    refine ⟨Complex.continuous_conj.comp (hf.1.mul hg.1), fun p => ?_⟩
    change conj (value (f (rotate p)) * value (g (rotate p))) =
      ω * conj (value (f p) * value (g p))
    rw [hf.2, hg.2, show (ω * value (f p)) * (ω * value (g p)) =
      (ω * ω) * (value (f p) * value (g p)) by ring, map_mul, map_mul _ ω ω, conj_omega_sq]

private theorem generated : ∃ s : Finset A, NonUnitalSubring.closure (s : Set A) = ⊤ := by
  classical
  refine ⟨{x, y}, eq_top_iff.mpr ?_⟩
  intro a _
  let inclusion := NonUnitalSubringClass.subtype A
  have hxy : inclusion '' (({x, y} : Finset A) : Set A) = {first, second} := by
    rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
    rfl
  have ha : a.1 ∈ (NonUnitalSubring.closure (({x, y} : Finset A) : Set A)).map inclusion := by
    rw [NonUnitalRingHom.map_closure, hxy]
    exact a.2
  obtain ⟨b, hb, heq⟩ := NonUnitalSubring.mem_map.mp ha
  exact Subtype.ext heq ▸ hb

private theorem idempotent :
    AddSubgroup.closure (Set.range fun ab : A × A => ab.1 * ab.2) = ⊤ := by
  apply eq_top_iff.mpr
  intro a _
  have ha : a = x * (x * a) + y * (y * a) := by
    apply Subtype.ext
    funext p
    change value (a.1 p) = conj (p.1.1 * conj (p.1.1 * value (a.1 p))) +
      conj (p.1.2 * conj (p.1.2 * value (a.1 p)))
    simp only [map_mul, Complex.conj_conj]
    calc
      _ = ((p.1.1 * conj p.1.1) + (p.1.2 * conj p.1.2)) * value (a.1 p) := by
        rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, p.2, Complex.ofReal_one, one_mul]
      _ = _ := by ring
  rw [ha]
  exact add_mem (AddSubgroup.subset_closure ⟨(x, x * a), rfl⟩)
    (AddSubgroup.subset_closure ⟨(y, y * a), rfl⟩)

private def evaluate (p : Sphere) : A →ₙ+* TwistedComplex where
  toFun a := a.1 p
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl

private theorem evaluation_proper (p : Sphere) : TwoSidedIdeal.ker (evaluate p) ≠ ⊤ := by
  intro h
  have hx : x ∈ TwoSidedIdeal.ker (evaluate p) := by rw [h]; trivial
  have hy : y ∈ TwoSidedIdeal.ker (evaluate p) := by rw [h]; trivial
  have hx' : p.1.1 = 0 := (TwoSidedIdeal.mem_ker (evaluate p)).1 hx
  have hy' : p.1.2 = 0 := (TwoSidedIdeal.mem_ker (evaluate p)).1 hy
  have hp := p.2
  simp [hx', hy'] at hp

theorem counterexample : ∃ (R : Type) (_ : NonUnitalNonAssocRing R),
    (∃ s : Finset R, NonUnitalSubring.closure (s : Set R) = ⊤) ∧
    AddSubgroup.closure (Set.range fun ab : R × R => ab.1 * ab.2) = ⊤ ∧
    ∀ a : R, ∃ I : TwoSidedIdeal R, a ∈ I ∧ I ≠ ⊤ := by
  refine ⟨A, inferInstance, generated, idempotent, fun a => ?_⟩
  obtain ⟨hf, heq⟩ := continuous_equivariant a
  obtain ⟨p, hp⟩ := equivariant_has_zero _ hf heq
  exact ⟨TwoSidedIdeal.ker (evaluate p), (TwoSidedIdeal.mem_ker (evaluate p)).2 hp, evaluation_proper p⟩

end

end EquivariantRing

/-- A finitely generated nonassociative ring whose products additively generate
it, and in which every element belongs to a proper two-sided ideal. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82810.main) := by
  intro h
  obtain ⟨R, ringR, hg, hm, hI⟩ := EquivariantRing.counterexample
  letI := ringR
  obtain ⟨a, ha⟩ := h.2.2 R hg hm
  obtain ⟨I, haI, hproper⟩ := hI a
  exact hproper (ha I haI)
