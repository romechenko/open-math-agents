import OMAStatements.S_mo_339745

/-!
Work in the uniform closure of maps into finitely many horizontal and
vertical lines. A local perturbation can create a singleton fiber near any
chosen image point. Baire category first provides one map with arbitrarily
small fibers nearby, then gives dense singleton fibers in its image.
-/

namespace RobustFibers

open Set Metric TopologicalSpace

variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]

/-- The fiber of a nearby output stays inside an open neighborhood of the old fiber. -/
theorem fiber_buffer (f : C(X,Y)) (y : Y) {U : Set X} (hU : IsOpen U)
    (hy : ∀ a, f a = y → a ∈ U) :
    ∃ e > 0, ∀ a, dist (f a) y < e → a ∈ U := by
  let K := f '' Uᶜ
  have hK : IsClosed K := ((hU.isClosed_compl.isCompact).image f.continuous).isClosed
  have hyn : y ∈ Kᶜ := by
    rintro ⟨a, ha, he⟩
    exact ha (hy a he)
  obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.mp hK.isOpen_compl y hyn
  refine ⟨e, he, fun a ha => ?_⟩
  by_contra hu
  exact (hsub ha) ⟨a,hu,rfl⟩

/-- A nearby output with a fiber contained in a small ball. -/
def smallNear (x : X) (e d : ℝ) : Set C(X,Y) :=
  {f | ∃ z, dist (f x) (f z) < e ∧ ∀ a, f a = f z → dist a z < d}

theorem isOpen_smallNear (x : X) (e d : ℝ) : IsOpen (smallNear (Y:=Y) x e d) := by
  apply Metric.isOpen_iff.mpr
  intro f hf
  obtain ⟨z, hz, hsmall⟩ := hf
  obtain ⟨r, hr, hguard⟩ := fiber_buffer f (f z) Metric.isOpen_ball hsmall
  let η := min (r/3) ((e-dist (f x) (f z))/3)
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η,hη,?_⟩
  intro g hg
  have hpoint (a : X) : dist (g a) (f a) < η :=
    (ContinuousMap.dist_apply_le_dist a).trans_lt hg
  refine ⟨z, ?_, ?_⟩
  · have htri := dist_triangle4 (g x) (f x) (f z) (g z)
    rw [dist_comm (f z) (g z)] at htri
    have hle := min_le_right (r/3) ((e-dist (f x) (f z))/3)
    change η ≤ _ at hle
    linarith [hpoint x, hpoint z]
  · intro a ha
    apply hguard a
    have htri := dist_triangle (f a) (g a) (f z)
    rw [show dist (g a) (f z) = dist (g z) (f z) by rw [ha],
      dist_comm (f a) (g a)] at htri
    have hle := min_le_left (r/3) ((e-dist (f x) (f z))/3)
    change η ≤ _ at hle
    linarith [hpoint a, hpoint z]

/-- Values with a singleton fiber, as a subset of the image. -/
def singletonValues (f : C(X,Y)) : Set (range f) :=
  {y | ∃ z, f z = y.val ∧ ∀ a, f a = y.val → a = z}

/-- Values whose entire fiber fits in some sufficiently small ball. -/
def smallValues (f : C(X,Y)) (d : ℝ) : Set (range f) :=
  {y | ∃ z, ∀ a, f a = y.val → dist a z < d}

theorem isOpen_smallValues (f : C(X,Y)) (d : ℝ) : IsOpen (smallValues f d) := by
  apply Metric.isOpen_iff.mpr
  intro y hy
  obtain ⟨z,hz⟩ := hy
  obtain ⟨r,hr,hguard⟩ := fiber_buffer f y.val Metric.isOpen_ball hz
  refine ⟨r,hr,fun v hv => ⟨z,fun a ha => ?_⟩⟩
  apply hguard a
  rw [ha]
  exact hv

private noncomputable def tolerance (n : ℕ) : ℝ := 1/(n+1)

private theorem tolerance_pos (n : ℕ) : 0 < tolerance n := by unfold tolerance; positivity

/-- A dense family of local perturbations supplies a map with dense singleton fibers. -/
theorem exists_dense_singleton [CompleteSpace Y] [Nonempty X] [SeparableSpace X]
    (P : Set C(X,Y)) (hP : P.Nonempty)
    (perturb : ∀ f ∈ P, ∀ x (e η : ℝ), 0 < e → 0 < η →
      ∃ g ∈ P, dist f g < η ∧ ∃ z, dist (g x) (g z) < e ∧ ∀ a, g a = g z → a = z) :
    ∃ f : C(X,Y), Dense (singletonValues f) := by
  obtain ⟨p,hp⟩ := hP
  let C := closure P
  let : CompleteSpace C := isClosed_closure.completeSpace_coe
  let : Nonempty C := ⟨⟨p, subset_closure hp⟩⟩
  let x := TopologicalSpace.denseSeq X
  let A : ℕ × ℕ → Set C := fun j => Subtype.val ⁻¹' smallNear (x j.1)
    (tolerance j.2) (tolerance j.2)
  have hAopen : ∀ j, IsOpen (A j) := fun j =>
    (isOpen_smallNear _ _ _).preimage continuous_subtype_val
  have hAdense (j : ℕ × ℕ) : Dense (A j) := by
    apply Metric.dense_iff.mpr
    intro f η hη
    obtain ⟨p,hp,hclose⟩ := Metric.mem_closure_iff.mp f.property _ (show 0 < η/2 by positivity)
    obtain ⟨g,hg,hgclose,z,hz,hunique⟩ := perturb p hp (x j.1) (tolerance j.2) (η/2)
      (tolerance_pos _) (by positivity)
    let g' : C := ⟨g,subset_closure hg⟩
    refine ⟨g', ?_, ⟨z,hz,fun a ha => ?_⟩⟩
    · change dist g f.val < η
      rw [dist_comm]
      exact (dist_triangle f.val p g).trans_lt (by linarith)
    · rw [hunique a ha, dist_self]
      exact tolerance_pos _
  obtain ⟨f,hf⟩ := (dense_iInter_of_isOpen hAopen hAdense).nonempty
  let v : X → range f.val := fun p => ⟨f.val p, mem_range_self p⟩
  have hv : Continuous v := f.val.continuous.subtype_mk _
  have hv_surj : Function.Surjective v := by
    intro y
    obtain ⟨p,hp⟩ := y.property
    exact ⟨p,Subtype.ext hp⟩
  have hx : DenseRange (v ∘ x) := hv_surj.denseRange.comp
    (TopologicalSpace.denseRange_denseSeq X) hv
  let : CompactSpace (range f.val) := isCompact_iff_compactSpace.mp (isCompact_range f.val.continuous)
  refine ⟨f.val, ?_⟩
  have HD (m : ℕ) : Dense (smallValues f.val (tolerance m)) := by
    apply Metric.dense_iff.mpr
    intro y e he
    obtain ⟨k,hk⟩ := Metric.denseRange_iff.mp hx y (e/2) (by positivity)
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt
      (lt_min (half_pos he) (tolerance_pos m))
    change tolerance n < _ at hn
    have hsmall := Set.mem_iInter.mp hf (k,n)
    obtain ⟨z,hxz,hz⟩ : f.val ∈ smallNear (x k) (tolerance n) (tolerance n) := hsmall
    refine ⟨v z, ?_, z, fun a ha => ?_⟩
    · change dist (f.val z) y.val < e
      have htri := dist_triangle y.val (f.val (x k)) (f.val z)
      change dist y.val (f.val (x k)) < e/2 at hk
      rw [dist_comm]
      exact htri.trans_lt (by linarith [hn.trans_le (min_le_left _ _)])
    · exact (hz a ha).trans (hn.trans_le (min_le_right _ _))
  apply (dense_iInter_of_isOpen (fun n => isOpen_smallValues f.val (tolerance n)) HD).mono
  intro y hy
  obtain ⟨z,hz⟩ := y.property
  refine ⟨z,hz,fun a ha => ?_⟩
  by_contra hne
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos (dist_pos.mpr hne))
  obtain ⟨b,hb⟩ := Set.mem_iInter.mp hy n
  have htri := dist_triangle a b z
  rw [dist_comm b z] at htri
  change tolerance n < _ at hn
  linarith [hb a ha,hb z hz]

end RobustFibers

namespace RobustFibers

open Set Metric

variable {X : Type*} [MetricSpace X]

/-- Maps whose image lies in finitely many horizontal and vertical lines. -/
def finiteLines : Set C(X, ℝ × ℝ) :=
  {f | ∃ V H : Set ℝ, V.Finite ∧ H.Finite ∧ ∀ a, (f a).1 ∈ V ∨ (f a).2 ∈ H}

/-- A local change on a horizontal line creates a value with one preimage. -/
private theorem perturb_horizontal [CompactSpace X] [Nonempty X] (f : C(X, ℝ × ℝ)) (z : X) {V H : Set ℝ}
    (hV : V.Finite) (hH : H.Finite) (hf : ∀ a, (f a).1 ∈ V ∨ (f a).2 ∈ H)
    (hz : (f z).1 ∉ V) (η : ℝ) (hη : 0 < η) :
    ∃ g ∈ finiteLines, dist f g < η ∧ ∀ a, g a = g z → a = z := by
  let p := f z
  have hp₂ : p.2 ∈ H := (hf z).resolve_left hz
  let H' := H \ {p.2}
  have hH' : IsClosed H' := (hH.sdiff (t := {p.2})).isClosed
  have hp₁ : p.1 ∈ Vᶜ := hz
  have hpH' : p.2 ∈ H'ᶜ := by simp [H']
  have h₁ : Continuous fun a => (f a).1 := continuous_fst.comp f.continuous
  have h₂ : Continuous fun a => (f a).2 := continuous_snd.comp f.continuous
  let U := ((fun a => (f a).1) ⁻¹' Vᶜ) ∩
    (((fun a => (f a).2) ⁻¹' H'ᶜ) ∩ (f ⁻¹' ball p η))
  have hU : IsOpen U := (h₁.isOpen_preimage _ hV.isClosed.isOpen_compl).inter
    ((h₂.isOpen_preimage _ hH'.isOpen_compl).inter (f.continuous.isOpen_preimage _ isOpen_ball))
  have hzU : z ∈ U := ⟨hp₁,hpH',mem_ball_self hη⟩
  obtain ⟨R,hR,hRU⟩ := Metric.isOpen_iff.mp hU z hzU
  have hnear (a : X) (ha : dist a z < R) : (f a).2 = p.2 ∧ dist (f a) p < η := by
    obtain ⟨haV,haH,haη⟩ : a ∈ U := hRU ha
    have hHmem : (f a).2 ∈ H := (hf a).resolve_left haV
    exact ⟨by_contra (fun hne => haH ⟨hHmem,hne⟩), haη⟩
  obtain ⟨r,hr,hrH⟩ := Metric.isOpen_iff.mp hH'.isOpen_compl p.2 hpH'
  let height := min r η / 2
  have hl : 0 < height := half_pos (lt_min hr hη)
  have hle : height < η := by dsimp [height]; linarith [min_le_right r η]
  have hlt : height < r := by dsimp [height]; linarith [min_le_left r η]
  have htipH : p.2+height ∉ H := by
    intro hh
    have hm : p.2+height ∈ ball p.2 r := by
      change dist (p.2+height) p.2 < r
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hl]
      exact hlt
    exact (hrH hm) ⟨hh, by
      change p.2+height ≠ p.2
      linarith⟩
  let k (a : X) := dist a z / R
  let b (a : X) := min 1 (max 0 (2-2*k a))
  let t (a : X) := max 0 (1-2*k a)
  have hk (a : X) : 0 ≤ k a := div_nonneg dist_nonneg hR.le
  have kb₀ (a : X) : 0 ≤ b a := le_min (by norm_num) (le_max_left _ _)
  have kb₁ (a : X) : b a ≤ 1 := min_le_left _ _
  have kt₀ (a : X) : 0 ≤ t a := le_max_left _ _
  have kt₁ (a : X) : t a ≤ 1 := max_le (by norm_num) (by linarith [hk a])
  have hb_ne (a : X) (ha : b a ≠ 0) : dist a z < R := by
    by_contra! hnon
    have hka : 1 ≤ k a := (le_div_iff₀ hR).mpr (by simpa using hnon)
    have hb0 : b a = 0 := by dsimp [b]; rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
    exact ha hb0
  have ht_pos (a : X) (ha : t a ≠ 0) : 0 < 1-2*k a := by
    have hp : 0 < t a := lt_of_le_of_ne (kt₀ a) ha.symm
    exact ((lt_max_iff.mp hp).resolve_left (lt_irrefl _))
  have ht_ne (a : X) (ha : t a ≠ 0) : b a = 1 := by
    have hp := ht_pos a ha
    dsimp [b]
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  have ht_one (a : X) (ha : t a = 1) : a = z := by
    have hp := ht_pos a (by rw [ha]; norm_num)
    have he : t a = 1-2*k a := max_eq_right hp.le
    have hk0 : k a = 0 := by linarith
    exact dist_eq_zero.mp ((div_eq_zero_iff.mp hk0).resolve_right hR.ne')
  have hbz : b z = 1 := by norm_num [b,k]
  have htz : t z = 1 := by norm_num [t,k]
  have hk_cont : Continuous k := (continuous_id.dist continuous_const).div_const R
  have hb_cont : Continuous b := continuous_const.min (continuous_const.max
    (continuous_const.sub (continuous_const.mul hk_cont)))
  have ht_cont : Continuous t := continuous_const.max (continuous_const.sub (continuous_const.mul hk_cont))
  let g : C(X, ℝ × ℝ) := ⟨fun a => ((1-b a)*(f a).1 + b a*p.1, (f a).2+height*t a),
    (((continuous_const.sub hb_cont).mul h₁).add (hb_cont.mul continuous_const)).prodMk
      (h₂.add (continuous_const.mul ht_cont))⟩
  have g_tip : g z = (p.1,p.2+height) := by
    change ((1-b z)*(f z).1+b z*p.1, (f z).2+height*t z) = (p.1,p.2+height)
    simp [hbz, htz, p]
  have g_in_old (a : X) (ht : t a = 0) : (g a).1 ∈ V ∨ (g a).2 ∈ H := by
    by_cases he : b a = 0
    · have hh : g a = f a := by
        change ((1-b a)*(f a).1+b a*p.1, (f a).2+height*t a) = f a
        simp [he,ht]
      rw [hh]
      exact hf a
    · right
      change (f a).2+height*t a ∈ H
      rw [ht,mul_zero,add_zero,(hnear a (hb_ne a he)).1]
      exact hp₂
  have g_finite : g ∈ finiteLines := by
    refine ⟨insert p.1 V,H,hV.insert _,hH,fun a => ?_⟩
    by_cases ht : t a = 0
    · exact (g_in_old a ht).imp (mem_insert_of_mem _) id
    · left
      change (1-b a)*(f a).1+b a*p.1 ∈ insert p.1 V
      simp [ht_ne a ht]
  have g_close : dist f g < η := by
    apply ContinuousMap.dist_lt_of_nonempty
    intro a
    rw [dist_comm, Prod.dist_eq, max_lt_iff]
    have hfirst : (g a).1-(f a).1 = b a*(p.1-(f a).1) := by
      change (1-b a)*(f a).1+b a*p.1-(f a).1 = _
      ring
    have hsecond : (g a).2-(f a).2 = height*t a := by
      change (f a).2+height*t a-(f a).2 = _
      ring
    rw [Real.dist_eq, Real.dist_eq, hfirst, hsecond, abs_mul, abs_mul,
      abs_of_nonneg (kb₀ a), abs_of_pos hl, abs_of_nonneg (kt₀ a)]
    constructor
    · by_cases hba : b a = 0
      · simpa [hba] using hη
      · have hp := (hnear a (hb_ne a hba)).2
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_sub_comm] at hp
        exact (mul_le_of_le_one_left (abs_nonneg _) (kb₁ a)).trans_lt hp.1
    · exact (mul_le_of_le_one_right hl.le (kt₁ a)).trans_lt hle
  refine ⟨g,g_finite,g_close,fun a ha => ?_⟩
  have ht : t a ≠ 0 := by
    intro ht
    have he := g_in_old a ht
    rw [ha,g_tip] at he
    exact he.elim hp₁ htipH
  have hb := ht_ne a ht
  have hbpos : b a ≠ 0 := by rw [hb]; norm_num
  have hs := congrArg Prod.snd (ha.trans g_tip)
  change (f a).2+height*t a = p.2+height at hs
  rw [(hnear a (hb_ne a hbpos)).1] at hs
  apply ht_one a
  apply mul_left_cancel₀ hl.ne'
  linarith


private def swapMap (f : C(X, ℝ × ℝ)) : C(X, ℝ × ℝ) :=
  ⟨fun a => (f a).swap, (continuous_snd.comp f.continuous).prodMk
    (continuous_fst.comp f.continuous)⟩

private theorem swapMap_swapMap (f : C(X, ℝ × ℝ)) : swapMap (swapMap f) = f := by
  ext a <;> rfl

private theorem swapMap_dist [CompactSpace X] (f g : C(X, ℝ × ℝ)) : dist (swapMap f) (swapMap g) = dist f g := by
  simp only [ContinuousMap.dist_eq_iSup]
  congr 1
  funext a
  rw [Prod.dist_eq, Prod.dist_eq]
  exact max_comm _ _

private theorem swapMap_finite {f : C(X, ℝ × ℝ)} (hf : f ∈ finiteLines) : swapMap f ∈ finiteLines := by
  obtain ⟨V,H,hV,hH,h⟩ := hf
  exact ⟨H,V,hH,hV,fun a => (h a).symm⟩

/-- Connectedness lets us choose a nearby image point away from crossings. -/
private theorem exists_regular [PreconnectedSpace X] (f : C(X, ℝ × ℝ)) (x : X)
    {V H : Set ℝ} (hV : V.Finite) (hH : H.Finite) (hconst : ¬ ∀ a, f a = f x)
    (r : ℝ) (hr : 0 < r) : ∃ z, dist (f z) (f x) < r ∧ ((f z).1 ∉ V ∨ (f z).2 ∉ H) := by
  by_contra hnone
  let F := (V ×ˢ H) \ {f x}
  have hF : IsClosed F := (hV.prod hH).sdiff.isClosed
  have hfib : f ⁻¹' (ball (f x) r \ F) = f ⁻¹' {f x} := by
    ext a
    constructor
    · rintro ⟨ha, hna⟩
      change f a = f x
      by_contra hne
      apply hna
      have hboth : ¬ ((f a).1 ∉ V ∨ (f a).2 ∉ H) := fun h => hnone ⟨a,ha,h⟩
      push Not at hboth
      exact ⟨hboth,hne⟩
    · intro ha
      have he : f a = f x := ha
      change f a ∈ ball (f x) r \ F
      rw [he]
      exact ⟨mem_ball_self hr, fun h => h.2 rfl⟩
  have ho : IsOpen (f ⁻¹' {f x}) := by
    rw [← hfib]
    exact (isOpen_ball.sdiff hF).preimage f.continuous
  have hc : IsClopen (f ⁻¹' {f x}) := ⟨isClosed_singleton.preimage f.continuous, ho⟩
  have hall := hc.eq_univ ⟨x, rfl⟩
  apply hconst
  intro a
  exact show a ∈ f ⁻¹' {f x} from (hall.symm ▸ mem_univ a)

theorem finiteLines_nonempty : (finiteLines (X:=X)).Nonempty := by
  refine ⟨ContinuousMap.const X (0,0), ∅, {0}, finite_empty, finite_singleton _, fun a => ?_⟩
  exact Or.inr rfl

/-- Finite-line maps can be approximated by maps with a chosen nearby singleton fiber. -/
theorem finiteLines_perturb [CompactSpace X] [Nonempty X] [PreconnectedSpace X] (f : C(X, ℝ × ℝ)) (hf : f ∈ finiteLines)
    (x : X) (e η : ℝ) (he : 0 < e) (hη : 0 < η) :
      ∃ g ∈ finiteLines, dist f g < η ∧ ∃ z, dist (g x) (g z) < e ∧ ∀ a, g a = g z → a = z := by
  classical
  by_cases hconst : ∀ a, f a = f x
  · have hcover (a : X) : (f a).1 ∈ (∅ : Set ℝ) ∨ (f a).2 ∈ ({(f x).2} : Set ℝ) := by
      rw [hconst a]
      exact Or.inr rfl
    obtain ⟨g,hg,hclose,hz⟩ := perturb_horizontal f x finite_empty (finite_singleton _)
      hcover (by simp) η hη
    exact ⟨g,hg,hclose,x,by simpa using he,hz⟩
  obtain ⟨V,H,hV,hH,hcover⟩ := hf
  obtain ⟨z,hz,hreg⟩ := exists_regular f x hV hH hconst (e/3) (by positivity)
  let small := min η (e/3)
  have hsmall : 0 < small := lt_min hη (by positivity)
  have hnew : ∃ g ∈ finiteLines, dist f g < small ∧ ∀ a, g a = g z → a = z := by
    rcases hreg with h | h
    · exact perturb_horizontal f z hV hH hcover h small hsmall
    · obtain ⟨g,hg,hclose,hs⟩ := perturb_horizontal (swapMap f) z hH hV
        (fun a => (hcover a).symm) h small hsmall
      refine ⟨swapMap g, swapMap_finite hg, ?_, fun a ha => ?_⟩
      · rwa [← swapMap_dist f (swapMap g), swapMap_swapMap]
      · apply hs a
        simpa [swapMap] using congrArg Prod.swap ha
  obtain ⟨g,hg,hclose,hs⟩ := hnew
  refine ⟨g,hg,hclose.trans_le (min_le_left _ _),z,?_ ,hs⟩
  have h₁ : dist (g x) (f x) < e/3 := by
    rw [dist_comm]
    exact (ContinuousMap.dist_apply_le_dist x).trans_lt (hclose.trans_le (min_le_right _ _))
  have h₂ : dist (f z) (g z) < e/3 :=
    (ContinuousMap.dist_apply_le_dist z).trans_lt (hclose.trans_le (min_le_right _ _))
  have htri := dist_triangle4 (g x) (f x) (f z) (g z)
  rw [dist_comm (f x) (f z)] at htri
  linarith

end RobustFibers

open Set TopologicalSpace RobustFibers

/-- There is a map whose singleton fibers are dense in its image. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339745.main) := by
  intro h
  have hdim : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank]
    norm_num
  have hs : IsConnected OMA.S_mo_339745.Sphere :=
    isConnected_sphere hdim 0 (by norm_num)
  let : ConnectedSpace OMA.S_mo_339745.Sphere := isConnected_iff_connectedSpace.mp hs
  obtain ⟨f,hf⟩ := exists_dense_singleton (finiteLines (X := OMA.S_mo_339745.Sphere))
    finiteLines_nonempty finiteLines_perturb
  obtain ⟨V,hV,ho,hm⟩ := h f
  obtain ⟨y,hy,hyV⟩ := hf.exists_mem_open ho hV
  obtain ⟨z,_,hz⟩ := hy
  obtain ⟨a,b,hab,ha,hb⟩ := hm y hyV
  exact hab ((hz a ha).trans (hz b hb).symm)
