import OMAStatements.S_mo_81109

/-!
The maximum of the supporting affine forms gives the convex support
function. The six-point example has three affine dependencies whose strict
height inequalities contradict one another. Barycentric coordinates cover
the outer triangle, and integer linear separators certify the intersections.
-/

namespace NoncoherentTriangulation

theorem vec_value_five {α : Type*} {m : ℕ} (x : α) (u : Fin m.succ.succ.succ.succ.succ → α) :
    Matrix.vecCons x u 5 =
      Matrix.vecHead (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail u)))) := rfl

theorem vec_value_six {α : Type*} {m : ℕ} (x : α)
    (u : Fin m.succ.succ.succ.succ.succ.succ → α) :
    Matrix.vecCons x u 6 =
      Matrix.vecHead
        (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail u))))) := rfl

end NoncoherentTriangulation

open scoped BigOperators
open OMA.S_mo_81109

namespace NoncoherentTriangulation

private theorem convex_cone {n : ℕ} (A : Fin n → Point) (S : Finset (Fin n)) :
    Convex ℝ (cone A S) := by
  rintro x ⟨c, hc, rfl⟩ y ⟨d, hd, rfl⟩ a b ha hb _
  refine ⟨fun i => a * c i + b * d i, fun i => add_nonneg (mul_nonneg ha (hc i))
    (mul_nonneg hb (hd i)), ?_⟩
  simp only [Finset.smul_sum, add_smul, mul_smul, Finset.sum_add_distrib]

private theorem ray_mem_cone {n : ℕ} (A : Fin n → Point) {S : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ S) : ray (A i) ∈ cone A S := by
  refine ⟨fun j => if j = i then 1 else 0, fun j => by by_cases h : j = i <;> simp [h], ?_⟩
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp
  · intro j _ hji
    simp [hji]

theorem coherent_iff_convex_support {n : ℕ} (A : Fin n → Point) (T : Finset (Finset (Fin n)))
    (hcover : ∀ i, ∃ S ∈ T, i ∈ S) : Coherent A T ↔ HasConvexSupport A T := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨h, hs⟩
    by_cases hT : T.Nonempty
    · let l : Finset (Fin n) → HomogeneousPoint →ₗ[ℝ] ℝ :=
        fun S => if hS : S ∈ T then (hs S hS).choose else 0
      have hl (S) (hS : S ∈ T) :
          (∀ i ∈ S, l S (ray (A i)) = h i) ∧ (∀ i ∉ S, l S (ray (A i)) < h i) := by
        simpa only [l, dif_pos hS] using (hs S hS).choose_spec
      let f := fun v => T.sup' hT (fun U => l U v)
      have hle (S) (hS : S ∈ T) v : l S v ≤ f v := Finset.le_sup' (fun U => l U v) hS
      have hform (S U) (hS : S ∈ T) (hU : U ∈ T) (v) (hv : v ∈ cone A S) :
          l U v ≤ l S v := by
        obtain ⟨c, hc, rfl⟩ := hv
        simp only [map_sum, LinearMap.map_smul, smul_eq_mul]
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left ?_ (hc i)
        rw [(hl S hS).1 i hi]
        by_cases hUi : i ∈ U
        · exact ((hl U hU).1 i hUi).le
        · exact ((hl U hU).2 i hUi).le
      have heq (S) (hS : S ∈ T) (v) (hv : v ∈ cone A S) : f v = l S v :=
        le_antisymm (Finset.sup'_le hT _ fun U hU => hform S U hS hU v hv) (hle S hS v)
      refine ⟨f, ⟨convex_cone A _, ?_⟩, ?_⟩
      · intro x hx y hy a b ha hb hab
        change T.sup' hT (fun U => l U (a • x + b • y)) ≤ a * f x + b * f y
        apply Finset.sup'_le
        intro U hU
        simp only [map_add, LinearMap.map_smul, smul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hle U hU x) ha)
          (mul_le_mul_of_nonneg_left (hle U hU y) hb)
      · intro S hS
        refine ⟨l S, heq S hS, ?_⟩
        intro i hi
        obtain ⟨U, hU, hiU⟩ := hcover i
        rw [heq U hU _ (ray_mem_cone A hiU), (hl U hU).1 i hiU]
        exact (hl S hS).2 i hi
    · refine ⟨fun _ => 0, convexOn_const 0 (convex_cone A _), ?_⟩
      exact fun S hS => (hT ⟨S, hS⟩).elim
  · rintro ⟨h, _, hs⟩
    refine ⟨fun i => h (ray (A i)), ?_⟩
    intro S hS
    obtain ⟨l, hl, hlt⟩ := hs S hS
    exact ⟨l, fun i hi => (hl _ (ray_mem_cone A hi)).symm, hlt⟩

private theorem ray_cycle01 : ray (points 0) + (4 : ℝ) • ray (points 4) =
    ray (points 1) + (4 : ℝ) • ray (points 3) := by
  funext i
  fin_cases i <;> norm_num [ray, points, Pi.add_apply, Pi.smul_apply,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val_succ', vec_value_five, vec_value_six]

private theorem ray_cycle12 : ray (points 1) + (4 : ℝ) • ray (points 5) =
    ray (points 2) + (4 : ℝ) • ray (points 4) := by
  funext i
  fin_cases i <;> norm_num [ray, points, Pi.add_apply, Pi.smul_apply,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val_succ', vec_value_five, vec_value_six]

private theorem ray_cycle20 : ray (points 2) + (4 : ℝ) • ray (points 3) =
    ray (points 0) + (4 : ℝ) • ray (points 5) := by
  funext i
  fin_cases i <;> norm_num [ray, points, Pi.add_apply, Pi.smul_apply,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val_succ', vec_value_five, vec_value_six]

theorem not_coherent_points : ¬ Coherent points triangles := by
  rintro ⟨h, hs⟩
  obtain ⟨l01, hl01, hlt01⟩ := hs {0, 1, 4} (by decide)
  obtain ⟨l12, hl12, hlt12⟩ := hs {1, 2, 5} (by decide)
  obtain ⟨l20, hl20, hlt20⟩ := hs {0, 2, 3} (by decide)
  have h01 := congrArg l01 ray_cycle01
  have h12 := congrArg l12 ray_cycle12
  have h20 := congrArg l20 ray_cycle20
  simp only [map_add, LinearMap.map_smul, smul_eq_mul] at h01 h12 h20
  rw [hl01 0 (by decide), hl01 4 (by decide), hl01 1 (by decide)] at h01
  rw [hl12 1 (by decide), hl12 5 (by decide), hl12 2 (by decide)] at h12
  rw [hl20 2 (by decide), hl20 3 (by decide), hl20 0 (by decide)] at h20
  linarith [hlt01 3 (by decide), hlt12 4 (by decide), hlt20 5 (by decide)]

end NoncoherentTriangulation

open scoped BigOperators
open OMA.S_mo_81109

namespace NoncoherentTriangulation

def vertices (r : Fin 7) : Fin 3 → Fin 6 :=
  ![![0, 1, 4], ![0, 2, 3], ![0, 3, 4], ![1, 2, 5], ![1, 4, 5], ![2, 3, 5], ![3, 4, 5]] r

def simplex (r : Fin 7) : Finset (Fin 6) :=
  {vertices r 0, vertices r 1, vertices r 2}

theorem triangles_eq_image : triangles = Finset.univ.image simplex := by decide

theorem simplex_mem (r : Fin 7) : simplex r ∈ triangles := by
  rw [triangles_eq_image]
  exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩

theorem simplex_card (r : Fin 7) : (simplex r).card = 3 := by
  fin_cases r <;> decide

theorem vertices_mem (r : Fin 7) (i : Fin 3) : vertices r i ∈ simplex r := by
  fin_cases i <;> simp [simplex]

theorem vertex_of_mem_simplex (r : Fin 7) {i : Fin 6} (hi : i ∈ simplex r) :
    ∃ j : Fin 3, vertices r j = i := by
  simp only [simplex, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with h | h | h
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩
  · exact ⟨2, h.symm⟩

theorem points_injective : Function.Injective points := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    norm_num [points, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val_succ', vec_value_five, vec_value_six] at *

theorem all_points_covered (i : Fin 6) : ∃ S ∈ triangles, i ∈ S := by
  have h (j : Fin 6) : ∃ r : Fin 7, j ∈ simplex r := by decide +revert
  obtain ⟨r, hr⟩ := h i
  exact ⟨simplex r, simplex_mem r, hr⟩

noncomputable def barycentric (r : Fin 7) (x y : ℝ) : Fin 3 → ℝ :=
  ![![(2*x+y-4)/4, (2*x+3*y-8)/4, 4-x-y],
    ![(x-2*y)/4, (4-x-2*y)/4, y],
    ![x+y-3, 8-2*x-3*y, x+2*y-4],
    ![(y-x)/4, (4-3*x-y)/4, x],
    ![1-x, 3*x+y-4, 4-2*x-y],
    ![1-y, x-y, 2*y-x],
    ![x-1, y-1, 3-x-y]] r

theorem barycentric_sum (r : Fin 7) (x y : ℝ) :
    ∑ i, barycentric r x y i = 1 := by
  fin_cases r <;>
    norm_num [barycentric, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.cons_val_succ'] <;> ring

theorem barycentric_represents (r : Fin 7) (x y : ℝ) :
    ∑ i, barycentric r x y i • points (vertices r i) = (x, y) := by
  apply Prod.ext <;> fin_cases r <;>
    norm_num [barycentric, points, vertices, Fin.sum_univ_three, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val_succ', vec_value_five, vec_value_six] <;> ring

theorem mem_face_of_barycentric_nonneg (r : Fin 7) (x y : ℝ)
    (h : ∀ i, 0 ≤ barycentric r x y i) : (x, y) ∈ face points (simplex r) := by
  apply mem_convexHull_of_exists_fintype (barycentric r x y) (fun i => points (vertices r i))
    h (barycentric_sum r x y)
  · intro i
    exact ⟨vertices r i, vertices_mem r i, rfl⟩
  · exact barycentric_represents r x y

private theorem affinely_independent_vertices (r : Fin 7) :
    AffineIndependent ℝ (fun i : Fin 3 => points (vertices r i)) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hsum hweighted i
  rw [Finset.weightedVSub_eq_linear_combination Finset.univ hsum] at hweighted
  have hx := congrArg Prod.fst hweighted
  have hy := congrArg Prod.snd hweighted
  fin_cases r
  all_goals
    norm_num [vertices, points, Fin.sum_univ_three, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val_succ', vec_value_five, vec_value_six] at hsum hx hy
    fin_cases i
    · change w 0 = 0
      linarith
    · change w 1 = 0
      linarith
    · change w 2 = 0
      linarith

theorem simplex_affinely_independent (r : Fin 7) :
    AffineIndependent ℝ (fun i : simplex r => points i) := by
  classical
  let f : Fin 3 → simplex r := fun i => ⟨vertices r i, vertices_mem r i⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨v, hv⟩
    obtain ⟨i, hi⟩ := vertex_of_mem_simplex r hv
    exact ⟨i, Subtype.ext hi⟩
  have hinj : Function.Injective f := by
    apply (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, ?_⟩ |>.injective
    rw [Fintype.card_fin, Fintype.card_coe, simplex_card]
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  exact (affineIndependent_equiv e).mp (affinely_independent_vertices r)

end NoncoherentTriangulation

open scoped BigOperators
open OMA.S_mo_81109

namespace NoncoherentTriangulation

private def outerRegion : Set Point := {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 4}

private theorem outerRegion_convex : Convex ℝ outerRegion := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 4 at hx
  change 0 ≤ y.1 ∧ 0 ≤ y.2 ∧ y.1 + y.2 ≤ 4 at hy
  change 0 ≤ a * x.1 + b * y.1 ∧ 0 ≤ a * x.2 + b * y.2 ∧
    (a * x.1 + b * y.1) + (a * x.2 + b * y.2) ≤ 4
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
    add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1), ?_⟩
  calc
    _ = a * (x.1 + x.2) + b * (y.1 + y.2) := by ring
    _ ≤ a * 4 + b * 4 := add_le_add (mul_le_mul_of_nonneg_left hx.2.2 ha)
      (mul_le_mul_of_nonneg_left hy.2.2 hb)
    _ = 4 := by rw [← add_mul, hab, one_mul]

private theorem outerRegion_contains_hull : convexHull ℝ (Set.range points) ⊆ outerRegion := by
  apply convexHull_min _ outerRegion_convex
  rintro _ ⟨i, rfl⟩
  fin_cases i <;>
    norm_num [outerRegion, points, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val_succ', vec_value_five]

private theorem cover_outer_side {x y : ℝ} (hxy : x + y ≤ 4) (hxy3 : 3 ≤ x + y)
    (hx : 4 - x - y ≤ x) (hy : 4 - x - y ≤ y) :
    ∃ r : Fin 7, (x, y) ∈ face points (simplex r) := by
  by_cases h : 8 ≤ 2 * x + 3 * y
  · refine ⟨0, mem_face_of_barycentric_nonneg 0 x y ?_⟩
    intro i
    fin_cases i <;> norm_num [barycentric, Matrix.cons_val_two] <;> linarith
  · refine ⟨2, mem_face_of_barycentric_nonneg 2 x y ?_⟩
    intro i
    fin_cases i <;> norm_num [barycentric, Matrix.cons_val_two] <;> linarith

private theorem cover_left_side {x y : ℝ} (hx : 0 ≤ x) (hxmin : x ≤ y)
    (hxw : x ≤ 4 - x - y) (hx1 : x ≤ 1) :
    ∃ r : Fin 7, (x, y) ∈ face points (simplex r) := by
  by_cases h : 4 ≤ 3 * x + y
  · refine ⟨4, mem_face_of_barycentric_nonneg 4 x y ?_⟩
    intro i
    fin_cases i <;> norm_num [barycentric, Matrix.cons_val_two, Matrix.cons_val_four] <;> linarith
  · refine ⟨3, mem_face_of_barycentric_nonneg 3 x y ?_⟩
    intro i
    fin_cases i <;> norm_num [barycentric, Matrix.cons_val_two, Matrix.cons_val_three] <;> linarith

private theorem cover_bottom_side {x y : ℝ} (hy : 0 ≤ y) (hymin : y ≤ x)
    (hyw : y ≤ 4 - x - y) (hy1 : y ≤ 1) :
    ∃ r : Fin 7, (x, y) ∈ face points (simplex r) := by
  by_cases h : x ≤ 2 * y
  · refine ⟨5, mem_face_of_barycentric_nonneg 5 x y ?_⟩
    intro i
    fin_cases i <;> norm_num [barycentric, Matrix.cons_val_two, vec_value_five] <;> linarith
  · refine ⟨1, mem_face_of_barycentric_nonneg 1 x y ?_⟩
    intro i
    fin_cases i <;> norm_num [barycentric, Matrix.cons_val_two] <;> linarith

private theorem cover_outerRegion {x y : ℝ} (hp : (x, y) ∈ outerRegion) :
    ∃ r : Fin 7, (x, y) ∈ face points (simplex r) := by
  obtain ⟨hx, hy, hxy⟩ := hp
  by_cases hinner : 1 ≤ x ∧ 1 ≤ y ∧ x + y ≤ 3
  · refine ⟨6, mem_face_of_barycentric_nonneg 6 x y ?_⟩
    intro i
    fin_cases i <;> norm_num [barycentric, Matrix.cons_val_two, vec_value_six] <;>
      linarith [hinner.1, hinner.2.1, hinner.2.2]
  have hw (hxw : 4 - x - y ≤ x) (hyw : 4 - x - y ≤ y) : 3 ≤ x + y := by
    by_contra! hh
    exact hinner ⟨by linarith, by linarith, hh.le⟩
  rcases le_total x y with h | h
  · by_cases hxw : x ≤ 4 - x - y
    · apply cover_left_side hx h hxw
      by_contra! hh
      exact hinner ⟨hh.le, by linarith, by linarith⟩
    · have hwx : 4 - x - y ≤ x := le_of_not_ge hxw
      have hwy := hwx.trans h
      exact cover_outer_side hxy (hw hwx hwy) hwx hwy
  · by_cases hyw : y ≤ 4 - x - y
    · apply cover_bottom_side hy h hyw
      by_contra! hh
      exact hinner ⟨by linarith, hh.le, by linarith⟩
    · have hwy : 4 - x - y ≤ y := le_of_not_ge hyw
      have hwx := hwy.trans h
      exact cover_outer_side hxy (hw hwx hwy) hwx hwy

theorem simplex_faces_cover : (⋃ S ∈ triangles, face points S) = convexHull ℝ (Set.range points) := by
  ext z
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨S, _, hz⟩
    apply convexHull_mono _ hz
    exact Set.image_subset_range points S
  · intro hz
    rcases z with ⟨x, y⟩
    obtain ⟨r, hr⟩ := cover_outerRegion (outerRegion_contains_hull hz)
    exact ⟨simplex r, simplex_mem r, hr⟩

end NoncoherentTriangulation

open scoped BigOperators
open OMA.S_mo_81109

namespace NoncoherentTriangulation

private theorem weights_of_face_mem {S : Finset (Fin 6)} {z : Point}
    (hz : z ∈ face points S) :
    ∃ w : Fin 6 → ℝ, (∀ i ∈ S, 0 ≤ w i) ∧
      ∑ i ∈ S, w i = 1 ∧ ∑ i ∈ S, w i • points i = z := by
  unfold face at hz
  rw [← Finset.coe_image] at hz
  obtain ⟨w, hw, hsum, hrepr⟩ := Finset.mem_convexHull'.mp hz
  have hinj : Set.InjOn points (S : Set (Fin 6)) := points_injective.injOn
  rw [Finset.sum_image hinj] at hsum hrepr
  exact ⟨fun i => w (points i), fun i hi => hw _ (Finset.mem_image_of_mem _ hi), hsum, hrepr⟩

private theorem mem_face_of_weights {S : Finset (Fin 6)} {z : Point} {w : Fin 6 → ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hsum : ∑ i ∈ S, w i = 1)
    (hrepr : ∑ i ∈ S, w i • points i = z) : z ∈ face points S := by
  rw [← hrepr, ← Finset.centerMass_eq_of_sum_1 _ _ hsum]
  exact S.centerMass_mem_convexHull hw (hsum.symm ▸ zero_lt_one) fun i hi => ⟨i, hi, rfl⟩

private def score (a b c : ℝ) (z : Point) : ℝ := a * z.1 + b * z.2 + c

private theorem score_of_weights {S : Finset (Fin 6)} {z : Point} {w : Fin 6 → ℝ}
    (hsum : ∑ i ∈ S, w i = 1) (hrepr : ∑ i ∈ S, w i • points i = z)
    (a b c : ℝ) :
    score a b c z = ∑ i ∈ S, w i * score a b c (points i) := by
  have hx : ∑ i ∈ S, w i * (points i).1 = z.1 := by
    simpa only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hrepr
  have hy : ∑ i ∈ S, w i * (points i).2 = z.2 := by
    simpa only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hrepr
  calc
    _ = a * (∑ i ∈ S, w i * (points i).1) + b * (∑ i ∈ S, w i * (points i).2) +
        (∑ i ∈ S, w i) * c := by rw [hx, hy, hsum, one_mul]; rfl
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ => ?_
      unfold score
      ring

private theorem face_mono {S U : Finset (Fin 6)} (h : S ⊆ U) : face points S ⊆ face points U :=
  convexHull_mono (Set.image_mono h)

/-- A separator is nonpositive on the first simplex, nonnegative on the second,
and strictly negative at each vertex of the first simplex outside the second. -/
private theorem face_inter_of_separator (S U : Finset (Fin 6)) (a b c : ℝ)
    (hS : ∀ i ∈ S, score a b c (points i) ≤ 0)
    (hU : ∀ i ∈ U, 0 ≤ score a b c (points i))
    (hstrict : ∀ i ∈ S, i ∉ U → score a b c (points i) < 0) :
    face points S ∩ face points U = face points (S ∩ U) := by
  apply Set.Subset.antisymm
  · rintro z ⟨hzS, hzU⟩
    obtain ⟨w, hw, hsum, hrepr⟩ := weights_of_face_mem hzS
    obtain ⟨v, hv, hvsum, hvrepr⟩ := weights_of_face_mem hzU
    have hzNonneg : 0 ≤ score a b c z := by
      rw [score_of_weights hvsum hvrepr]
      exact Finset.sum_nonneg fun i hi => mul_nonneg (hv i hi) (hU i hi)
    have hzero (i) (hi : i ∈ S) (hni : i ∉ U) : w i = 0 := by
      by_contra hne
      have hwpos : 0 < w i := lt_of_le_of_ne (hw i hi) (Ne.symm hne)
      have hlt : (∑ j ∈ S, w j * score a b c (points j)) < ∑ _ ∈ S, (0 : ℝ) :=
        Finset.sum_lt_sum (fun j hj => mul_nonpos_of_nonneg_of_nonpos (hw j hj) (hS j hj))
          ⟨i, hi, mul_neg_of_pos_of_neg hwpos (hstrict i hi hni)⟩
      have hscorelt : score a b c z < 0 := by
        rw [score_of_weights hsum hrepr a b c]
        simpa only [Finset.sum_const_zero] using hlt
      exact not_lt_of_ge hzNonneg hscorelt
    have hzero' (i) (hi : i ∈ S) (hni : i ∉ S ∩ U) : w i = 0 :=
      hzero i hi (fun hu => hni (Finset.mem_inter.mpr ⟨hi, hu⟩))
    apply mem_face_of_weights (w := w) (fun i hi => hw i (Finset.mem_inter.mp hi).1)
    · exact (Finset.sum_subset Finset.inter_subset_left hzero').trans hsum
    · exact (Finset.sum_subset Finset.inter_subset_left (fun i hi hni =>
        by rw [hzero' i hi hni, zero_smul])).trans hrepr
  · intro z hz
    exact ⟨face_mono Finset.inter_subset_left hz, face_mono Finset.inter_subset_right hz⟩

private def integralPoints : Fin 6 → ℤ × ℤ :=
  ![(4, 0), (0, 4), (0, 0), (2, 1), (1, 2), (1, 1)]

private theorem points_cast (i : Fin 6) :
    points i = (((integralPoints i).1 : ℝ), ((integralPoints i).2 : ℝ)) := by
  fin_cases i <;> norm_num [points, integralPoints, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val_succ', vec_value_five]

private def separatingRows (r s : Fin 7) : ℤ × ℤ × ℤ :=
  ![![(0, 0, 0), (-3, -5, 12), (-2, -3, 8), (-5, -2, 8), (-2, -1, 4), (-4, -6, 15), (-3, -4, 11)],
    ![(0, 0, 0), (0, 0, 0), (1, 2, -4), (-2, 3, 0), (-2, 4, -1), (-1, 2, 0), (-1, 3, -1)],
    ![(0, 0, 0), (0, 0, 0), (0, 0, 0), (-6, -2, 9), (-3, -1, 5), (-2, -3, 7), (-1, -1, 3)],
    ![(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (3, 1, -4), (1, -1, 0), (4, 1, -5)],
    ![(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, -2, 1), (1, 0, -1)],
    ![(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 1, -1)],
    ![(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)]] r s

private def integralScore (r s : Fin 7) (i : Fin 6) : ℤ :=
  let (a, b, c) := separatingRows r s
  a * (integralPoints i).1 + b * (integralPoints i).2 + c

private theorem integralScore_cast (r s : Fin 7) (i : Fin 6) :
    (integralScore r s i : ℝ) =
      score (separatingRows r s).1 (separatingRows r s).2.1 (separatingRows r s).2.2 (points i) := by
  rw [points_cast i]
  unfold integralScore score
  push_cast
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem separatingRows_valid : ∀ r s : Fin 7, r < s → ∀ i : Fin 6,
    (i ∈ simplex r → integralScore r s i ≤ 0) ∧
    (i ∈ simplex s → 0 ≤ integralScore r s i) ∧
    (i ∈ simplex r → i ∉ simplex s → integralScore r s i < 0) := by decide

private theorem simplex_inter_of_lt {r s : Fin 7} (hrs : r < s) :
    face points (simplex r) ∩ face points (simplex s) = face points (simplex r ∩ simplex s) := by
  apply face_inter_of_separator _ _ (separatingRows r s).1
    (separatingRows r s).2.1 (separatingRows r s).2.2
  · intro i hi
    rw [← integralScore_cast]
    exact_mod_cast (separatingRows_valid r s hrs i).1 hi
  · intro i hi
    rw [← integralScore_cast]
    exact_mod_cast (separatingRows_valid r s hrs i).2.1 hi
  · intro i hi hni
    rw [← integralScore_cast]
    exact_mod_cast (separatingRows_valid r s hrs i).2.2 hi hni

theorem simplex_inter (r s : Fin 7) :
    face points (simplex r) ∩ face points (simplex s) = face points (simplex r ∩ simplex s) := by
  rcases lt_trichotomy r s with h | rfl | h
  · exact simplex_inter_of_lt h
  · simp
  · rw [Set.inter_comm, Finset.inter_comm]
    exact simplex_inter_of_lt h

end NoncoherentTriangulation

namespace NoncoherentTriangulation

theorem points_triangulate : Triangulates points triangles := by
  refine ⟨points_injective, all_points_covered, ?_, simplex_faces_cover, ?_⟩
  · intro S hS
    rw [triangles_eq_image] at hS
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hS
    exact ⟨simplex_card r, simplex_affinely_independent r⟩
  · intro S hS U hU
    rw [triangles_eq_image] at hS hU
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hU
    exact simplex_inter r s

end NoncoherentTriangulation

theorem OMA.solution : type_of% @OMA.S_mo_81109.main := by
  refine ⟨fun n A T hT => NoncoherentTriangulation.coherent_iff_convex_support A T hT.2.1,
    NoncoherentTriangulation.points_triangulate, NoncoherentTriangulation.not_coherent_points⟩
