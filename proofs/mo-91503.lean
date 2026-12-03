import OMAStatements.S_mo_91503

namespace OMA.Retention

open OMA.S_mo_91503

/-- The weighted payoff of a graph is at least the guaranteed edge retention
for some graph in the support of any retaining distribution. -/
theorem max_weight_of_retention {n w : ℕ} {G : SimpleGraph (Fin n)} {p : ℝ}
    (h : CanRetain G w p) (weight : Sym2 (Fin n) → ℝ)
    (hw : IsEdgeDistribution G weight) :
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧ HasTreewidthAtMost H w ∧ p ≤ edgeMass H weight := by
  classical
  obtain ⟨_, μ, hnonneg, hsum, hsupport, hretain⟩ := h
  obtain ⟨hwnonneg, hwzero, hwsum⟩ := hw
  let keep (e : Sym2 (Fin n)) : ℝ := ∑ H : SimpleGraph (Fin n), if e ∈ H.edgeSet then μ H else 0
  have hlow (e : Sym2 (Fin n)) : weight e * p ≤ weight e * keep e := by
    by_cases he : e ∈ G.edgeSet
    · exact mul_le_mul_of_nonneg_left (hretain e he) (hwnonneg e)
    · simp [hwzero e he]
  have havg : p ≤ ∑ H : SimpleGraph (Fin n), μ H * edgeMass H weight := by
    calc
      p = ∑ e, weight e * p := by rw [← Finset.sum_mul, hwsum, one_mul]
      _ ≤ ∑ e, weight e * keep e := Finset.sum_le_sum (fun e _ => hlow e)
      _ = ∑ H, μ H * edgeMass H weight := by
        simp only [keep, edgeMass, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro H _
        apply Finset.sum_congr rfl
        intro e _
        split <;> simp [mul_comm]
  by_contra! hno
  have hlt (H : SimpleGraph (Fin n)) (hH : μ H ≠ 0) :
      μ H * edgeMass H weight < μ H * p :=
    mul_lt_mul_of_pos_left (hno H (hsupport H hH).1 (hsupport H hH).2)
      (lt_of_le_of_ne (hnonneg H) (Ne.symm hH))
  have hle (H : SimpleGraph (Fin n)) : μ H * edgeMass H weight ≤ μ H * p := by
    by_cases hH : μ H = 0
    · simp [hH]
    · exact (hlt H hH).le
  have exists_positive : ∃ H, μ H ≠ 0 := by
    by_contra! hz
    simp [hz] at hsum
  obtain ⟨H, hH⟩ := exists_positive
  have hstrict : (∑ H, μ H * edgeMass H weight) < ∑ H, μ H * p :=
    Finset.sum_lt_sum (fun H _ => hle H) ⟨H, Finset.mem_univ H, hlt H hH⟩
  rw [← Finset.sum_mul, hsum, one_mul] at hstrict
  exact (not_lt_of_ge havg) hstrict

end OMA.Retention

namespace OMA.Retention

/-- Finite one-sided minimax. Separate the attainable payoffs from the set of
coordinatewise guarantees. The unbounded positive rays force the separating
functional to have nonnegative coefficients. -/
theorem finite_guarantee {A I : Type*} [Fintype A] [Fintype I] [Nonempty A]
    (row : A → I → ℝ) (p : ℝ)
    (h : ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      ∃ a, p ≤ ∑ i, w i * row a i) :
    ∃ μ : A → ℝ, (∀ a, 0 ≤ μ a) ∧ (∑ a, μ a) = 1 ∧
      ∀ i, p ≤ ∑ a, μ a * row a i := by
  classical
  let C : Set (I → ℝ) := convexHull ℝ (Set.range row)
  let D : Set (I → ℝ) := Set.Ici (fun _ => p)
  have inter : (C ∩ D).Nonempty := by
    by_contra he
    have hdisj : Disjoint C D := Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp he)
    have hD : Convex ℝ D := by
      intro x hx y hy u v hu hv huv i
      change p ≤ u * x i + v * y i
      have hxi : p ≤ x i := hx i
      have hyi : p ≤ y i := hy i
      calc
        p = u * p + v * p := by rw [← add_mul, huv, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hxi hu) (mul_le_mul_of_nonneg_left hyi hv)
    have hclosed : IsClosed D := by
      have eq : D = ⋂ i : I, {x : I → ℝ | p ≤ x i} := by ext x; simp [D, Pi.le_def]
      rw [eq]
      exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
    obtain ⟨f, a, b, ha, hab, hb⟩ :=
      geometric_hahn_banach_compact_closed (convex_convexHull ℝ (Set.range row))
        ((Set.finite_range row).isCompact_convexHull ℝ) hD hclosed hdisj
    let c (i : I) : ℝ := f (Pi.single i 1)
    have fs (y : I → ℝ) : f y = ∑ i, c i * y i := by
      have hy : (∑ i, y i • Pi.single i (1 : ℝ)) = y := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply, mul_ite]
      calc
        f y = f (∑ i, y i • Pi.single i (1 : ℝ)) := congrArg f hy.symm
        _ = _ := by simp [c, map_sum, mul_comm]
    let z : I → ℝ := fun _ => p
    have hz : z ∈ D := fun _ => le_rfl
    have hzc : b < f z := hb z hz
    have cnonneg (i : I) : 0 ≤ c i := by
      by_contra! hn
      let t : ℝ := (f z - b) / (-c i)
      have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hzc.le) (neg_nonneg.mpr hn.le)
      have htd : t * (-c i) = f z - b := div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hn))
      have hpoint : z + t • Pi.single i (1 : ℝ) ∈ D := by
        intro j
        change p ≤ p + t * (Pi.single (M := fun _ : I => ℝ) i (1 : ℝ)) j
        by_cases hij : i = j
        · subst j
          simpa using ht
        · simp [Pi.single_apply, hij, Ne.symm hij]
      have hvalue := hb _ hpoint
      change b < f (z + t • Pi.single i (1 : ℝ)) at hvalue
      simp only [map_add, map_smul, smul_eq_mul] at hvalue
      change b < f z + t * c i at hvalue
      linarith only [hvalue, htd]
    have hCa (x : A) : row x ∈ C := subset_convexHull ℝ _ ⟨x, rfl⟩
    have csum : 0 < ∑ i, c i := by
      by_contra! hle
      have zero (i : I) : c i = 0 := le_antisymm
        ((Finset.single_le_sum (fun j _ => cnonneg j) (Finset.mem_univ i)).trans hle) (cnonneg i)
      obtain ⟨x⟩ := ‹Nonempty A›
      have hz0 : f z = 0 := by simp [fs, zero]
      have hx0 : f (row x) = 0 := by simp [fs, zero]
      linarith only [ha _ (hCa x), hab, hzc, hz0, hx0]
    let w (i : I) := c i / ∑ j, c j
    have wsum : ∑ i, w i = 1 := by simp [w, ← Finset.sum_div, ne_of_gt csum]
    obtain ⟨x, hx⟩ := h w (fun i => div_nonneg (cnonneg i) csum.le) wsum
    have hx' : p ≤ (∑ i, c i * row x i) / ∑ i, c i := by
      simpa [w, div_mul_eq_mul_div, ← Finset.sum_div] using hx
    have hx'' := (le_div_iff₀ csum).mp hx'
    have heq : f z = p * ∑ i, c i := by
      rw [fs, Finset.mul_sum]
      simp [z, mul_comm]
    rw [← heq, ← fs] at hx''
    exact (not_lt_of_ge hx'') ((ha _ (hCa x)).trans (hab.trans hzc))
  obtain ⟨x, hxC, hxD⟩ := inter
  change x ∈ convexHull ℝ (Set.range row) at hxC
  rw [convexHull_range_eq_exists_affineCombination] at hxC
  obtain ⟨s, v, hv, hvsum, hcomb⟩ := hxC
  let μ (a : A) := if a ∈ s then v a else 0
  have hμsum : ∑ a, μ a = 1 := by
    simpa [μ, Finset.sum_filter] using hvsum
  refine ⟨μ, fun a => by by_cases ha : a ∈ s <;> simp [μ, ha, hv], hμsum, fun i => ?_⟩
  have hsmul : (∑ a ∈ s, v a • row a) = x := by
    simpa [affineCombination_eq_centerMass hvsum, Finset.centerMass_eq_of_sum_1 _ _ hvsum] using hcomb
  have heq : (∑ a ∈ s, v a * row a i) = x i := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hsmul i
  have hi : p ≤ x i := hxD i
  rw [← heq] at hi
  simpa [μ, Finset.sum_filter, ite_mul] using hi

end OMA.Retention

namespace OMA.Retention

open OMA.S_mo_91503

/-- Edges incident to a fixed set of vertices admit a star decomposition.
The center bag is the set, and the other bags each add one vertex. -/
theorem treewidth_of_edge_cover {n w : ℕ} (H : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (hs : S.card ≤ w)
    (cover : ∀ ⦃u v⦄, H.Adj u v → u ∈ S ∨ v ∈ S) :
    HasTreewidthAtMost H w := by
  classical
  let T := SimpleGraph.starGraph (0 : Fin (n + 1))
  let bag (i : Fin (n + 1)) := S ∪ Finset.univ.filter (fun v : Fin n => v.succ = i)
  have mem_bag (v : Fin n) (i : Fin (n + 1)) : v ∈ bag i ↔ v ∈ S ∨ v.succ = i := by
    simp [bag]
  refine ⟨n + 1, T, SimpleGraph.isTree_starGraph _, bag, ?_, ?_, ?_⟩
  · intro i
    have hc : (Finset.univ.filter (fun v : Fin n => v.succ = i)).card ≤ 1 := by
      rw [Finset.card_le_one_iff]
      intro u v hu hv
      exact Fin.succ_injective n (((Finset.mem_filter.mp hu).2).trans ((Finset.mem_filter.mp hv).2).symm)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hs hc)
  · intro u v huv
    rcases cover huv with hu | hv
    · exact ⟨v.succ, (mem_bag _ _).2 (.inl hu), (mem_bag _ _).2 (.inr rfl)⟩
    · exact ⟨u.succ, (mem_bag _ _).2 (.inr rfl), (mem_bag _ _).2 (.inl hv)⟩
  · intro v
    by_cases hv : v ∈ S
    · let center : {i // v ∈ bag i} := ⟨0, (mem_bag _ _).2 (.inl hv)⟩
      apply SimpleGraph.Connected.of_isUniversal (v := center)
      intro i hi
      have hzero : (i : Fin (n + 1)) ≠ 0 := fun h => hi ((Subtype.ext h).symm)
      change (SimpleGraph.starGraph (0 : Fin (n + 1))).Adj 0 i.val
      exact SimpleGraph.starGraph_center_adj hzero.symm
    · have uniq (i : {i // v ∈ bag i}) : i.val = v.succ :=
        ((mem_bag _ _).1 i.property).resolve_left hv |>.symm
      refine (SimpleGraph.connected_iff _).2 ⟨?_, ⟨⟨v.succ, (mem_bag _ _).2 (.inr rfl)⟩⟩⟩
      intro i j
      have heq : i = j := Subtype.ext ((uniq i).trans (uniq j).symm)
      subst j
      exact ⟨.nil⟩

theorem treewidth_bot (n w : ℕ) : HasTreewidthAtMost (⊥ : SimpleGraph (Fin n)) w :=
  treewidth_of_edge_cover _ ∅ (by simp) (by simp)

end OMA.Retention

namespace OMA.Retention

open OMA.S_mo_91503

noncomputable def extendZero {A : Type*} (P : A → Prop) (w : {a // P a} → ℝ) (a : A) : ℝ := by
  classical
  exact if ha : P a then w ⟨a, ha⟩ else 0

theorem sum_extendZero_mul {A : Type*} [Fintype A] (P : A → Prop)
    [Fintype (Subtype P)] (w : {a // P a} → ℝ) (f : A → ℝ) :
    (∑ a, extendZero P w a * f a) = ∑ a : Subtype P, w a * f a.val := by
  classical
  calc
    _ = ∑ a ∈ Finset.univ.filter P, extendZero P w a * f a := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : P a <;> simp [extendZero, ha]
    _ = ∑ a : Subtype P, extendZero P w a.val * f a.val :=
      Finset.sum_subtype (Finset.univ.filter P) (by simp) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      simp [extendZero, a.property]

theorem canRetain_of_weighted {n w : ℕ} {G : SimpleGraph (Fin n)} {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ weights, IsEdgeDistribution G weights →
      ∃ H : SimpleGraph (Fin n), H ≤ G ∧ HasTreewidthAtMost H w ∧ p ≤ edgeMass H weights) :
    CanRetain G w p := by
  classical
  let A := {H : SimpleGraph (Fin n) // H ≤ G ∧ HasTreewidthAtMost H w}
  let I := {e : Sym2 (Fin n) // e ∈ G.edgeSet}
  letI : Nonempty A := ⟨⟨⊥, bot_le, treewidth_bot n w⟩⟩
  letI : Fintype A := Fintype.ofFinite _
  letI : Fintype I := Fintype.ofFinite _
  let row (a : A) (i : I) : ℝ := if i.val ∈ a.val.edgeSet then 1 else 0
  have hgame (weight : I → ℝ) (hpos : ∀ i, 0 ≤ weight i) (hsum : ∑ i, weight i = 1) :
      ∃ a : A, p ≤ ∑ i, weight i * row a i := by
    let allWeights := extendZero (fun e => e ∈ G.edgeSet) weight
    have hsum' : ∑ e, allWeights e = 1 := by
      simpa [allWeights] using (sum_extendZero_mul (fun e => e ∈ G.edgeSet) weight (fun _ => 1)).trans (by simpa)
    have hpos' (e) : 0 ≤ allWeights e := by
      by_cases he : e ∈ G.edgeSet <;> simp [allWeights, extendZero, he, hpos]
    have hzero (e) (he : e ∉ G.edgeSet) : allWeights e = 0 := by
      simp [allWeights, extendZero, he]
    obtain ⟨H, hHG, htw, hret⟩ := h allWeights ⟨hpos', hzero, hsum'⟩
    refine ⟨⟨H, hHG, htw⟩, ?_⟩
    have hmass : edgeMass H allWeights = ∑ i : I, weight i * row ⟨H, hHG, htw⟩ i := by
      unfold edgeMass
      calc
        _ = ∑ e, allWeights e * (if e ∈ H.edgeSet then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro e _
          split <;> simp_all
        _ = _ := sum_extendZero_mul _ _ _
    exact hmass ▸ hret
  obtain ⟨μ, hpos, hsum, hret⟩ := finite_guarantee row p hgame
  let allProb := extendZero (fun H => H ≤ G ∧ HasTreewidthAtMost H w) μ
  have hsum' : ∑ H, allProb H = 1 := by
    simpa [allProb] using (sum_extendZero_mul (fun H => H ≤ G ∧ HasTreewidthAtMost H w) μ (fun _ => 1)).trans (by simpa)
  refine ⟨hp, allProb, ?_, hsum', ?_, ?_⟩
  · intro H
    by_cases hH : H ≤ G ∧ HasTreewidthAtMost H w <;> simp [allProb, extendZero, hH, hpos]
  · intro H hne
    by_contra hH
    exact hne (by simp [allProb, extendZero, hH])
  · intro e he
    have hsumE : (∑ H : SimpleGraph (Fin n), if e ∈ H.edgeSet then allProb H else 0) =
        ∑ a : A, μ a * row a ⟨e, he⟩ := by
      calc
        _ = ∑ H, allProb H * (if e ∈ H.edgeSet then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro H _
          split <;> simp_all
        _ = _ := sum_extendZero_mul _ _ _
    rw [hsumE]
    exact hret ⟨e, he⟩

theorem weighted_iff_retention {n w : ℕ} {G : SimpleGraph (Fin n)} {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    CanRetain G w p ↔ ∀ weights, IsEdgeDistribution G weights →
      ∃ H : SimpleGraph (Fin n), H ≤ G ∧ HasTreewidthAtMost H w ∧ p ≤ edgeMass H weights :=
  ⟨fun h => max_weight_of_retention h, canRetain_of_weighted hp⟩

end OMA.Retention

namespace OMA.Retention

open SimpleGraph
open scoped Sym2

/-- The unique tree path between two vertices of a connected induced subtree
stays inside that subtree. -/
theorem tree_path_inside {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {S : Set V} (hS : (T.induce S).Connected) {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (p : T.Path u v) : ∀ x ∈ p.val.support, x ∈ S := by
  obtain ⟨q, hq⟩ := hS.exists_isPath ⟨u, hu⟩ ⟨v, hv⟩
  let f : T.induce S →g T := ⟨Subtype.val, fun h => h⟩
  have hi : Function.Injective f := Subtype.val_injective
  have eq : p = ⟨q.map f, hq.map hi⟩ := (hT.isAcyclic.subsingleton_path _ _).elim _ _
  intro x hx
  rw [eq] at hx
  change x ∈ (q.map f).support at hx
  rw [Walk.support_map] at hx
  obtain ⟨x', _, rfl⟩ := List.mem_map.mp hx
  exact x'.property

/-- If a vertex of a connected subtree minimizes its distance to the root,
then every path from that subtree to the root passes through it. -/
theorem gate_on_path {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} (path : ∀ x : V, T.Path x r)
    {S : Set V} (hS : (T.induce S).Connected)
    {t : V} (ht : t ∈ S) (hmin : ∀ x ∈ S, (path t).val.length ≤ (path x).val.length)
    {j : V} (hj : j ∈ S) : t ∈ (path j).val.support := by
  classical
  by_cases htr : t = r
  · subst t
    exact (path j).val.end_mem_support
  have hnil : ¬(path t).val.Nil := Walk.not_nil_of_ne htr
  let a : V := (path t).val.snd
  have hta : T.Adj t a := Walk.adj_snd hnil
  have htail : (path a).val = (path t).val.tail := by
    exact congrArg Subtype.val ((hT.isAcyclic.subsingleton_path _ _).elim (path a)
      ⟨(path t).val.tail, (path t).property.tail⟩)
  have hanot : a ∉ S := by
    intro ha
    have hc := hmin a ha
    rw [htail] at hc
    have hlen := Walk.length_tail_add_one hnil
    omega
  have hnodup : t ∉ (path t).val.tail.support := by
    have hs := (path t).property.support_nodup
    rw [← Walk.cons_support_tail hnil, List.nodup_cons] at hs
    exact hs.1
  obtain ⟨p, hp, -⟩ := hT.existsUnique_path t j
  by_contra hnot
  let trip := (p.append (path j).val).append (path t).val.tail.reverse
  have hedge : s(t, a) ∈ trip.edges :=
    (SimpleGraph.isBridge_iff_forall_walk_mem_edges.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hta)) trip
  simp only [trip, Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at hedge
  rcases hedge with (hpedge | hjedge) | htedge
  · exact hanot (tree_path_inside hT hS ht hj ⟨p, hp⟩ a (p.snd_mem_support_of_mem_edges hpedge))
  · exact hnot ((path j).val.fst_mem_support_of_mem_edges hjedge)
  · exact hnodup ((path t).val.tail.fst_mem_support_of_mem_edges htedge)

/-- Paths to the root are indexed by distance from their destination. If two
gates lie on one root path, the gate farther from the root lies between the
other one and the start of the path. -/
theorem gate_before_of_depth {V : Type*} [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {r : V} (path : ∀ x : V, T.Path x r) (j x y : V)
    (hx : x ∈ (path j).val.support) (hy : y ∈ (path j).val.support)
    (hdepth : (path x).val.length ≤ (path y).val.length) :
    y ∈ ((path j).val.takeUntil x hx).support := by
  classical
  let p := (path j).val
  have depth (v : V) (hv : v ∈ p.support) :
      (path v).val.length + (p.takeUntil v hv).length = p.length := by
    have eq : (path v).val = p.dropUntil v hv :=
      congrArg Subtype.val ((hT.isAcyclic.subsingleton_path _ _).elim (path v)
        ⟨p.dropUntil v hv, (path j).property.dropUntil hv⟩)
    rw [eq, Nat.add_comm, ← Walk.length_append, Walk.take_spec]
  have hord : (p.takeUntil y hy).length ≤ (p.takeUntil x hx).length := by
    have hdx := depth x hx
    have hdy := depth y hy
    omega
  have e : (p.takeUntil x hx).getVert (p.takeUntil y hy).length = y := by
    rw [Walk.getVert_takeUntil hx hord, Walk.getVert_length_takeUntil hy]
  rw [← e]
  exact Walk.getVert_mem_support _ _

end OMA.Retention

namespace OMA.Retention

open OMA.S_mo_91503 SimpleGraph
open scoped Sym2

noncomputable def neighborsIn {n : ℕ} (H : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (v : Fin n) : Finset (Fin n) := by
  classical
  exact U.filter (H.Adj v)

theorem low_degree_of_treewidth {n w : ℕ} {H : SimpleGraph (Fin n)}
    (h : HasTreewidthAtMost H w) (U : Finset (Fin n)) (hU : U.Nonempty) :
    ∃ v ∈ U, (neighborsIn H U v).card ≤ w := by
  classical
  obtain ⟨m, T, hT, bag, hcard, hedge, hconnected⟩ := h
  obtain ⟨r⟩ := hT.connected.nonempty
  choose walk hwalk _ using (hT.existsUnique_path · r)
  let path (j : Fin m) : T.Path j r := ⟨walk j, hwalk j⟩
  let depth (j : Fin m) := (path j).val.length
  have bagsExist (v : Fin n) : ∃ j : Fin m, v ∈ bag j := by
    obtain ⟨⟨j, hj⟩⟩ := (hconnected v).nonempty
    exact ⟨j, hj⟩
  have closestExists (v : Fin n) :
      ∃ j, v ∈ bag j ∧ ∀ i, v ∈ bag i → depth j ≤ depth i := by
    obtain ⟨j, hj⟩ := bagsExist v
    obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun i => v ∈ bag i) depth ⟨j, by simp [hj]⟩
    exact ⟨b, (Finset.mem_filter.mp hb).2, fun i hi => hmin i (by simp [hi])⟩
  choose first hfirst hmin using closestExists
  obtain ⟨v, hv, hvmax⟩ := Finset.exists_max_image U (fun x => depth (first x)) hU
  refine ⟨v, hv, ?_⟩
  have contained : neighborsIn H U v ⊆ (bag (first v)).erase v := by
    intro u hu
    obtain ⟨huU, huadj⟩ := Finset.mem_filter.mp hu
    obtain ⟨j, hvj, huj⟩ := hedge v u huadj
    have hg₁ := gate_on_path hT path (hconnected u) (hfirst u) (hmin u) huj
    have hg₂ := gate_on_path hT path (hconnected v) (hfirst v) (hmin v) hvj
    have horder := hvmax u huU
    have hbefore := gate_before_of_depth hT path j (first u) (first v) hg₁ hg₂ horder
    exact Finset.mem_erase.mpr ⟨huadj.ne.symm, tree_path_inside hT (hconnected u) huj (hfirst u)
      ⟨(path j).val.takeUntil (first u) hg₁, (path j).property.takeUntil hg₁⟩ _ hbefore⟩
  have hc := (Finset.card_le_card contained).trans (Nat.le_of_eq (Finset.card_erase_of_mem (hfirst v)))
  have hb := hcard (first v)
  omega

noncomputable def insideEdges {n : ℕ} (H : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    Finset (Sym2 (Fin n)) := by
  classical
  exact H.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ U)

theorem mem_insideEdges {n : ℕ} (H : SimpleGraph (Fin n)) (U : Finset (Fin n)) (e : Sym2 (Fin n)) :
    e ∈ insideEdges H U ↔ e ∈ H.edgeSet ∧ ∀ v ∈ e, v ∈ U := by
  classical
  simp [insideEdges]

theorem insideEdges_erase_count {n : ℕ} (H : SimpleGraph (Fin n)) (U : Finset (Fin n))
    {v : Fin n} (hv : v ∈ U) :
    (insideEdges H U).card = (insideEdges H (U.erase v)).card + (neighborsIn H U v).card := by
  classical
  have stay : (insideEdges H U).filter (fun e => v ∉ e) = insideEdges H (U.erase v) := by
    ext e
    simp only [Finset.mem_filter, mem_insideEdges, Finset.mem_erase]
    constructor
    · rintro ⟨⟨he, hU⟩, hnot⟩
      exact ⟨he, fun u hu => ⟨fun eq => hnot (eq ▸ hu), hU _ hu⟩⟩
    · rintro ⟨he, hkeep⟩
      exact ⟨⟨he, fun u hu => (hkeep _ hu).2⟩, fun hn => (hkeep _ hn).1 rfl⟩
  have incident : (insideEdges H U).filter (fun e => v ∈ e) = (neighborsIn H U v).image (fun u => s(v,u)) := by
    ext e
    constructor
    · intro he
      obtain ⟨hin, hvin⟩ := Finset.mem_filter.mp he
      obtain ⟨a, b⟩ := e
      have hu := (mem_insideEdges H U _).1 hin
      have hab : H.Adj a b := hu.1
      have eq : v = a ∨ v = b := by simpa using hvin
      rcases eq with rfl | rfl
      · exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hu.2 b (by simp), hab⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨hu.2 a (by simp), hab.symm⟩, Sym2.eq_swap⟩
    · intro he
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨huU, hadj⟩ := Finset.mem_filter.mp hu
      refine Finset.mem_filter.mpr ⟨(mem_insideEdges _ _ _).2 ⟨hadj, ?_⟩, by simp⟩
      intro x hx
      have eq : x = v ∨ x = u := by simpa using hx
      rcases eq with rfl | rfl
      · exact hv
      · exact huU
  have hinj : Function.Injective (fun u : Fin n => s(v,u)) := by
    intro a b h
    rw [Sym2.eq, Sym2.rel_iff'] at h
    grind
  rw [← Finset.card_filter_add_card_filter_not (fun e => v ∈ e), incident, stay,
    Finset.card_image_of_injective _ hinj, Nat.add_comm]

theorem edge_bound_step (k w : ℕ) :
    (k.choose 2 - (k - w).choose 2) + min w k =
      (k + 1).choose 2 - (k + 1 - w).choose 2 := by
  rw [show (k + 1).choose 2 = k + k.choose 2 by simpa using Nat.choose_succ_succ k 1]
  by_cases h : w ≤ k
  · have step : k + 1 - w = (k - w) + 1 := by omega
    rw [step, show ((k - w) + 1).choose 2 = (k - w) + (k - w).choose 2 by
      simpa using Nat.choose_succ_succ (k - w) 1, min_eq_left h]
    have hm := Nat.choose_le_choose 2 (Nat.sub_le k w)
    omega
  · rw [show k - w = 0 by omega, show k + 1 - w = 0 by omega, min_eq_right (by omega)]
    simp
    omega

theorem treewidth_edge_count {n w : ℕ} {H : SimpleGraph (Fin n)}
    (h : HasTreewidthAtMost H w) : H.edgeSet.ncard ≤ n.choose 2 - (n - w).choose 2 := by
  classical
  have hs (U : Finset (Fin n)) :
      (insideEdges H U).card ≤ U.card.choose 2 - (U.card - w).choose 2 := by
    refine Finset.strongInductionOn U ?_
    intro U ih
    by_cases hU : U.Nonempty
    · obtain ⟨v, hv, hsmall⟩ := low_degree_of_treewidth h U hU
      have hsubset : neighborsIn H U v ⊆ U.erase v := by
        intro u hu
        exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hu).2.ne.symm, (Finset.mem_filter.mp hu).1⟩
      have hmin := le_min hsmall (Finset.card_le_card hsubset)
      rw [insideEdges_erase_count H U hv]
      have ih' := ih (U.erase v) (Finset.erase_ssubset hv)
      have hsize := Finset.card_erase_add_one hv
      rw [← hsize, ← edge_bound_step]
      exact Nat.add_le_add ih' hmin
    · rw [Finset.not_nonempty_iff_eq_empty.mp hU]
      have hempty : insideEdges H (∅ : Finset (Fin n)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨u, v⟩ := e
        exact Finset.notMem_empty u ((mem_insideEdges H _ _).1 he |>.2 u (by simp))
      simp [hempty]
  rw [Set.ncard_eq_toFinset_card' H.edgeSet]
  simpa [insideEdges, SimpleGraph.edgeFinset] using hs Finset.univ

end OMA.Retention

namespace OMA.Retention

open OMA.S_mo_91503
open scoped Sym2

noncomputable def countSamples {A : Type*} {n : ℕ} (S : Finset A)
    (sample : A → SimpleGraph (Fin n)) (e : Sym2 (Fin n)) : ℕ := by
  classical
  exact (S.filter (fun a => e ∈ (sample a).edgeSet)).card

theorem canRetain_of_samples {A : Type*} {n w : ℕ} {G : SimpleGraph (Fin n)} {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (S : Finset A) (hS : S.Nonempty)
    (sample : A → SimpleGraph (Fin n))
    (hsample : ∀ a ∈ S, sample a ≤ G ∧ HasTreewidthAtMost (sample a) w)
    (hedge : ∀ e ∈ G.edgeSet,
      p ≤ (countSamples S sample e : ℝ) / S.card) :
    CanRetain G w p := by
  classical
  let q : ℝ := (S.card : ℝ)⁻¹
  let μ (H : SimpleGraph (Fin n)) : ℝ := ∑ a ∈ S, if sample a = H then q else 0
  have hq : 0 ≤ q := by positivity
  have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  refine ⟨hp, μ, ?_, ?_, ?_, ?_⟩
  · intro H
    apply Finset.sum_nonneg
    intro a _
    split <;> positivity
  · simp only [μ]
    rw [Finset.sum_comm]
    simp [q, hcard]
  · intro H hH
    by_contra! h
    apply hH
    apply Finset.sum_eq_zero
    intro a ha
    have hne : sample a ≠ H := fun eq => h (eq ▸ hsample a ha).1 (eq ▸ hsample a ha).2
    simp [hne]
  · intro e he
    have heq : (∑ H : SimpleGraph (Fin n), if e ∈ H.edgeSet then μ H else 0) =
        ∑ a ∈ S, if e ∈ (sample a).edgeSet then q else 0 := by
      calc
        _ = ∑ H : SimpleGraph (Fin n), ∑ a ∈ S,
            if sample a = H then (if e ∈ (sample a).edgeSet then q else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro H _
          by_cases hn : e ∈ H.edgeSet
          · simp only [hn, if_true, μ]
            apply Finset.sum_congr rfl
            intro a _
            by_cases ha : sample a = H <;> simp [ha, hn]
          · simp only [hn, if_false]
            symm
            apply Finset.sum_eq_zero
            intro a _
            by_cases ha : sample a = H <;> simp [ha, hn]
        _ = _ := by rw [Finset.sum_comm]; simp
    rw [heq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    simpa [countSamples] using hedge e he

theorem worstCaseRetention_in_Icc (n w : ℕ) : worstCaseRetention n w ∈ Set.Icc (0 : ℝ) 1 := by
  unfold worstCaseRetention
  have h : ((n - w).choose 2 : ℝ) ≤ (n.choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_le_choose 2 (Nat.sub_le n w)
  have hn : 0 ≤ ((n - w).choose 2 : ℝ) / (n.choose 2 : ℝ) := by positivity
  have hu : ((n - w).choose 2 : ℝ) / (n.choose 2 : ℝ) ≤ 1 := div_le_one_of_le₀ h (by positivity)
  exact ⟨by linarith, by linarith⟩

theorem complement_pair_fraction {n r : ℕ} (hr : r ≤ n)
    (u v : Fin n) (hne : u ≠ v) :
    (((Finset.univ.powersetCard r).filter (fun B : Finset (Fin n) => u ∈ B ∧ v ∈ B)).card : ℝ) /
      (n.choose r : ℝ) = (r.choose 2 : ℝ) / (n.choose 2 : ℝ) := by
  classical
  let pair : Finset (Fin n) := {u, v}
  have hpair : pair.card = 2 := by simp [pair, hne]
  have hn : 2 ≤ n := by
    simpa [hpair] using Finset.card_le_univ pair
  have equ : (Finset.univ.powersetCard r).filter (fun B : Finset (Fin n) => u ∈ B ∧ v ∈ B) =
      (Finset.univ.powersetCard r).filter (pair ⊆ ·) := by
    apply Finset.filter_congr
    intro B _
    simp [pair, Finset.insert_subset_iff]
  rw [equ]
  by_cases h : 2 ≤ r
  · have hcount := Finset.card_filter_powersetCard_subset pair Finset.univ r (Finset.subset_univ pair)
      (by simpa [hpair] using h)
    rw [hcount, hpair, Finset.card_univ, Fintype.card_fin]
    apply (div_eq_div_iff (by exact_mod_cast (Nat.choose_pos hr).ne') (by exact_mod_cast (Nat.choose_pos hn).ne')).2
    exact_mod_cast (Nat.mul_comm _ _).trans
      ((Nat.choose_mul (n := n) (k := r) h).symm.trans (Nat.mul_comm _ _))
  · have hempty : (Finset.univ.powersetCard r).filter (pair ⊆ ·) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro B hB
      obtain ⟨hc, hsub⟩ := Finset.mem_filter.mp hB
      have hb := Finset.card_le_card hsub
      rw [hpair, (Finset.mem_powersetCard.mp hc).2] at hb
      exact h hb
    rw [hempty, Finset.card_empty, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]
    simp

theorem canRetain_worstCase {n w : ℕ} (G : SimpleGraph (Fin n)) :
    CanRetain G w (worstCaseRetention n w) := by
  classical
  let r := n - w
  let S := (Finset.univ : Finset (Fin n)).powersetCard r
  let sample (B : Finset (Fin n)) := G ⊓ SimpleGraph.fromRel (fun u _ => u ∉ B)
  have hS : S.card = n.choose r := by simp [S, Finset.card_powersetCard]
  have hpos : 0 < S.card := by rw [hS]; exact Nat.choose_pos (Nat.sub_le _ _)
  refine canRetain_of_samples (worstCaseRetention_in_Icc n w) S
    (Finset.card_pos.mp hpos) sample ?_ ?_
  · intro B hB
    refine ⟨inf_le_left, treewidth_of_edge_cover _ Bᶜ ?_ ?_⟩
    · rw [Finset.card_compl, (Finset.mem_powersetCard.mp hB).2, Fintype.card_fin]
      omega
    · intro u v h
      simpa [sample, SimpleGraph.inf_adj, SimpleGraph.fromRel_adj] using
        (SimpleGraph.fromRel_adj (fun u _ => u ∉ B) u v).mp h.2 |>.2
  · intro e he
    obtain ⟨u, v⟩ := e
    have hadj : G.Adj u v := he
    have hpairs : ∀ B : Finset (Fin n), s(u, v) ∈ (sample B).edgeSet ↔ ¬(u ∈ B ∧ v ∈ B) := by
      intro B
      change (sample B).Adj u v ↔ _
      simp [sample, SimpleGraph.inf_adj, SimpleGraph.fromRel_adj, hadj, hadj.ne]
      tauto
    have hpfilter : countSamples S sample s(u,v) =
        (S.filter (fun B => ¬(u ∈ B ∧ v ∈ B))).card := by
      unfold countSamples
      apply congrArg Finset.card
      ext B
      simp only [Finset.mem_filter, hpairs]
    rw [hpfilter]
    have hc := Finset.card_filter_add_card_filter_not (s := S) (fun B => u ∈ B ∧ v ∈ B)
    have hcr : ((S.filter fun B => u ∈ B ∧ v ∈ B).card : ℝ) +
        ((S.filter fun B => ¬(u ∈ B ∧ v ∈ B)).card : ℝ) = S.card := by exact_mod_cast hc
    have hequal := complement_pair_fraction (Nat.sub_le n w) u v hadj.ne
    change ((S.filter fun B => u ∈ B ∧ v ∈ B).card : ℝ) / (n.choose r : ℝ) =
        (r.choose 2 : ℝ) / (n.choose 2 : ℝ) at hequal
    rw [← hS] at hequal
    have htotal : ((S.filter fun B => u ∈ B ∧ v ∈ B).card : ℝ) / S.card +
        ((S.filter fun B => ¬(u ∈ B ∧ v ∈ B)).card : ℝ) / S.card = 1 := by
      rw [← add_div, hcr, div_self (by exact_mod_cast hpos.ne')]
    change 1 - (r.choose 2 : ℝ) / (n.choose 2 : ℝ) ≤ _
    rw [← hequal]
    linarith

end OMA.Retention

namespace OMA.Retention

open OMA.S_mo_91503

noncomputable def edgeIndicator {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℝ)
    (e : Sym2 (Fin n)) : ℝ := by
  classical
  exact if e ∈ G.edgeSet then d else 0

theorem sum_edge_indicator {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℝ) :
    (∑ e, edgeIndicator G d e) = (G.edgeSet.ncard : ℝ) * d := by
  classical
  unfold edgeIndicator
  rw [← Finset.sum_filter]
  have eq : (Finset.univ.filter (fun e => e ∈ G.edgeSet)) = G.edgeFinset := by
    ext e
    simp
  rw [eq, Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card' G.edgeSet]
  rfl

theorem retention_upper_on_complete {n w : ℕ} {p : ℝ}
    (h : CanRetain (⊤ : SimpleGraph (Fin n)) w p) : p ≤ worstCaseRetention n w := by
  classical
  by_cases hn : 2 ≤ n
  · let G : SimpleGraph (Fin n) := ⊤
    let d : ℝ := (n.choose 2 : ℝ)⁻¹
    have hN : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
    let weight := edgeIndicator G d
    have hGcard : G.edgeSet.ncard = n.choose 2 := by
      rw [Set.ncard_eq_toFinset_card' G.edgeSet]
      simpa [G, SimpleGraph.edgeFinset] using (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n))
    have hweight : IsEdgeDistribution G weight := by
      refine ⟨fun e => by by_cases he : e ∈ G.edgeSet <;> simp [weight, edgeIndicator, he, d, inv_nonneg.mpr hN.le],
        fun e he => by simp [weight, edgeIndicator, he], ?_⟩
      change (∑ e, edgeIndicator G d e) = 1
      rw [sum_edge_indicator, hGcard]
      exact mul_inv_cancel₀ hN.ne'
    obtain ⟨H, hHG, htw, hpH⟩ := max_weight_of_retention h weight hweight
    have hmass : edgeMass H weight = (H.edgeSet.ncard : ℝ) / (n.choose 2 : ℝ) := by
      unfold edgeMass
      rw [div_eq_mul_inv, ← sum_edge_indicator]
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : e ∈ H.edgeSet
      · have he' : e ∈ G.edgeSet := SimpleGraph.edgeSet_mono hHG he
        simp [weight, edgeIndicator, he, he', d]
      · simp [edgeIndicator, he]
    have hbound := treewidth_edge_count htw
    have hnat : (n - w).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le _ _)
    have hreal : (H.edgeSet.ncard : ℝ) ≤ (n.choose 2 : ℝ) - ((n - w).choose 2 : ℝ) := by
      rw [← Nat.cast_sub hnat]
      exact_mod_cast hbound
    calc
      p ≤ (H.edgeSet.ncard : ℝ) / (n.choose 2 : ℝ) := hmass ▸ hpH
      _ ≤ ((n.choose 2 : ℝ) - ((n - w).choose 2 : ℝ)) / (n.choose 2 : ℝ) :=
        div_le_div_of_nonneg_right hreal hN.le
      _ = _ := by unfold worstCaseRetention; rw [sub_div, div_self hN.ne']
  · have hp : p ≤ 1 := h.1.2
    unfold worstCaseRetention
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hn)]
    simpa using hp

end OMA.Retention

open OMA.S_mo_91503 in
theorem OMA.solution : type_of% @OMA.S_mo_91503.main := by
  constructor
  · intro n w
    exact ⟨fun G => OMA.Retention.canRetain_worstCase G, fun p h => OMA.Retention.retention_upper_on_complete h⟩
  · intro n w G p hp
    exact OMA.Retention.weighted_iff_retention hp

