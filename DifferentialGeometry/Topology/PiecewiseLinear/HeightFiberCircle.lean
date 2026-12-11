/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Combinatorics.HeightConnectivity
public import DifferentialGeometry.Topology.Connected.CompactIntersection
public import DifferentialGeometry.Topology.Connected.Dense
public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodRetraction
public import DifferentialGeometry.Topology.PiecewiseLinear.HeightLevelLink
public import DifferentialGeometry.Topology.PiecewiseLinear.LevelPolygons
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Order.IntermediateValue
public import DifferentialGeometry.Topology.PiecewiseLinear.Cone
public import DifferentialGeometry.Topology.PiecewiseLinear.LocalLinePolyhedron
public import DifferentialGeometry.Topology.PiecewiseLinear.SingularLevelPolygons
public import DifferentialGeometry.Topology.PiecewiseLinear.SphereDisk
public import DifferentialGeometry.Topology.PiecewiseLinear.Subcomplex
public import DifferentialGeometry.Topology.SimplicialComplex.EdgeConnectivity
public import DifferentialGeometry.Topology.SimplicialComplex.PuncturedConnected

public section

section
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mem_restrict_affine_lt_vertices_iff
    (K : Geometry.SimplicialComplex ℝ E) (a : E →ᵃ[ℝ] ℝ) (r : ℝ) {v : E} :
    v ∈ (restrict K {x | a x < r}).vertices ↔ v ∈ K.vertices ∧ a v < r := by
  change ({v} ∈ K.faces ∧ convexHull ℝ (({v} : Finset E) : Set E) ⊆ {x | a x < r}) ↔ _
  simp only [Finset.coe_singleton, convexHull_singleton, singleton_subset_iff, mem_ofPred_eq]
  rfl

theorem mem_restrict_affine_lt_faces_iff
    (K : Geometry.SimplicialComplex ℝ E) (a : E →ᵃ[ℝ] ℝ) (r : ℝ) {s : Finset E} :
    s ∈ (restrict K {x | a x < r}).faces ↔ s ∈ K.faces ∧ ∀ v ∈ s, a v < r := by
  constructor
  · rintro ⟨hs, hsub⟩
    exact ⟨hs, fun v hv => hsub (subset_convexHull ℝ _ hv)⟩
  · rintro ⟨hs, hverts⟩
    exact ⟨hs, convexHull_min hverts ((convex_Iio r).affine_preimage a)⟩

theorem subcomplexBarycentricMass_pos_on_affine_lt
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (a : E →ᵃ[ℝ] ℝ) (r : ℝ) {x : E} (hx : x ∈ K.space ∩ {x | a x < r}) :
    0 < subcomplexBarycentricMass K (restrict K {x | a x < r}) x := by
  classical
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex K hx.1
  have hxc := DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull s hxs
  obtain ⟨v, hvs, hvr⟩ : ∃ v ∈ s, a v < r := by
    by_contra h
    push Not at h
    have hsub : convexHull ℝ (s : Set E) ⊆ {y | r ≤ a y} :=
      convexHull_min h ((convex_Ici r).affine_preimage a)
    exact not_lt_of_ge (show r ≤ a x from hsub hxc) (show a x < r from hx.2)
  have hvL : v ∈ (restrict K {x | a x < r}).vertices := by
    refine ⟨K.down_closed hs (Finset.singleton_subset_iff.mpr hvs)
      (Finset.singleton_nonempty v), ?_⟩
    simpa only [Finset.coe_singleton, convexHull_singleton, singleton_subset_iff, mem_ofPred_eq]
        using hvr
  rw [subcomplexBarycentricMass_eq_sum_filter K _ hs hxc]
  exact Finset.sum_pos' (fun w hw => weights_nonneg hxc (Finset.mem_filter.mp hw).1)
    ⟨v, Finset.mem_filter.mpr ⟨hvs, hvL⟩, (mem_openSimplex_self_iff (K.indep hs) hxc).mp hxs v hvs⟩

theorem subcomplexBarycentricProjection_mem_restrict_affine_lt
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (a : E →ᵃ[ℝ] ℝ) (r : ℝ) {x : E} (hx : x ∈ K.space ∩ {x | a x < r}) :
    subcomplexBarycentricProjection K (restrict K {x | a x < r}) x ∈
      (restrict K {x | a x < r}).space := by
  classical
  let L := restrict K {x | a x < r}
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx.1
  have hp := subcomplexBarycentricProjection_mem_convexHull_filter K L hs hxs
    (subcomplexBarycentricMass_pos_on_affine_lt K a r hx)
  have hne : (s.filter fun v => v ∈ L.vertices).Nonempty :=
    Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨_, hp⟩)
  refine L.convexHull_subset_space ⟨K.down_closed hs (Finset.filter_subset _ _) hne, ?_⟩ hp
  apply convexHull_min _ ((convex_Iio r).affine_preimage a)
  intro v hv
  exact restrict_space_subset K _ (L.vertices_subset_space (Finset.mem_filter.mp hv).2)

theorem continuousOn_subcomplexBarycentricProjection_affine_lt [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (a : E →ᵃ[ℝ] ℝ) (r : ℝ) :
    ContinuousOn (subcomplexBarycentricProjection K (restrict K {x | a x < r}))
      (K.space ∩ {x | a x < r}) := by
  exact (((continuousOn_subcomplexBarycentricMass K _).mono inter_subset_left).inv₀
    (fun x hx => (subcomplexBarycentricMass_pos_on_affine_lt K a r hx).ne')).smul
    ((continuousOn_subcomplexBarycentricMoment K _).mono inter_subset_left)

theorem subcomplexBarycentricProjection_image_affine_lt
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (a : E →ᵃ[ℝ] ℝ) (r : ℝ) :
    subcomplexBarycentricProjection K (restrict K {x | a x < r}) ''
      (K.space ∩ {x | a x < r}) = (restrict K {x | a x < r}).space := by
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact subcomplexBarycentricProjection_mem_restrict_affine_lt K a r hx
  · intro x hx
    exact ⟨x, ⟨space_mono_of_faces_subset (restrict_faces_subset K _) hx,
      restrict_space_subset K _ hx⟩,
      subcomplexBarycentricProjection_eq_self (restrict_faces_subset K _) hx⟩

theorem isPreconnected_restrict_affine_lt_of_isPreconnected [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (a : E →ᵃ[ℝ] ℝ) (r : ℝ)
    (h : IsPreconnected (K.space ∩ {x | a x < r})) :
    IsPreconnected (restrict K {x | a x < r}).space := by
  rw [← subcomplexBarycentricProjection_image_affine_lt K a r]
  exact h.image _ (continuousOn_subcomplexBarycentricProjection_affine_lt K a r)

end DifferentialGeometry.Topology.PiecewiseLinear
end

section
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem HasPLCrossingAt.exists_continuousOn_injOn_real_inter
    {A B : Set E} {p : E} (hcross : HasPLCrossingAt A B p) :
    ∃ (U : Set E) (f : E → ℝ), IsOpen U ∧ p ∈ U ∧
      ContinuousOn f (U ∩ (A ∩ B)) ∧ InjOn f (U ∩ (A ∩ B)) := by
  obtain ⟨U₀, V, h, P, Q, α, β, hU₀, -, hpU₀, hh, -, -, -, hI, -, -, -, -, hlocal⟩ :=
    hcross
  let R : Submodule ℝ E := P ⊓ Q
  obtain ⟨T, hRT⟩ := Submodule.exists_isCompl R
  let π : E →L[ℝ] R := (R.projectionOnto T hRT).toContinuousLinearMap
  let e : R ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simpa only [Module.finrank_self] using
      hI)
  have hinj : ∀ {x y : E}, x ∈ R → y ∈ R → e (π x) = e (π y) → x = y := by
    intro x y hx hy hxy
    have heq := e.injective hxy
    change R.projectionOnto T hRT x = R.projectionOnto T hRT y at heq
    rw [R.projectionOnto_apply_of_mem_left hRT hx,
      R.projectionOnto_apply_of_mem_left hRT hy] at heq
    exact congrArg Subtype.val heq
  obtain ⟨N, hNsub, hN, hpN⟩ := mem_nhds_iff.mp hlocal
  refine ⟨U₀ ∩ N, fun x => e (π (h x)), hU₀.inter hN, ⟨hpU₀, hpN⟩, ?_, ?_⟩
  · exact (e.continuous.comp π.continuous).comp_continuousOn
      (hh.isPiecewiseAffineOn.continuousOn.mono (fun _ hx => hx.1.1))
  · intro x hx y hy hxy
    apply hh.bijOn.injOn hx.1.1 hy.1.1
    apply hinj _ _ hxy
    · exact ⟨((hNsub hx.1.2).1.mp hx.2.1).1, ((hNsub hx.1.2).2.mp hx.2.2).1⟩
    · exact ⟨((hNsub hy.1.2).1.mp hy.2.1).1, ((hNsub hy.1.2).2.mp hy.2.2).1⟩

theorem HasPLCrossingAt.encard_geometricLink_le_two
    [DecidableEq E] {A B : Set E} {p : E} (hcross : HasPLCrossingAt A B p)
    (K : Geometry.SimplicialComplex ℝ E)
    (hlocal : ∀ᶠ x in 𝓝 p, x ∈ K.space → x ∈ A ∩ B) :
    (SimplicialComplex.geometricLink K {p}).space.encard ≤ 2 := by
  obtain ⟨U, f, hU, hpU, hf, hinj⟩ := hcross.exists_continuousOn_injOn_real_inter
  obtain ⟨V, hVsub, hV, hpV⟩ := mem_nhds_iff.mp hlocal
  apply (isRadiallyInjective_geometricLink K).encard_le_two_of_real_embedding
    (notMem_geometricLink_space K) hf hinj
  intro q hq
  have hcont : Continuous (fun t : ℝ => p + t • (q - p)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htend : Filter.Tendsto (fun t : ℝ => p + t • (q - p)) (𝓝 0) (𝓝 p) := by
    simpa only [zero_smul, add_zero] using hcont.tendsto 0
  have hnear := htend.eventually_mem ((hU.inter hV).mem_nhds ⟨hpU, hpV⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨min (δ / 2) 1, lt_min (by positivity) zero_lt_one, fun t ht => ?_⟩
  have htδ : t < δ := lt_of_le_of_lt (ht.2.trans (min_le_left _ _)) (by linarith)
  have ht1 : t ≤ 1 := ht.2.trans (min_le_right _ _)
  have hpoint : p + t • (q - p) ∈ U ∩ V := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact htδ)
  refine ⟨hpoint.1, hVsub hpoint.2 ?_⟩
  exact mem_convexHull_insert_of_mem_geometricLink_space K hq ht.1 ht1

theorem HasPLCrossingAt.encard_geometricLink_fiber_le_two
    [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {p : E} (hp : {p} ∈ K.faces) (ℓ : E →ₗ[ℝ] ℝ)
    (hcross : HasPLCrossingAt K.space {x | ℓ x = ℓ p} p) :
    ((SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x = ℓ p}).encard ≤ 2 := by
  obtain ⟨F, f, -, hFspace, -, hf⟩ := exists_isPLHomeomorphOn_geometricLink_fiber K hp ℓ
  have hbound := hcross.encard_geometricLink_le_two F
    (Filter.Eventually.of_forall fun _ hx => hFspace.subset hx)
  rw [← hf.image_eq, hf.bijOn.injOn.encard_image]
  exact hbound

omit [FiniteDimensional ℝ E] in
theorem geometricLink_fiber_eq_empty_of_isolated
    [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) {p : E} (ℓ : E →ₗ[ℝ] ℝ)
    (hisolated : {p} ∈ 𝓝[K.space ∩ {x | ℓ x = ℓ p}] p) :
    (SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x = ℓ p} = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro q ⟨hq, hqlevel⟩
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hisolated
  have hcont : Continuous (fun r : ℝ => p + r • (q - p)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htend : Filter.Tendsto (fun r : ℝ => p + r • (q - p)) (𝓝[>] 0) (𝓝 p) := by
    simpa only [zero_smul, add_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨r, hrU, hr, hr1⟩ :=
    ((htend.eventually_mem hU).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have hpoint : p + r • (q - p) = p := hsub ⟨hrU,
    mem_convexHull_insert_of_mem_geometricLink_space K hq hr.le hr1.le, by
      change ℓ (p + r • (q - p)) = ℓ p
      have hqeq : ℓ q = ℓ p := hqlevel
      rw [map_add, map_smul, smul_eq_mul, map_sub, hqeq, sub_self, mul_zero, add_zero]⟩
  have hsmul : r • (q - p) = 0 := by simpa only [add_eq_left] using hpoint
  have hqp : q = p := sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left hr.ne')
  exact notMem_geometricLink_space K (hqp ▸ hq)

theorem encard_geometricLink_fiber_le_two_of_notMem_heightSingularPoints
    [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {p : E} (hp : {p} ∈ K.faces) (ℓ : E →ₗ[ℝ] ℝ)
    (hregular : p ∉ heightSingularPoints K.space ℓ) :
    ((SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x = ℓ p}).encard ≤ 2 := by
  by_cases hcross : HasPLCrossingAt K.space {x | ℓ x = ℓ p} p
  · exact hcross.encard_geometricLink_fiber_le_two K hp ℓ
  · have hisolated : {p} ∈ 𝓝[K.space ∩ {x | ℓ x = ℓ p}] p := by
      by_contra hnot
      exact hregular ⟨K.vertices_subset_space hp, hcross, hnot⟩
    rw [geometricLink_fiber_eq_empty_of_isolated K ℓ hisolated, encard_empty]
    exact zero_le

end DifferentialGeometry.Topology.PiecewiseLinear
end

section
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem one_lt_encard_levelPolygons_of_mem_heightSingularPoints
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLSphere 2 K.space) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    {p : E} (hp : p ∈ heightSingularPoints K.space ℓ) :
    1 < (levelPolygons K.space ℓ (ℓ p)).encard := by
  classical
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro h
    apply hℓ
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) h
  have hpv := heightSingularPoints_subset_vertices K
    hK.isCombinatorialManifold.isCombinatorialManifoldWithBoundary hdimE ℓ.toLinearMap
    hlinear hinj hp
  have hmem : p ∈ ⋃₀ levelPolygons K.space ℓ (ℓ p) :=
    mem_sUnion_levelPolygons_of_mem_heightSingularPoints K hK.isCombinatorialManifold
      hdimE ℓ.toLinearMap hlinear hinj hp
  obtain ⟨J, hJ, hpJ⟩ := mem_sUnion.mp hmem
  by_contra hnot
  have hcount : (levelPolygons K.space ℓ (ℓ p)).encard ≤ 1 := le_of_not_gt hnot
  have hsubsingle := encard_le_one_iff_subsingleton.mp hcount
  have hfiber : K.space ∩ {x | ℓ x = ℓ p} = J := by
    have hcover : K.space ∩ {x | ℓ x = ℓ p} =
        {p} ∪ ⋃₀ levelPolygons K.space ℓ (ℓ p) :=
      fiber_eq_singleton_union_sUnion_levelPolygons K hK.isCombinatorialManifold
        hdimE ℓ.toLinearMap hlinear hinj hpv
    refine Subset.antisymm ?_ hJ.2
    intro x hx
    rcases hcover.subset hx with hxp | hx
    · exact hxp ▸ hpJ
    · obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hx
      exact hsubsingle hC hJ ▸ hxC
  have hcircle : IsPLSphere 1 (K.space ∩ {x | ℓ x = ℓ p}) := hfiber.symm ▸ hJ.1
  exact notMem_heightSingularPoints_of_isPLSphere_one_fiber K hK hdimE ℓ hℓ hinj hpv hcircle hp

theorem heightSingularPoints_eq_empty_of_heightIndex_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLSphere 2 K.space) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex K.space ℓ = 0) : heightSingularPoints K.space ℓ = ∅ := by
  classical
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro h
    apply hℓ
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) h
  let _ : Fintype (heightSingularPoints K.space ℓ) :=
    (finite_heightSingularPoints K hK.isCombinatorialManifold.isCombinatorialManifoldWithBoundary
      hdimE ℓ.toLinearMap hlinear hinj).fintype
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hsum : ∑ q : heightSingularPoints K.space ℓ,
      ((levelPolygons K.space ℓ (ℓ q)).encard - 1) = 0 := by
    simpa only [heightIndex, tsum_fintype] using hzero
  have hterm : (levelPolygons K.space ℓ (ℓ p)).encard - 1 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le)).mp hsum
      ⟨p, hp⟩ (Finset.mem_univ _)
  exact (not_le_of_gt (one_lt_encard_levelPolygons_of_mem_heightSingularPoints K hK
    hdimE ℓ hℓ hinj hp)) (tsub_eq_zero_iff_le.mp hterm)

theorem heightIndex_eq_zero_iff_heightSingularPoints_eq_empty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLSphere 2 K.space) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices) :
    heightIndex K.space ℓ = 0 ↔ heightSingularPoints K.space ℓ = ∅ :=
  ⟨heightSingularPoints_eq_empty_of_heightIndex_eq_zero K hK hdimE ℓ hℓ hinj,
    heightIndex_eq_zero_of_no_singular_points⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end

section
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem isPreconnected_inter_lt_of_circle_height_section_encard_le_two
    (L : Geometry.SimplicialComplex ℝ E) (hL : IsPLSphere 1 L.space)
    (ℓ : E →L[ℝ] ℝ) (r : ℝ) (havoid : ∀ v ∈ L.vertices, ℓ v ≠ r)
    (hcard : (L.space ∩ {x | ℓ x = r}).encard ≤ 2) :
    IsPreconnected (L.space ∩ {x | ℓ x < r}) := by
  rcases height_section_eq_empty_or_pair_of_encard_le_two L hL ℓ r havoid hcard with
    hempty | ⟨a, b, hab, hpair⟩
  · have hcover : L.space ⊆ {x | ℓ x < r} ∪ {x | r < ℓ x} := by
      intro x hx
      have hne : ℓ x ≠ r := fun heq => by
        have hz : x ∈ L.space ∩ ℓ ⁻¹' ({r} : Set ℝ) := ⟨hx, heq⟩
        exact hempty.subset hz
      exact lt_or_gt_of_ne hne
    have hsplit := IsPreconnected.subset_or_subset
      (isOpen_lt ℓ.continuous continuous_const) (isOpen_lt continuous_const ℓ.continuous)
      (disjoint_left.mpr fun x hx hy => lt_asymm (show ℓ x < r from hx) (show r < ℓ x from hy))
          hcover hL.isConnected.isPreconnected
    rcases hsplit with hbelow | habove
    · rw [inter_eq_left.mpr hbelow]
      exact hL.isConnected.isPreconnected
    · have heq : L.space ∩ {x | ℓ x < r} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx, hxr⟩
        exact lt_asymm (show ℓ x < r from hxr) (show r < ℓ x from habove hx)
      rw [heq]
      exact isPreconnected_empty
  · have hpair' : L.space ∩ {x | ℓ x = r} = {a, b} := hpair
    have ha : a ∈ L.space ∩ ℓ ⁻¹' ({r} : Set ℝ) :=
      hpair.symm.subset (Set.mem_insert a {b})
    obtain ⟨hneg, hpos⟩ := exists_lt_and_gt_of_mem_height_section_of_avoids_vertices L ℓ r havoid ha
    obtain ⟨γ, δ, -, hδ, -, -, hδ0, hδ1⟩ :=
      exists_isPLHomeomorphOn_Icc_inter_of_fiber_pair hL ℓ.continuous.continuousOn hpair' hab hpos
          hneg
    have hconn := hδ.isConnected_sdiff_endpoints (show (0 : ℝ) < 1 by norm_num)
    rw [hδ0, hδ1] at hconn
    have heq : (L.space ∩ {x | ℓ x ≤ r}) \ {a, b} = L.space ∩ {x | ℓ x < r} := by
      ext x
      constructor
      · rintro ⟨⟨hxL, hxle⟩, hxends⟩
        exact ⟨hxL, lt_of_le_of_ne hxle (fun heq => hxends (hpair'.subset ⟨hxL, heq⟩))⟩
      · rintro ⟨hxL, hxlt⟩
        have hxlt' : ℓ x < r := hxlt
        exact ⟨⟨hxL, hxlt'.le⟩, fun hxends => hxlt'.ne (hpair'.symm.subset hxends).2⟩
    rw [heq] at hconn
    exact hconn.isPreconnected

theorem isPreconnected_inter_gt_of_circle_height_section_encard_le_two
    (L : Geometry.SimplicialComplex ℝ E) (hL : IsPLSphere 1 L.space)
    (ℓ : E →L[ℝ] ℝ) (r : ℝ) (havoid : ∀ v ∈ L.vertices, ℓ v ≠ r)
    (hcard : (L.space ∩ {x | ℓ x = r}).encard ≤ 2) :
    IsPreconnected (L.space ∩ {x | r < ℓ x}) := by
  have havoid' : ∀ v ∈ L.vertices, (-ℓ) v ≠ -r := by
    intro v hv heq
    exact havoid v hv (neg_injective heq)
  have hcard' : (L.space ∩ {x | (-ℓ) x = -r}).encard ≤ 2 := by
    simpa only [neg_apply, neg_inj] using hcard
  simpa only [neg_apply, neg_lt_neg_iff] using
    isPreconnected_inter_lt_of_circle_height_section_encard_le_two L hL (-ℓ) (-r) havoid' hcard'

theorem isPreconnected_geometricLink_halfSpaces_of_notMem_heightSingularPoints
    [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLSphere 2 K.space) (ℓ : E →L[ℝ] ℝ) (hinj : InjOn ℓ K.vertices)
    {p : E} (hp : {p} ∈ K.faces) (hregular : p ∉ heightSingularPoints K.space ℓ) :
    IsPreconnected ((SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x < ℓ p}) ∧
      IsPreconnected ((SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ p < ℓ x}) := by
  have hlink : IsPLSphere 1 (SimplicialComplex.geometricLink K {p}).space :=
    isPLSphere_geometricLink_of_isPLSphere K hK hp
  have havoid : ∀ v ∈ (SimplicialComplex.geometricLink K {p}).vertices, ℓ v ≠ ℓ p := by
    intro v hv heq
    have hvK : v ∈ K.vertices := SimplicialComplex.geometricLink_le K {p} hv
    have hvp : v = p := hinj hvK hp heq
    exact notMem_geometricLink_space K
      (hvp ▸ (SimplicialComplex.geometricLink K {p}).vertices_subset_space hv)
  have hcard : ((SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x = ℓ p}).encard ≤ 2 :=
    encard_geometricLink_fiber_le_two_of_notMem_heightSingularPoints K hp ℓ.toLinearMap hregular
  exact ⟨isPreconnected_inter_lt_of_circle_height_section_encard_le_two _ hlink ℓ (ℓ p) havoid
      hcard,
    isPreconnected_inter_gt_of_circle_height_section_encard_le_two _ hlink ℓ (ℓ p) havoid hcard⟩

theorem isPreconnected_geometricLink_halfSpaces_of_heightIndex_eq_zero
    [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLSphere 2 K.space) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex K.space ℓ = 0) {p : E} (hp : {p} ∈ K.faces) :
    IsPreconnected ((SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ x < ℓ p}) ∧
      IsPreconnected ((SimplicialComplex.geometricLink K {p}).space ∩ {x | ℓ p < ℓ x}) := by
  apply isPreconnected_geometricLink_halfSpaces_of_notMem_heightSingularPoints K hK ℓ hinj hp
  rw [heightSingularPoints_eq_empty_of_heightIndex_eq_zero K hK hdimE ℓ hℓ hinj hzero]
  exact notMem_empty p

end DifferentialGeometry.Topology.PiecewiseLinear
end

section
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isPreconnected_inter_affine_lt_of_edgeGraph_preconnected
    (K : Geometry.SimplicialComplex ℝ E) (a : E →ᵃ[ℝ] ℝ) (r : ℝ)
    (hG : ((SimplicialComplex.edgeGraph K).induce {v : K.vertices | a v < r}).Preconnected) :
    IsPreconnected (K.space ∩ {x | a x < r}) := by
  classical
  let V := {v : K.vertices | a v < r}
  let C := fun v : V => closedStar K (v : K.vertices) ∩ {x | a x < r}
  have hcover : K.space ∩ {x | a x < r} = ⋃ v : V, C v := by
    apply Subset.antisymm
    · rintro x ⟨hxK, hxr⟩
      obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hxK
      obtain ⟨v, hv, hvr⟩ : ∃ v ∈ s, a v < r := by
        by_contra h
        push Not at h
        have hsub : convexHull ℝ (s : Set E) ⊆ {y | r ≤ a y} :=
          convexHull_min h ((convex_Ici r).affine_preimage a)
        exact not_lt_of_ge (show r ≤ a x from hsub hxs) (show a x < r from hxr)
      have hvK : v ∈ K.vertices :=
        K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
      exact mem_iUnion.mpr ⟨⟨⟨v, hvK⟩, hvr⟩,
        mem_biUnion ⟨hs, subset_convexHull ℝ _ hv⟩ hxs, hxr⟩
    · intro x hx
      obtain ⟨v, hxv, hxr⟩ := mem_iUnion.mp hx
      exact ⟨closedStar_subset_space K _ hxv, hxr⟩
  rw [hcover]
  apply IsPreconnected.iUnion_of_reflTransGen
  · intro v
    exact (((starConvex_closedStar K).inter
      (((convex_Iio r).affine_preimage a).starConvex v.2)).isPathConnected
      ⟨mem_closedStar_of_singleton_mem K v.1.2, v.2⟩).isConnected.isPreconnected
  · intro u v
    have hadj {b c : V}
        (hbc : ((SimplicialComplex.edgeGraph K).induce V).Adj b c) : (C b ∩ C c).Nonempty := by
      refine ⟨b.1, ⟨mem_closedStar_of_singleton_mem K b.1.2, b.2⟩, ?_, b.2⟩
      exact mem_biUnion
        ⟨hbc.2, subset_convexHull ℝ (({(b.1 : E), (c.1 : E)} : Finset E) : Set E) (by simp)⟩
        (subset_convexHull ℝ (({(b.1 : E), (c.1 : E)} : Finset E) : Set E) (by simp))
    apply Relation.ReflTransGen.mono (fun _ _ h => hadj h)
    exact (((SimplicialComplex.edgeGraph K).induce V).reachable_iff_reflTransGen u v).mp (hG u v)

theorem isPreconnected_inter_affine_lt_of_preconnected_lower_links [FiniteDimensional ℝ E]
    [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPreconnected K.space) (a : E →ᵃ[ℝ] ℝ) (hinj : InjOn a K.vertices)
    (hlinks : ∀ p ∈ K.vertices,
      IsPreconnected ((SimplicialComplex.geometricLink K {p}).space ∩ {x | a x < a p})) (r : ℝ) :
    IsPreconnected (K.space ∩ {x | a x < r}) := by
  classical
  let G := SimplicialComplex.edgeGraph K
  let _ : Finite K.vertices := (SimplicialComplex.finite_vertices K).to_subtype
  have hG : G.Preconnected := DifferentialGeometry.Topology.SimplicialComplex.edgeGraph_preconnected_of_isPreconnected_space K hK
  have hf : Function.Injective (fun v : K.vertices => a v) :=
    fun u v huv => Subtype.ext (hinj u.2 v.2 huv)
  apply isPreconnected_inter_affine_lt_of_edgeGraph_preconnected K a r
  apply Combinatorics.preconnected_induce_lt_of_lower_neighbors_reachable G hG _ hf
  intro p u v hpu hpv
  let L := restrict (SimplicialComplex.geometricLink K {p.val}) {x | a x < a p}
  let _ : Finite L.faces := (restrict_faces_finite _ _).to_subtype
  have hL : (SimplicialComplex.edgeGraph L).Preconnected :=
    DifferentialGeometry.Topology.SimplicialComplex.edgeGraph_preconnected_of_isPreconnected_space L
      (isPreconnected_restrict_affine_lt_of_isPreconnected _ a (a p) (hlinks p p.2))
  have hmem (w : {x : K.vertices | a x < a p}) (hpw : G.Adj p w) : (w.1 : E) ∈ L.vertices := by
    apply (mem_restrict_affine_lt_vertices_iff _ a (a p)).mpr
    refine ⟨?_, w.2⟩
    apply (SimplicialComplex.mem_geometricLink_singleton K p {w.1.val}).mpr
    refine ⟨Finset.singleton_nonempty _, ?_, ?_⟩
    · simpa only [Finset.mem_singleton] using fun h => hpw.1 (Subtype.ext h)
    · convert hpw.2 using 1
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
  let φ : SimplicialComplex.edgeGraph L →g G.induce {x : K.vertices | a x < a p} := {
    toFun x :=
      let hx := (mem_restrict_affine_lt_vertices_iff _ a (a p)).mp x.2
      ⟨⟨x, SimplicialComplex.geometricLink_le K {p.val} hx.1⟩, hx.2⟩
    map_rel' := by
      intro x y hxy
      refine ⟨?_, SimplicialComplex.geometricLink_le K {p.val} hxy.2.1⟩
      intro heq
      apply hxy.1
      apply Subtype.ext
      exact congrArg (fun z : K.vertices => (z : E)) heq
  }
  exact (hL ⟨u.1, hmem u hpu⟩ ⟨v.1, hmem v hpv⟩).map φ

theorem isPreconnected_halfSpaces_of_heightIndex_eq_zero [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLSphere 2 K.space) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex K.space ℓ = 0) (r : ℝ) :
    IsPreconnected (K.space ∩ {x | ℓ x < r}) ∧
      IsPreconnected (K.space ∩ {x | r < ℓ x}) := by
  classical
  have hlinks (p : E) (hp : p ∈ K.vertices) :=
    isPreconnected_geometricLink_halfSpaces_of_heightIndex_eq_zero K hK hdimE ℓ hℓ hinj hzero hp
  refine ⟨isPreconnected_inter_affine_lt_of_preconnected_lower_links K hK.isConnected.isPreconnected
    ℓ.toLinearMap.toAffineMap hinj (fun p hp => (hlinks p hp).1) r, ?_⟩
  have hinj' : InjOn (-ℓ) K.vertices := by
    intro x hx y hy hxy
    exact hinj hx hy (neg_injective hxy)
  have hlinks' : ∀ p ∈ K.vertices,
      IsPreconnected ((SimplicialComplex.geometricLink K {p}).space ∩ {x | (-ℓ) x < (-ℓ) p}) := by
    intro p hp
    simpa only [neg_apply, neg_lt_neg_iff] using (hlinks p hp).2
  have h := isPreconnected_inter_affine_lt_of_preconnected_lower_links K
      hK.isConnected.isPreconnected
    (-ℓ).toLinearMap.toAffineMap hinj' hlinks' (-r)
  change IsPreconnected (K.space ∩ {x | -ℓ x < -r}) at h
  simpa only [neg_lt_neg_iff] using h

end DifferentialGeometry.Topology.PiecewiseLinear
end

section
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mem_closure_inter_lt_of_notMem_vertices
    (K : Geometry.SimplicialComplex ℝ E) (ℓ : E →L[ℝ] ℝ) (hinj : InjOn ℓ K.vertices)
    {x : E} (hx : x ∈ K.space) (hxv : x ∉ K.vertices) :
    x ∈ closure (K.space ∩ {y | ℓ y < ℓ x}) := by
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex K hx
  have hverts (v : E) (hv : v ∈ s) : v ∈ K.vertices :=
    K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hnotconst : ¬ ∀ v ∈ s, ℓ v = ℓ x := by
    intro hconst
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    have hsub : (s : Set E) ⊆ {v} := fun w hw =>
      hinj (hverts w hw) (hverts v hv) ((hconst w hw).trans (hconst v hv).symm)
    have hxv' : x = v := convexHull_min hsub (convex_singleton v)
      (DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull s hxs)
    exact hxv (hxv' ▸ hverts v hv)
  obtain ⟨v, hv, hvlt⟩ : ∃ v ∈ s, ℓ v < ℓ x := by
    by_contra h
    push Not at h
    exact hnotconst ((affineMap_eq_iff_of_mem_openSimplex_of_ge
      ℓ.toLinearMap.toAffineMap hxs h).mp rfl)
  have hsegment : openSegment ℝ x v ⊆ K.space ∩ {y | ℓ y < ℓ x} := by
    intro y hy
    refine ⟨K.convexHull_subset_space hs ((convex_convexHull ℝ (s : Set E)).segment_subset
      (DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull s hxs) (subset_convexHull ℝ _ hv)
      (openSegment_subset_segment ℝ x v hy)), ?_⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
    change ℓ (a • x + b • v) < ℓ x
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc
      a * ℓ x + b * ℓ v < a * ℓ x + b * ℓ x := add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left
          hvlt hb)
      _ = ℓ x := by rw [← add_mul, hab, one_mul]
  exact closure_mono hsegment (segment_subset_closure_openSegment (left_mem_segment ℝ x v))

theorem closure_inter_lt_eq_inter_le_of_preconnected
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (ℓ : E →L[ℝ] ℝ) (hinj : InjOn ℓ K.vertices) (r : ℝ)
    (hconn : IsPreconnected (K.space ∩ {x | ℓ x ≤ r}))
    (hne : (K.space ∩ {x | ℓ x ≤ r}).Nontrivial) :
    closure (K.space ∩ {x | ℓ x < r}) = K.space ∩ {x | ℓ x ≤ r} := by
  have hcompact : IsCompact K.space := by
    rw [Geometry.SimplicialComplex.space, biUnion_eq_iUnion]
    exact isCompact_iUnion fun s : K.faces => s.1.finite_toSet.isCompact_convexHull ℝ
  apply Subset.antisymm
  · exact closure_minimal (fun _ hx => ⟨hx.1, le_of_lt (show ℓ _ < r from hx.2)⟩)
      (hcompact.isClosed.inter (isClosed_le ℓ.continuous continuous_const))
  · have hdense := Topology.IsPreconnected.subset_closure_sdiff_finite hconn hne
      (SimplicialComplex.finite_vertices K)
    apply hdense.trans
    apply closure_minimal _ isClosed_closure
    rintro x ⟨⟨hxK, hxr⟩, hxv⟩
    rcases lt_or_eq_of_le (show ℓ x ≤ r from hxr) with hxlt | hxeq
    · exact subset_closure ⟨hxK, hxlt⟩
    · have h := mem_closure_inter_lt_of_notMem_vertices K ℓ hinj hxK hxv
      rwa [hxeq] at h

theorem closure_halfSpaces_of_heightIndex_eq_zero [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLSphere 2 K.space) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex K.space ℓ = 0) (r : ℝ)
    (hbelow : ∃ y ∈ K.space, ℓ y < r) (habove : ∃ z ∈ K.space, r < ℓ z) :
    closure (K.space ∩ {x | ℓ x < r}) = K.space ∩ {x | ℓ x ≤ r} ∧
      closure (K.space ∩ {x | r < ℓ x}) = K.space ∩ {x | r ≤ ℓ x} := by
  have hstrict (t : ℝ) := isPreconnected_halfSpaces_of_heightIndex_eq_zero K hK hdimE ℓ hℓ hinj
      hzero t
  have hle := Topology.isPreconnected_inter_le_of_isCompact_of_forall_inter_lt
    hK.isPolyhedron.isCompact ℓ.continuous.continuousOn r (fun t _ => (hstrict t).1)
  have hge := Topology.isPreconnected_inter_ge_of_isCompact_of_forall_inter_gt
    hK.isPolyhedron.isCompact ℓ.continuous.continuousOn r (fun t _ => (hstrict t).2)
  obtain ⟨y, hy, hyr⟩ := hbelow
  obtain ⟨z, hz, hrz⟩ := habove
  obtain ⟨x, hx, hxr⟩ := hK.isConnected.isPreconnected.intermediate_value hy hz
    ℓ.continuous.continuousOn ⟨hyr.le, hrz.le⟩
  have hnele : (K.space ∩ {w | ℓ w ≤ r}).Nontrivial :=
    ⟨y, ⟨hy, hyr.le⟩, x, ⟨hx, hxr.le⟩, fun h => hyr.ne (h ▸ hxr)⟩
  refine ⟨closure_inter_lt_eq_inter_le_of_preconnected K ℓ hinj r hle hnele, ?_⟩
  have hinj' : InjOn (-ℓ) K.vertices := fun u hu v hv huv => hinj hu hv (neg_injective huv)
  have hge' : IsPreconnected (K.space ∩ {w | (-ℓ) w ≤ -r}) := by
    simpa only [neg_apply, neg_le_neg_iff] using hge
  have hnege' : (K.space ∩ {w | (-ℓ) w ≤ -r}).Nontrivial := by
    refine ⟨z, ⟨hz, neg_le_neg hrz.le⟩, x, ⟨hx, neg_le_neg hxr.ge⟩, ?_⟩
    intro h
    exact hrz.ne (h ▸ hxr.symm)
  have h := closure_inter_lt_eq_inter_le_of_preconnected K (-ℓ) hinj' (-r) hge' hnege'
  simpa only [neg_apply, neg_lt_neg_iff, neg_le_neg_iff] using h

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_levelPolygon_of_between_heights
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLSphere 2 K.space) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices) (r : ℝ)
    (hbelow : ∃ y ∈ K.space, ℓ y < r) (habove : ∃ z ∈ K.space, r < ℓ z) :
    ∃ J, J ∈ levelPolygons K.space ℓ r := by
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro h
    apply hℓ
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) h
  have hKm : IsCombinatorialManifold 2 K := hK.isCombinatorialManifold
  obtain ⟨y, hy, hyr⟩ := hbelow
  obtain ⟨z, hz, hrz⟩ := habove
  by_cases hp : ∃ p ∈ K.vertices, ℓ p = r
  · obtain ⟨p, hp, hpr⟩ := hp
    have hyp : y ≠ p := fun h => hyr.ne (h ▸ hpr)
    have hzp : z ≠ p := fun h => hrz.ne (h ▸ hpr.symm)
    obtain ⟨x, hx, hxr⟩ := (hKm.isConnected_sdiff_singleton hK.isConnected p).isPreconnected
      |>.intermediate_value ⟨hy, hyp⟩ ⟨hz, hzp⟩ ℓ.continuous.continuousOn ⟨hyr.le, hrz.le⟩
    have hxpoly := mem_sUnion_levelPolygons_of_ne_vertex K hKm hdimE ℓ.toLinearMap hlinear hinj
      hp hx.1 hx.2 (hxr.trans hpr.symm)
    obtain ⟨J, hJ, -⟩ := mem_sUnion.mp hxpoly
    exact ⟨J, hpr ▸ hJ⟩
  · have havoid : ∀ p ∈ K.vertices, ℓ.toLinearMap p ≠ r := fun p hpK hpheight => hp ⟨p, hpK,
      hpheight⟩
    obtain ⟨x, hx, hxr⟩ := hK.isConnected.isPreconnected.intermediate_value hy hz
      ℓ.continuous.continuousOn ⟨hyr.le, hrz.le⟩
    have hxpoly : x ∈ ⋃₀ levelPolygons K.space ℓ.toLinearMap r := by
      rw [sUnion_levelPolygons_of_ne_vertex_heights K hKm hdimE ℓ.toLinearMap hlinear havoid]
      exact ⟨hx, hxr⟩
    obtain ⟨J, hJ, -⟩ := mem_sUnion.mp hxpoly
    exact ⟨J, hJ⟩

theorem fiber_eq_levelPolygon_of_heightIndex_eq_zero
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLSphere 2 K.space) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex K.space ℓ = 0) (r : ℝ)
    (hbelow : ∃ y ∈ K.space, ℓ y < r) (habove : ∃ z ∈ K.space, r < ℓ z)
    {J : Set E} (hJ : J ∈ levelPolygons K.space ℓ r) :
    K.space ∩ {x | ℓ x = r} = J := by
  obtain ⟨hcllow, hclhigh⟩ := closure_halfSpaces_of_heightIndex_eq_zero K hK hdimE ℓ hℓ hinj hzero r
      hbelow habove
  obtain ⟨hconnlow, hconnhigh⟩ := isPreconnected_halfSpaces_of_heightIndex_eq_zero K hK hdimE ℓ hℓ
      hinj hzero r
  obtain ⟨A, B, hunion, hinter, f, g, hf, hg, hfJ, hgJ⟩ :=
    exists_disk_decomposition_of_isPLSphere_one_subset_two hK hJ.1 (hJ.2.trans inter_subset_left)
  have hA : IsClosed A := (show IsPLBall 2 A from ⟨f, hf⟩).isPolyhedron.isClosed
  have hB : IsClosed B := (show IsPLBall 2 B from ⟨g, hg⟩).isPolyhedron.isClosed
  have hAproper : ¬ K.space ⊆ A := by
    intro hsub
    obtain ⟨x, hxB, hxJ⟩ := hg.isConnected_sdiff_image_stdSimplexBoundary.nonempty
    exact hxJ (hgJ.symm.subset (hinter.subset ⟨hsub (hunion.subset (Or.inr hxB)), hxB⟩))
  have hBproper : ¬ K.space ⊆ B := by
    intro hsub
    obtain ⟨x, hxA, hxJ⟩ := hf.isConnected_sdiff_image_stdSimplexBoundary.nonempty
    exact hxJ (hfJ.symm.subset (hinter.subset ⟨hxA, hsub (hunion.subset (Or.inl hxA))⟩))
  have hchoice {P : Set E} (hP : IsPreconnected P) (hPK : P ⊆ K.space) (hPJ : Disjoint P J) :
      P ⊆ A ∨ P ⊆ B := by
    apply isPreconnected_iff_subset_of_disjoint_closed.mp hP A B hA hB
      (hPK.trans_eq hunion.symm)
    rw [hinter, hPJ.inter_eq]
  have hlowchoice : K.space ∩ {x | ℓ x < r} ⊆ A ∨ K.space ∩ {x | ℓ x < r} ⊆ B :=
    hchoice hconnlow inter_subset_left (disjoint_left.mpr fun x hx hxJ =>
      (show ℓ x < r from hx.2).ne (hJ.2 hxJ).2)
  have hhighchoice : K.space ∩ {x | r < ℓ x} ⊆ A ∨ K.space ∩ {x | r < ℓ x} ⊆ B :=
    hchoice hconnhigh inter_subset_left (disjoint_left.mpr fun x hx hxJ =>
      (show r < ℓ x from hx.2).ne (hJ.2 hxJ).2.symm)
  have hcover : K.space ⊆ closure (K.space ∩ {x | ℓ x < r}) ∪
      closure (K.space ∩ {x | r < ℓ x}) := by
    rw [hcllow, hclhigh]
    intro x hx
    exact (le_total (ℓ x) r).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)
  have hnot {D : Set E} (hD : IsClosed D) (hproper : ¬ K.space ⊆ D)
      (hlow : K.space ∩ {x | ℓ x < r} ⊆ D) (hhigh : K.space ∩ {x | r < ℓ x} ⊆ D) : False :=
    hproper (hcover.trans (union_subset (closure_minimal hlow hD) (closure_minimal hhigh hD)))
  have hF : K.space ∩ {x | ℓ x = r} ⊆ closure (K.space ∩ {x | ℓ x < r}) ∩
      closure (K.space ∩ {x | r < ℓ x}) := by
    rw [hcllow, hclhigh]
    rintro x ⟨hxK, hxr⟩
    have hxr' : ℓ x = r := hxr
    exact ⟨⟨hxK, hxr'.le⟩, hxK, hxr'.ge⟩
  apply Subset.antisymm _ hJ.2
  rcases hlowchoice with hlow | hlow <;> rcases hhighchoice with hhigh | hhigh
  · exact (hnot hA hAproper hlow hhigh).elim
  · exact hF.trans ((inter_subset_inter (closure_minimal hlow hA)
      (closure_minimal hhigh hB)).trans_eq hinter)
  · exact hF.trans ((inter_subset_inter (closure_minimal hlow hB)
      (closure_minimal hhigh hA)).trans_eq ((inter_comm B A).trans hinter))
  · exact (hnot hB hBproper hlow hhigh).elim

theorem isPLSphere_one_fiber_of_heightIndex_eq_zero
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLSphere 2 K.space) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex K.space ℓ = 0) (r : ℝ)
    (hbelow : ∃ y ∈ K.space, ℓ y < r) (habove : ∃ z ∈ K.space, r < ℓ z) :
    IsPLSphere 1 (K.space ∩ {x | ℓ x = r}) := by
  obtain ⟨J, hJ⟩ := exists_levelPolygon_of_between_heights K hK hdimE ℓ hℓ hinj r hbelow habove
  rw [fiber_eq_levelPolygon_of_heightIndex_eq_zero K hK hdimE ℓ hℓ hinj hzero r hbelow habove hJ]
  exact hJ.1

end DifferentialGeometry.Topology.PiecewiseLinear
