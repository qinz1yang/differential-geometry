module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Separation.Connected
public import DifferentialGeometry.Topology.PiecewiseLinear.ClosedStarFiber
public import DifferentialGeometry.Topology.PiecewiseLinear.ConeAmbientExtension
public import DifferentialGeometry.Topology.PiecewiseLinear.ConeHalfSpace
public import DifferentialGeometry.Topology.PiecewiseLinear.ConeNeighborhood
public import DifferentialGeometry.Topology.PiecewiseLinear.HeightChange
public import DifferentialGeometry.Topology.PiecewiseLinear.HeightChart
public import DifferentialGeometry.Topology.PiecewiseLinear.HeightPerturbation
public import DifferentialGeometry.Topology.PiecewiseLinear.HeightSectionDecomposition
public import DifferentialGeometry.Topology.PiecewiseLinear.RelativeFreeDiskCell
public import DifferentialGeometry.Topology.PiecewiseLinear.SingularLevelPolygons

@[expose] public section

section HeightCone

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mem_face_of_affineMap_le_of_lt_other_vertices
    (K : Geometry.SimplicialComplex ℝ E) (a : E →ᵃ[ℝ] ℝ) {p x : E} {r : ℝ}
    (hother : ∀ v ∈ K.vertices, v ≠ p → r < a v) {s : Finset E} (hs : s ∈ K.faces)
    (hxs : x ∈ convexHull ℝ (s : Set E)) (hxr : a x ≤ r) : p ∈ s := by
  by_contra hp
  have hgt : r < a x := convexHull_min (fun v hv => hother v
    (K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v))
    (fun h => hp (h ▸ hv))) ((convex_Ioi r).affine_preimage a) hxs
  exact hgt.not_ge hxr

theorem exists_radial_fiber_of_affineMap_le_of_lt_other_vertices
    (K : Geometry.SimplicialComplex ℝ E) (a : E →ᵃ[ℝ] ℝ) {p x : E} {r : ℝ}
    (hpr : a p < r) (hother : ∀ v ∈ K.vertices, v ≠ p → r < a v)
    (hx : x ∈ K.space) (hxr : a x ≤ r) :
    x = p ∨ ∃ z ∈ K.space ∩ {y | a y = r}, ∃ t : ℝ,
      0 < t ∧ t ≤ 1 ∧ x = p + t • (z - p) := by
  classical
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
  have hp := mem_face_of_affineMap_le_of_lt_other_vertices K a hother hs hxs hxr
  rw [← Finset.insert_erase hp] at hxs
  rcases exists_combo_of_mem_convexHull_insert (Finset.notMem_erase p s) hxs with
    hxp | ⟨z, hz, t, ht, -, hxt⟩
  · exact Or.inl hxp
  have hzr : r < a z := by
    apply convexHull_min _ ((convex_Ioi r).affine_preimage a) hz
    intro v hv
    exact hother v (K.down_closed hs (Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase hv))
      (Finset.singleton_nonempty v)) (Finset.ne_of_mem_erase hv)
  have hden : 0 < a z - a p := sub_pos.mpr (hpr.trans hzr)
  let u := (r - a p) / (a z - a p)
  have hu : 0 < u := div_pos (sub_pos.mpr hpr) hden
  have hu1 : u ≤ 1 := (div_le_one hden).mpr (by linarith)
  have humul : u * (a z - a p) = r - a p := div_mul_cancel₀ _ hden.ne'
  have htu : t ≤ u := by
    rw [hxt, affineMap_apply_add_smul_sub] at hxr
    nlinarith
  let y := p + u • (z - p)
  have hyK : y ∈ K.space := by
    apply K.convexHull_subset_space hs
    rw [← Finset.insert_erase hp]
    exact mem_convexHull_insert_of_combo hz hu.le hu1
  have hyr : a y = r := by
    rw [show y = p + u • (z - p) from rfl, affineMap_apply_add_smul_sub, humul]
    ring
  refine Or.inr ⟨y, ⟨hyK, hyr⟩, t / u, div_pos ht hu, (div_le_one hu).mpr htu, ?_⟩
  rw [show y = p + u • (z - p) from rfl, add_sub_cancel_left, smul_smul,
    div_mul_cancel₀ _ hu.ne']
  exact hxt

open Classical in
theorem inter_le_eq_coneComplex_space_of_lt_other_vertices
    (K : Geometry.SimplicialComplex ℝ E) (a : E →ᵃ[ℝ] ℝ) {p : E} {r : ℝ}
    (hp : p ∈ K.vertices) (hpr : a p < r)
    (hother : ∀ v ∈ K.vertices, v ≠ p → r < a v)
    (L : Geometry.SimplicialComplex ℝ E) (hpL : IsConeBase p L)
    (hL : L.space = K.space ∩ {x | a x = r}) :
    K.space ∩ {x | a x ≤ r} = (coneComplex hpL).space := by
  classical
  apply Subset.antisymm
  · rintro x ⟨hx, hxr⟩
    rw [mem_coneComplex_space_iff, hL]
    exact exists_radial_fiber_of_affineMap_le_of_lt_other_vertices K a hpr hother hx hxr
  · intro x hx
    rcases (mem_coneComplex_space_iff hpL).mp hx with rfl | ⟨z, hz, t, ht, ht1, rfl⟩
    · exact ⟨K.subset_space hp (Finset.mem_singleton_self _), hpr.le⟩
    · have hz' := hL.subset hz
      obtain ⟨s, hs, hzs⟩ := K.mem_space_iff.mp hz'.1
      have hps := mem_face_of_affineMap_le_of_lt_other_vertices K a hother hs hzs hz'.2.le
      have hxK : p + t • (z - p) ∈ K.space := by
        apply K.convexHull_subset_space hs
        rw [add_smul_sub_eq_combo]
        exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hps) hzs
          (sub_nonneg.mpr ht1) ht.le (by ring)
      refine ⟨hxK, ?_⟩
      change a (p + t • (z - p)) ≤ r
      rw [affineMap_apply_add_smul_sub, hz'.2]
      nlinarith

end DifferentialGeometry.Topology.PiecewiseLinear
end HeightCone

section HeightExtension

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_isPLHomeomorphOn_extension_coneComplex_union_preserving_height
    {L B : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    (hB : B.faces ⊆ L.faces) {p q : E} (hp : IsConeBase p L) (hq : IsConeBase q L)
    (hinter : (coneComplex hp).space ∩ (coneComplex hq).space = L.space)
    (hfrontier : frontier ((coneComplex hp).space ∪ (coneComplex hq).space) ⊆
      (coneComplex (hp.of_faces_subset hB)).space ∪ (coneComplex (hq.of_faces_subset hB)).space)
    {f : E → E} (hf : IsPLHomeomorphOn f L.space L.space) (hfix : EqOn f id B.space)
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ∀ z ∈ L.space, ℓ (f z) = ℓ z) :
    ∃ h : E ≃ₜ E, IsPLHomeomorphOn h univ univ ∧ EqOn h f L.space ∧
      h '' (coneComplex hp).space = (coneComplex hp).space ∧
      h '' (coneComplex hq).space = (coneComplex hq).space ∧
      EqOn h id ((coneComplex hp).space ∪ (coneComplex hq).space)ᶜ ∧
      (∀ x, ℓ (h x) = ℓ x) := by
  obtain ⟨h, hh, hhf, hhP, hhQ, hhfix, hhp, hhq, hPrad, hQrad⟩ :=
    exists_isPLHomeomorphOn_extension_coneComplex_union_radial hB hp hq hinter hfrontier hf hfix
  have hcone {r : E} (hr : IsConeBase r L) (hrfix : h r = r)
      (hrad : ∀ z ∈ L.space, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        h (r + s • (z - r)) = r + s • (f z - r)) :
      ∀ x ∈ (coneComplex hr).space, ℓ (h x) = ℓ x := by
    intro x hx
    rcases (mem_coneComplex_space_iff hr).mp hx with rfl | ⟨z, hz, s, hs, hs', rfl⟩
    · rw [hrfix]
    · rw [hrad z hz s hs.le hs']
      simp only [map_add, map_smul, map_sub, hℓ z hz]
  refine ⟨h, hh, hhf, hhP, hhQ, hhfix, fun x => ?_⟩
  by_cases hx : x ∈ (coneComplex hp).space ∪ (coneComplex hq).space
  · exact hx.elim (hcone hp hhp hPrad x) (hcone hq hhq hQrad x)
  · rw [hhfix hx, id_eq]

open Classical in
theorem exists_isPLHomeomorphOn_extension_coneComplex_union_of_subset_fiber
    {L B : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    (hB : B.faces ⊆ L.faces) {p q : E} (hp : IsConeBase p L) (hq : IsConeBase q L)
    (hinter : (coneComplex hp).space ∩ (coneComplex hq).space = L.space)
    (hfrontier : frontier ((coneComplex hp).space ∪ (coneComplex hq).space) ⊆
      (coneComplex (hp.of_faces_subset hB)).space ∪ (coneComplex (hq.of_faces_subset hB)).space)
    {f : E → E} (hf : IsPLHomeomorphOn f L.space L.space) (hfix : EqOn f id B.space)
    (ℓ : E →ₗ[ℝ] ℝ) {r : ℝ} (hL : L.space ⊆ {x | ℓ x = r}) :
    ∃ h : E ≃ₜ E, IsPLHomeomorphOn h univ univ ∧ EqOn h f L.space ∧
      EqOn h id ((coneComplex hp).space ∪ (coneComplex hq).space)ᶜ ∧
      (∀ x, ℓ (h x) = ℓ x) ∧ (∀ S : Set E, heightIndex (h '' S) ℓ = heightIndex S ℓ) := by
  obtain ⟨h, hh, hhf, -, -, hhfix, hhℓ⟩ :=
    exists_isPLHomeomorphOn_extension_coneComplex_union_preserving_height hB hp hq hinter
      hfrontier hf hfix ℓ (fun z hz => (hL (hf.bijOn.mapsTo hz)).trans (hL hz).symm)
  exact ⟨h, hh, hhf, hhfix, hhℓ, fun _ => heightIndex_image h hh hhℓ⟩

omit [FiniteDimensional ℝ E] in
theorem exists_lt_gt_linearMap_of_isOpen (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    {W : Set E} (hW : IsOpen W) {x : E} (hx : x ∈ W) :
    ∃ p ∈ W, ∃ q ∈ W, ℓ p < ℓ x ∧ ℓ x < ℓ q := by
  obtain ⟨u, hu⟩ : ∃ u : E, ℓ u ≠ 0 := by
    by_contra h
    push Not at h
    exact hℓ (LinearMap.ext h)
  let v := (ℓ u)⁻¹ • u
  have hv : ℓ v = 1 := by simp only [v, map_smul, smul_eq_mul, inv_mul_cancel₀ hu]
  have hminus : Continuous (fun t : ℝ => x - t • v) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hplus : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hnear : {t : ℝ | x - t • v ∈ W ∧ x + t • v ∈ W} ∈ 𝓝 0 := by
    have hm := hminus.continuousAt.preimage_mem_nhds
      (show W ∈ 𝓝 (x - (0 : ℝ) • v) by simpa only [zero_smul, sub_zero] using hW.mem_nhds hx)
    have hp := hplus.continuousAt.preimage_mem_nhds
      (show W ∈ 𝓝 (x + (0 : ℝ) • v) by simpa only [zero_smul, add_zero] using hW.mem_nhds hx)
    exact Filter.inter_mem hm hp
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hhalf : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  obtain ⟨hpW, hqW⟩ := hball hhalf
  refine ⟨x - (ε / 2) • v, hpW, x + (ε / 2) • v, hqW, ?_, ?_⟩
  · simp only [map_sub, map_smul, smul_eq_mul, hv, mul_one]
    linarith
  · simp only [map_add, map_smul, smul_eq_mul, hv, mul_one]
    linarith

open Classical in
theorem exists_isPLHomeomorphOn_extension_preserving_height_of_eqOn_compl
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) {r : ℝ}
    {L B : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    (hB : B.faces ⊆ L.faces) (hL : L.space ⊆ {x | ℓ x = r})
    (hbase : ∀ z ∈ L.space, z ∉ B.space → L.space ∈ 𝓝[{x | ℓ x = r}] z)
    {f : E → E} (hf : IsPLHomeomorphOn f L.space L.space) (hfix : EqOn f id B.space)
    {W : Set E} (hW : Convex ℝ W) (hWopen : IsOpen W) (hfW : EqOn f id (L.space \ W)) :
    ∃ h : E ≃ₜ E, IsPLHomeomorphOn h univ univ ∧ EqOn h f L.space ∧ EqOn h id Wᶜ ∧
      (∀ x, ℓ (h x) = ℓ x) ∧ (∀ S : Set E, heightIndex (h '' S) ℓ = heightIndex S ℓ) := by
  rcases (L.space ∩ W).eq_empty_or_nonempty with hempty | ⟨z, hz, hzW⟩
  · have hid : IsPLHomeomorphOn (Homeomorph.refl E) univ univ := by
      refine ⟨bijOn_id univ, isPiecewiseAffineOn_id isOpen_univ, ?_⟩
      exact (isPiecewiseAffineOn_id isOpen_univ).congr fun _ hx =>
        (bijOn_id univ).invOn_invFunOn.1 hx
    refine ⟨Homeomorph.refl E, hid, ?_, fun _ _ => rfl, fun _ => rfl,
      fun _ => heightIndex_image _ hid (fun _ => rfl)⟩
    intro x hx
    exact (hfW ⟨hx, fun hxW => (show x ∈ (∅ : Set E) from hempty ▸ ⟨hx, hxW⟩).elim⟩).symm
  · obtain ⟨p, hpW, q, hqW, hp, hq⟩ := exists_lt_gt_linearMap_of_isOpen ℓ hℓ hWopen hzW
    have hzheight : ℓ z = r := hL hz
    rw [hzheight] at hp hq
    let hpL := isConeBase_of_subset_fiber ℓ L hL hp.ne
    let hqL := isConeBase_of_subset_fiber ℓ L hL hq.ne'
    obtain ⟨h, hh, hhf, -, -, hhfix, hhp, hhq, hPrad, hQrad⟩ :=
      exists_isPLHomeomorphOn_extension_coneComplex_union_radial hB hpL hqL
        (coneComplex_space_inter_of_subset_fiber ℓ hL hpL hqL hp hq)
        (frontier_coneComplex_union_subset_of_mem_nhdsWithin ℓ hB hL hpL hqL hp hq hbase) hf hfix
    have hcone {a : E} (haL : IsConeBase a L) (haW : a ∈ W) (ha : h a = a)
        (hrad : ∀ y ∈ L.space, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
          h (a + s • (y - a)) = a + s • (f y - a)) {x : E} (hx : x ∈ (coneComplex haL).space) :
        ℓ (h x) = ℓ x ∧ (x ∉ W → h x = x) := by
      rcases (mem_coneComplex_space_iff haL).mp hx with rfl | ⟨y, hy, s, hs, hs', rfl⟩
      · exact ⟨congrArg ℓ ha, fun hnot => (hnot haW).elim⟩
      · rw [hrad y hy s hs.le hs']
        have hfy : ℓ (f y) = ℓ y := (hL (hf.bijOn.mapsTo hy)).trans (hL hy).symm
        refine ⟨by simp only [map_add, map_sub, map_smul, hfy], ?_⟩
        intro hxW
        have hyW : y ∉ W := by
          intro hyW
          apply hxW
          simpa only [AffineMap.lineMap_apply_module', add_comm] using
            hW.lineMap_mem haW hyW ⟨hs.le, hs'⟩
        rw [hfW ⟨hy, hyW⟩, id_eq]
    have hproperties : ∀ x, ℓ (h x) = ℓ x ∧ (x ∉ W → h x = x) := by
      intro x
      by_cases hx : x ∈ (coneComplex hpL).space ∪ (coneComplex hqL).space
      · exact hx.elim (hcone hpL hpW hhp hPrad) (hcone hqL hqW hhq hQrad)
      · exact ⟨congrArg ℓ (hhfix hx), fun _ => hhfix hx⟩
    exact ⟨h, hh, hhf, fun x hx => (hproperties x).2 hx, fun x => (hproperties x).1,
      fun _ => heightIndex_image h hh (fun x => (hproperties x).1)⟩
open Classical in
theorem exists_isPLHomeomorphOn_extension_preserving_height
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) {r : ℝ}
    {L B : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    (hB : B.faces ⊆ L.faces) (hL : L.space ⊆ {x | ℓ x = r})
    (hbase : ∀ z ∈ L.space, z ∉ B.space → L.space ∈ 𝓝[{x | ℓ x = r}] z)
    {f : E → E} (hf : IsPLHomeomorphOn f L.space L.space) (hfix : EqOn f id B.space)
    {W : Set E} (hW : Convex ℝ W) (hWopen : IsOpen W) (hLW : L.space ⊆ W) :
    ∃ h : E ≃ₜ E, IsPLHomeomorphOn h univ univ ∧ EqOn h f L.space ∧ EqOn h id Wᶜ ∧
      (∀ x, ℓ (h x) = ℓ x) ∧ (∀ S : Set E, heightIndex (h '' S) ℓ = heightIndex S ℓ) := by
  exact exists_isPLHomeomorphOn_extension_preserving_height_of_eqOn_compl ℓ hℓ hB hL hbase
    hf hfix hW hWopen (fun _ hx => (hx.2 (hLW hx.1)).elim)
end DifferentialGeometry.Topology.PiecewiseLinear
end HeightExtension

section HeightGermTransport

open Set Topology Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem eventually_image_mem_le_of_height_preserving_homeomorph
    {E : Type*} [TopologicalSpace E] {Q : Set E} (H : E ≃ₜ E)
    (ℓ : E → ℝ) (hheight : ∀ x, ℓ (H x) = ℓ x) {q : E}
    (hhalf : ∀ᶠ x in 𝓝 q, x ∈ Q → ℓ x ≤ ℓ q) :
    ∀ᶠ y in 𝓝 (H q), y ∈ H '' Q → ℓ y ≤ ℓ (H q) := by
  have ht : Tendsto H.symm (𝓝 (H q)) (𝓝 q) := by
    simpa only [H.symm_apply_apply] using
      (H.symm.continuous.continuousAt (x := H q)).tendsto
  filter_upwards [ht.eventually hhalf] with y hy
  rintro ⟨x, hx, rfl⟩
  simp only [H.symm_apply_apply] at hy
  simpa only [hheight] using hy hx

theorem eventually_image_mem_ge_of_height_preserving_homeomorph
    {E : Type*} [TopologicalSpace E] {Q : Set E} (H : E ≃ₜ E)
    (ℓ : E → ℝ) (hheight : ∀ x, ℓ (H x) = ℓ x) {q : E}
    (hhalf : ∀ᶠ x in 𝓝 q, x ∈ Q → ℓ q ≤ ℓ x) :
    ∀ᶠ y in 𝓝 (H q), y ∈ H '' Q → ℓ (H q) ≤ ℓ y := by
  have ht : Tendsto H.symm (𝓝 (H q)) (𝓝 q) := by
    simpa only [H.symm_apply_apply] using
      (H.symm.continuous.continuousAt (x := H q)).tendsto
  filter_upwards [ht.eventually hhalf] with y hy
  rintro ⟨x, hx, rfl⟩
  simp only [H.symm_apply_apply] at hy
  simpa only [hheight] using hy hx

theorem eventually_image_boundary_fiber_iff_of_height_preserving_homeomorph
    {E : Type*} [TopologicalSpace E] {Q J : Set E} (H : E ≃ₜ E)
    (ℓ : E → ℝ) (hheight : ∀ x, ℓ (H x) = ℓ x) {q : E}
    (hboundary : ∀ᶠ x in 𝓝 q, x ∈ J ↔ x ∈ Q ∧ ℓ x = ℓ q) :
    ∀ᶠ y in 𝓝 (H q), y ∈ H '' J ↔ y ∈ H '' Q ∧ ℓ y = ℓ (H q) := by
  have ht : Tendsto H.symm (𝓝 (H q)) (𝓝 q) := by
    simpa only [H.symm_apply_apply] using
      (H.symm.continuous.continuousAt (x := H q)).tendsto
  filter_upwards [ht.eventually hboundary] with y hy
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [H.symm_apply_apply] at hy
    have hx' : x ∈ Q ∧ ℓ x = ℓ q := by
      exact hy.mp hx
    exact ⟨⟨x, hx'.1, rfl⟩, by simpa only [hheight] using hx'.2⟩
  · rintro ⟨⟨x, hx, rfl⟩, heq⟩
    simp only [H.symm_apply_apply] at hy
    refine ⟨x, ?_, rfl⟩
    apply hy.mpr
    simpa only [hheight] using And.intro hx heq

end DifferentialGeometry.Topology.PiecewiseLinear
end HeightGermTransport

section HeightPerturbationSymmetry

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_continuousLinearMap_injOn_preserving_strict_order_and_halfSpace_below_of_isPolyhedron
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A B : Set E} (hA : A.Finite) (hB : B.Finite)
    (ℓ m : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) {D : Set E} (hD : IsPolyhedron D) (p : E)
    (hlevel : ∀ x ∈ D, ℓ x = ℓ p) (hside : ∀ x ∈ D \ {p}, m p < m x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : E →L[ℝ] ℝ, dist f ℓ < ε ∧ f ≠ 0 ∧ InjOn f A ∧
      (∀ x ∈ B, ∀ y ∈ B, ℓ x < ℓ y → f x < f y) ∧
      ∀ x ∈ D \ {p}, f x < f p := by
  have hℓNeg : -ℓ ≠ 0 := neg_ne_zero.mpr hℓ
  have hlevelNeg : ∀ x ∈ D, (-ℓ) x = (-ℓ) p := by
    intro x hx
    simpa only [neg_apply, neg_inj] using hlevel x hx
  obtain ⟨g, hgε, hgne, hginj, hgorder, hgside⟩ :=
    exists_continuousLinearMap_injOn_preserving_strict_order_and_halfSpace_of_isPolyhedron
      hA hB (-ℓ) m hℓNeg hD p hlevelNeg hside hε
  refine ⟨-g, ?_, neg_ne_zero.mpr hgne, ?_, ?_, ?_⟩
  · calc
      dist (-g) ℓ = dist (-g) (-(-ℓ)) := congrArg (dist (-g)) (neg_neg ℓ).symm
      _ = dist g (-ℓ) := dist_neg_neg g (-ℓ)
      _ < ε := hgε
  · intro x hx y hy hxy
    exact hginj hx hy (neg_injective hxy)
  · intro x hx y hy hxy
    have hneg : (-ℓ) y < (-ℓ) x := by
      simpa only [neg_apply, neg_lt_neg_iff] using hxy
    have hgyx := hgorder y hy x hx hneg
    simpa only [neg_apply, neg_lt_neg_iff] using hgyx
  · intro x hx
    have hgpx := hgside x hx
    simpa only [neg_apply, neg_lt_neg_iff] using hgpx

end DifferentialGeometry.Topology.PiecewiseLinear
end HeightPerturbationSymmetry

section HeightSides

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem eventually_mem_halfSpace_or_of_closed_partition {A B : Set E}
    (hA : IsClosed A) (hB : IsClosed B) (P : Submodule ℝ E) (ℓ : E →ₗ[ℝ] ℝ)
    (hcover : ∀ᶠ x in 𝓝 0, x ∈ A ∪ B ↔ x ∈ P)
    (hinter : ∀ᶠ x in 𝓝 0, x ∈ A ∩ B ↔ x ∈ P ∧ ℓ x = 0)
    (hclA : (0 : E) ∈ closure (A \ B)) (hclB : (0 : E) ∈ closure (B \ A)) :
    (∀ᶠ x in 𝓝 0, x ∈ A ↔ x ∈ P ∧ 0 ≤ ℓ x) ∨
      (∀ᶠ x in 𝓝 0, x ∈ A ↔ x ∈ P ∧ ℓ x ≤ 0) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hcover.and hinter)
  let Cpos : Set E := ((P : Set E) ∩ Metric.ball 0 ε) ∩ {x | 0 < ℓ x}
  let Cneg : Set E := ((P : Set E) ∩ Metric.ball 0 ε) ∩ {x | ℓ x < 0}
  have hchoice {C : Set E} (hC : Convex ℝ C) (hCP : C ⊆ P) (hCε : C ⊆ Metric.ball 0 ε)
      (hCℓ : ∀ x ∈ C, ℓ x ≠ 0) : C ⊆ A ∨ C ⊆ B := by
    by_cases hCA : C ⊆ A
    · exact Or.inl hCA
    obtain ⟨x, hxC, hxA⟩ := Set.not_subset.mp hCA
    have hxB : x ∈ B := ((hball (hCε hxC)).1.mpr (hCP hxC)).resolve_left hxA
    refine Or.inr fun y hyC => ?_
    by_contra hyB
    have hyA : y ∈ A := ((hball (hCε hyC)).1.mpr (hCP hyC)).resolve_right hyB
    obtain ⟨z, hzC, hzA, hzB⟩ := isPreconnected_closed_iff.mp hC.isPreconnected A B hA hB
      (fun z hz => (hball (hCε hz)).1.mpr (hCP hz)) ⟨y, hyC, hyA⟩ ⟨x, hxC, hxB⟩
    exact hCℓ z hzC ((hball (hCε hzC)).2.mp ⟨hzA, hzB⟩).2
  have hpos : Cpos ⊆ A ∨ Cpos ⊆ B := hchoice
    ((P.convex.inter (convex_ball 0 ε)).inter (convex_halfSpace_gt ℓ.isLinear 0))
    (fun _ hx => hx.1.1) (fun _ hx => hx.1.2) (fun _ hx => ne_of_gt hx.2)
  have hneg : Cneg ⊆ A ∨ Cneg ⊆ B := hchoice
    ((P.convex.inter (convex_ball 0 ε)).inter (convex_halfSpace_lt ℓ.isLinear 0))
    (fun _ hx => hx.1.1) (fun _ hx => hx.1.2) (fun _ hx => ne_of_lt hx.2)
  have hnotA (hposA : Cpos ⊆ A) (hnegA : Cneg ⊆ A) : False := by
    obtain ⟨x, hx, hxε⟩ := Metric.mem_closure_iff.mp hclB ε hε
    have hxball : x ∈ Metric.ball 0 ε := by rwa [Metric.mem_ball, dist_comm]
    have hxP : x ∈ P := (hball hxball).1.mp (Or.inr hx.1)
    have hxne : ℓ x ≠ 0 := fun heq => hx.2 ((hball hxball).2.mpr ⟨hxP, heq⟩).1
    rcases hxne.lt_or_gt with hlt | hgt
    · exact hx.2 (hnegA ⟨⟨hxP, hxball⟩, hlt⟩)
    · exact hx.2 (hposA ⟨⟨hxP, hxball⟩, hgt⟩)
  have hnotB (hposB : Cpos ⊆ B) (hnegB : Cneg ⊆ B) : False := by
    obtain ⟨x, hx, hxε⟩ := Metric.mem_closure_iff.mp hclA ε hε
    have hxball : x ∈ Metric.ball 0 ε := by rwa [Metric.mem_ball, dist_comm]
    have hxP : x ∈ P := (hball hxball).1.mp (Or.inl hx.1)
    have hxne : ℓ x ≠ 0 := fun heq => hx.2 ((hball hxball).2.mpr ⟨hxP, heq⟩).2
    rcases hxne.lt_or_gt with hlt | hgt
    · exact hx.2 (hnegB ⟨⟨hxP, hxball⟩, hlt⟩)
    · exact hx.2 (hposB ⟨⟨hxP, hxball⟩, hgt⟩)
  rcases hpos with hposA | hposB <;> rcases hneg with hnegA | hnegB
  · exact (hnotA hposA hnegA).elim
  · refine Or.inl ?_
    filter_upwards [Metric.ball_mem_nhds (0 : E) hε] with x hx
    constructor
    · intro hxA
      have hxP : x ∈ P := (hball hx).1.mp (Or.inl hxA)
      refine ⟨hxP, le_of_not_gt fun hlt => ?_⟩
      have hxB := hnegB ⟨⟨hxP, hx⟩, hlt⟩
      exact hlt.ne ((hball hx).2.mp ⟨hxA, hxB⟩).2
    · rintro ⟨hxP, hxge⟩
      rcases hxge.eq_or_lt with heq | hlt
      · exact ((hball hx).2.mpr ⟨hxP, heq.symm⟩).1
      · exact hposA ⟨⟨hxP, hx⟩, hlt⟩
  · refine Or.inr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : E) hε] with x hx
    constructor
    · intro hxA
      have hxP : x ∈ P := (hball hx).1.mp (Or.inl hxA)
      refine ⟨hxP, le_of_not_gt fun hgt => ?_⟩
      have hxB := hposB ⟨⟨hxP, hx⟩, hgt⟩
      exact hgt.ne' ((hball hx).2.mp ⟨hxA, hxB⟩).2
    · rintro ⟨hxP, hxle⟩
      rcases hxle.lt_or_eq with hlt | heq
      · exact hnegA ⟨⟨hxP, hx⟩, hlt⟩
      · exact ((hball hx).2.mpr ⟨hxP, heq⟩).1
  · exact (hnotB hposB hnegB).elim

variable [FiniteDimensional ℝ E]

theorem eventually_mem_fiber_iff_mem_levelPolygon_of_ne_vertex
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsCombinatorialManifold 2 K)
    (hdimE : Module.finrank ℝ E = 3) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    {p : E} (hp : p ∈ K.vertices) {J : Set E} (hJ : J ∈ levelPolygons K.space ℓ (ℓ p))
    {q : E} (hq : q ∈ J) (hqp : q ≠ p) :
    ∀ᶠ x in 𝓝 q, x ∈ K.space ∩ {y | ℓ y = ℓ p} ↔ x ∈ J := by
  let C := levelPolygons K.space ℓ (ℓ p) \ {J}
  have hC : C.Finite := (finite_levelPolygons K (fun s hs => hK.card_le K hs) hdimE ℓ hℓ hinj (ℓ
      p)).subset sdiff_subset
  have hclosed : IsClosed ({p} ∪ ⋃₀ C) := by
    rw [sUnion_eq_biUnion]
    exact isClosed_singleton.union (hC.isClosed_biUnion fun T hT => hT.1.1.isPolyhedron.isClosed)
  have hqC : q ∉ {p} ∪ ⋃₀ C := by
    rintro (heq | hqC)
    · exact hqp heq
    obtain ⟨T, hT, hqT⟩ := mem_sUnion.mp hqC
    exact hqp (inter_subset_singleton_levelPolygons_of_ne K hK hdimE ℓ hℓ hinj hp hJ hT.1
      (Ne.symm hT.2) ⟨hq, hqT⟩)
  filter_upwards [hclosed.isOpen_compl.mem_nhds hqC] with x hx
  constructor
  · intro hxlevel
    rw [fiber_eq_singleton_union_sUnion_levelPolygons K hK hdimE ℓ hℓ hinj hp] at hxlevel
    rcases hxlevel with hxp | hxpoly
    · exact (hx (Or.inl hxp)).elim
    obtain ⟨T, hT, hxT⟩ := mem_sUnion.mp hxpoly
    by_cases hTJ : T = J
    · exact hTJ ▸ hxT
    · exact (hx (Or.inr (mem_sUnion.mpr ⟨T, ⟨hT, hTJ⟩, hxT⟩))).elim
  · exact fun hxJ => hJ.2 hxJ

theorem eventually_mem_halfSpace_or_of_levelPolygon_partition
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsCombinatorialManifold 2 K)
    (hdimE : Module.finrank ℝ E = 3) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    {p : E} (hp : p ∈ K.vertices) {J A B : Set E} (hJ : J ∈ levelPolygons K.space ℓ (ℓ p))
    (hA : IsClosed A) (hB : IsClosed B) (hunion : A ∪ B = K.space) (hinter : A ∩ B = J)
    (hclA : closure (A \ B) = A) (hclB : closure (B \ A) = B) {q : E} (hq : q ∈ J) (hqp : q ≠ p) :
    (∀ᶠ x in 𝓝 q, x ∈ A ↔ x ∈ K.space ∧ ℓ q ≤ ℓ x) ∨
      (∀ᶠ x in 𝓝 q, x ∈ A ↔ x ∈ K.space ∧ ℓ x ≤ ℓ q) := by
  classical
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro hz
    apply hℓ
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) hz
  have hqheight : ℓ q = ℓ p := (hJ.2 hq).2
  have hqK : q ∈ K.space := (hJ.2 hq).1
  have hqv : q ∉ K.vertices := fun hqv => hqp (hinj hqv hp hqheight)
  have hqA : q ∈ A := (hinter.symm.subset hq).1
  have hqB : q ∈ B := (hinter.symm.subset hq).2
  obtain ⟨s, hs, hqs⟩ := exists_face_mem_openSimplex K hqK
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
    (one_lt_card_of_mem_openSimplex_of_notMem_vertices K hs hqs hqv)
  have habspan : a - b ∈ vectorSpan ℝ (s : Set E) := vsub_mem_vectorSpan ℝ ha hb
  have habne : ℓ (a - b) ≠ 0 := by
    rw [map_sub, sub_ne_zero]
    intro heq
    exact hab (hinj (K.down_closed hs (Finset.singleton_subset_iff.mpr ha)
        (Finset.singleton_nonempty a))
      (K.down_closed hs (Finset.singleton_subset_iff.mpr hb) (Finset.singleton_nonempty b)) heq)
  obtain ⟨g, P, -, hg0, -, -, hheight, hchart⟩ :=
    exists_height_preserving_chart_of_transverse_face K hK ℓ hs hqs habspan habne
  have hgc : Filter.Tendsto g (𝓝 0) (𝓝 q) := by
    simpa only [hg0] using (g.continuous.continuousAt (x := 0)).tendsto
  have hgs : Filter.Tendsto g.symm (𝓝 q) (𝓝 0) := by
    rw [← hg0]
    simpa only [g.symm_apply_apply] using (g.symm.continuous.continuousAt (x := g 0)).tendsto
  have hlocal : ∀ᶠ y in 𝓝 0, g y ∈ K.space ↔ y ∈ P := by
    filter_upwards [hgc.eventually hchart] with y hy
    refine hy.trans ⟨?_, fun hyp => ⟨y, hyp, rfl⟩⟩
    rintro ⟨z, hz, hzy⟩
    exact g.injective hzy ▸ hz
  have hcover' : ∀ᶠ y in 𝓝 0, y ∈ g ⁻¹' A ∪ g ⁻¹' B ↔ y ∈ P := by
    filter_upwards [hlocal] with y hy
    change g y ∈ A ∪ B ↔ y ∈ P
    rwa [hunion]
  have hinter' : ∀ᶠ y in 𝓝 0, y ∈ g ⁻¹' A ∩ g ⁻¹' B ↔ y ∈ P ∧ ℓ.toLinearMap y = 0 := by
    filter_upwards [hlocal, hgc.eventually (eventually_mem_fiber_iff_mem_levelPolygon_of_ne_vertex
      K hK hdimE ℓ.toLinearMap hlinear hinj hp hJ hq hqp)] with y hy hJy
    change g y ∈ A ∩ B ↔ y ∈ P ∧ ℓ y = 0
    rw [hinter, ← hJy]
    change (g y ∈ K.space ∧ ℓ (g y) = ℓ p) ↔ _
    rw [hy, hheight, hqheight, add_eq_right]
  have hclosureA : (0 : E) ∈ closure ((g ⁻¹' A) \ (g ⁻¹' B)) := by
    change (0 : E) ∈ closure (g ⁻¹' (A \ B))
    rw [← g.preimage_closure]
    change g 0 ∈ closure (A \ B)
    rwa [hg0, hclA]
  have hclosureB : (0 : E) ∈ closure ((g ⁻¹' B) \ (g ⁻¹' A)) := by
    change (0 : E) ∈ closure (g ⁻¹' (B \ A))
    rw [← g.preimage_closure]
    change g 0 ∈ closure (B \ A)
    rwa [hg0, hclB]
  rcases eventually_mem_halfSpace_or_of_closed_partition (hA.preimage g.continuous) (hB.preimage
      g.continuous)
    P ℓ.toLinearMap hcover' hinter' hclosureA hclosureB with hge | hle
  · refine Or.inl ?_
    filter_upwards [hgs.eventually hge, hgs.eventually hlocal] with x hx hxS
    have hAx : x ∈ A ↔ g.symm x ∈ P ∧ 0 ≤ ℓ (g.symm x) := by
      change (g (g.symm x) ∈ A ↔ g.symm x ∈ P ∧ 0 ≤ ℓ (g.symm x)) at hx
      rwa [g.apply_symm_apply] at hx
    have hPx : g.symm x ∈ P ↔ x ∈ K.space := by
      simpa only [g.apply_symm_apply] using hxS.symm
    have hlevel : ℓ x = ℓ (g.symm x) + ℓ q := by
      simpa only [g.apply_symm_apply] using hheight (g.symm x)
    rw [hAx, hPx]
    exact and_congr_right fun _ => by constructor <;> intro h <;> linarith
  · refine Or.inr ?_
    filter_upwards [hgs.eventually hle, hgs.eventually hlocal] with x hx hxS
    have hAx : x ∈ A ↔ g.symm x ∈ P ∧ ℓ (g.symm x) ≤ 0 := by
      change (g (g.symm x) ∈ A ↔ g.symm x ∈ P ∧ ℓ (g.symm x) ≤ 0) at hx
      rwa [g.apply_symm_apply] at hx
    have hPx : g.symm x ∈ P ↔ x ∈ K.space := by
      simpa only [g.apply_symm_apply] using hxS.symm
    have hlevel : ℓ x = ℓ (g.symm x) + ℓ q := by
      simpa only [g.apply_symm_apply] using hheight (g.symm x)
    rw [hAx, hPx]
    exact and_congr_right fun _ => by constructor <;> intro h <;> linarith

theorem eventually_mem_halfSpace_along_levelPolygon_disk_partition
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsCombinatorialManifold 2 K)
    (hdimE : Module.finrank ℝ E = 3) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    {p : E} (hp : p ∈ K.vertices) {J A B : Set E} (hJ : J ∈ levelPolygons K.space ℓ (ℓ p))
    {gA gB : (Fin 3 → ℝ) → E} (hgA : IsPLHomeomorphOn gA (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) A)
    (hgB : IsPLHomeomorphOn gB (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) B)
    (hunion : A ∪ B = K.space) (hinter : A ∩ B = J)
    (hgAJ : gA '' stdSimplexBoundary 2 = J) (hgBJ : gB '' stdSimplexBoundary 2 = J) :
    (∀ q ∈ J \ {p}, ∀ᶠ x in 𝓝 q, x ∈ A ↔ x ∈ K.space ∧ ℓ p ≤ ℓ x) ∨
      (∀ q ∈ J \ {p}, ∀ᶠ x in 𝓝 q, x ∈ A ↔ x ∈ K.space ∧ ℓ x ≤ ℓ p) := by
  have hA : IsPLBall 2 A := ⟨gA, hgA⟩
  have hB : IsPLBall 2 B := ⟨gB, hgB⟩
  have hdiffA : A \ B = A \ J := by
    rw [← hinter]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  have hdiffB : B \ A = B \ J := by
    rw [← hinter]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  have hclA : closure (A \ B) = A := by
    rw [hdiffA, ← hgAJ]
    exact hgA.closure_sdiff_image_stdSimplexBoundary
  have hclB : closure (B \ A) = B := by
    rw [hdiffB, ← hgBJ]
    exact hgB.closure_sdiff_image_stdSimplexBoundary
  let U : Set E := {q | ∀ᶠ x in 𝓝 q, x ∈ A ↔ x ∈ K.space ∧ ℓ p ≤ ℓ x}
  let V : Set E := {q | ∀ᶠ x in 𝓝 q, x ∈ A ↔ x ∈ K.space ∧ ℓ x ≤ ℓ p}
  have hU : IsOpen U := isOpen_setOfPred_eventually_nhds
  have hV : IsOpen V := isOpen_setOfPred_eventually_nhds
  have hcover : J \ {p} ⊆ U ∪ V := by
    rintro q ⟨hq, hqp⟩
    have hchoice := eventually_mem_halfSpace_or_of_levelPolygon_partition K hK hdimE ℓ hℓ hinj hp hJ
      hA.isPolyhedron.isClosed hB.isPolyhedron.isClosed hunion hinter hclA hclB hq hqp
    have hheight : ℓ q = ℓ p := (hJ.2 hq).2
    rw [hheight] at hchoice
    exact hchoice
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro hz
    apply hℓ
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) hz
  have hnotboth : ∀ q ∈ J \ {p}, q ∈ U → q ∈ V → False := by
    intro q hq hqU hqV
    have hqcl : q ∈ closure (A \ B) := hclA.symm ▸ (hinter.symm.subset hq.1).1
    have havoid : ∀ᶠ x in 𝓝 q, x ∉ A \ B := by
      filter_upwards [hqU, hqV, eventually_mem_fiber_iff_mem_levelPolygon_of_ne_vertex
        K hK hdimE ℓ.toLinearMap hlinear hinj hp hJ hq.1 hq.2] with x hxU hxV hxJ
      rintro ⟨hxA, hxB⟩
      have hlevel : ℓ x = ℓ p := le_antisymm (hxV.mp hxA).2 (hxU.mp hxA).2
      have hxJ' : x ∈ J := hxJ.mp ⟨(hxU.mp hxA).1, hlevel⟩
      exact hxB (hinter.symm.subset hxJ').2
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp havoid
    obtain ⟨x, hx, hxε⟩ := Metric.mem_closure_iff.mp hqcl ε hε
    exact hball (by rwa [Metric.mem_ball, dist_comm]) hx
  change J \ {p} ⊆ U ∨ J \ {p} ⊆ V
  by_cases hsub : J \ {p} ⊆ U
  · exact Or.inl hsub
  obtain ⟨q, hq, hqU⟩ := Set.not_subset.mp hsub
  have hqV := (hcover hq).resolve_left hqU
  refine Or.inr fun r hr => ?_
  by_contra hrV
  have hrU := (hcover hr).resolve_right hrV
  obtain ⟨z, hz, hzU, hzV⟩ := (hJ.1.isConnected_sdiff_singleton_one p).isPreconnected
    U V hU hV hcover ⟨r, hr, hrU⟩ ⟨q, hq, hqV⟩
  exact hnotboth z hz hzU hzV

private theorem eventually_mem_opposite_halfSpace_of_partition {X : Type*} [TopologicalSpace X]
    {A B S J : Set X} (hunion : A ∪ B = S) (hinter : A ∩ B = J) (f : X → ℝ) (r : ℝ) {q : X}
    (hJ : ∀ᶠ x in 𝓝 q, x ∈ S ∩ {y | f y = r} ↔ x ∈ J)
    (hA : ∀ᶠ x in 𝓝 q, x ∈ A ↔ x ∈ S ∧ r ≤ f x) :
    ∀ᶠ x in 𝓝 q, x ∈ B ↔ x ∈ S ∧ f x ≤ r := by
  filter_upwards [hJ, hA] with x hxJ hxA
  constructor
  · intro hxB
    have hxS : x ∈ S := hunion ▸ Or.inr hxB
    refine ⟨hxS, le_of_not_gt fun hgt => ?_⟩
    have hxA' := hxA.mpr ⟨hxS, hgt.le⟩
    have heq : f x = r := (hxJ.mpr (hinter.subset ⟨hxA', hxB⟩)).2
    exact hgt.ne' heq
  · rintro ⟨hxS, hxle⟩
    by_cases hxB : x ∈ B
    · exact hxB
    have hxA' : x ∈ A := (hunion.symm.subset hxS).resolve_right hxB
    have heq : f x = r := le_antisymm hxle (hxA.mp hxA').2
    exact (hinter.symm.subset (hxJ.mp ⟨hxS, heq⟩)).2

theorem eventually_mem_opposite_halfSpaces_along_levelPolygon_disk_partition
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsCombinatorialManifold 2 K)
    (hdimE : Module.finrank ℝ E = 3) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    {p : E} (hp : p ∈ K.vertices) {J A B : Set E} (hJ : J ∈ levelPolygons K.space ℓ (ℓ p))
    {gA gB : (Fin 3 → ℝ) → E} (hgA : IsPLHomeomorphOn gA (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) A)
    (hgB : IsPLHomeomorphOn gB (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) B)
    (hunion : A ∪ B = K.space) (hinter : A ∩ B = J)
    (hgAJ : gA '' stdSimplexBoundary 2 = J) (hgBJ : gB '' stdSimplexBoundary 2 = J) :
    (∀ q ∈ J \ {p}, ∀ᶠ x in 𝓝 q,
      (x ∈ A ↔ x ∈ K.space ∧ ℓ p ≤ ℓ x) ∧ (x ∈ B ↔ x ∈ K.space ∧ ℓ x ≤ ℓ p)) ∨
    (∀ q ∈ J \ {p}, ∀ᶠ x in 𝓝 q,
      (x ∈ A ↔ x ∈ K.space ∧ ℓ x ≤ ℓ p) ∧ (x ∈ B ↔ x ∈ K.space ∧ ℓ p ≤ ℓ x)) := by
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro hz
    apply hℓ
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) hz
  have hlocal : ∀ q ∈ J \ {p}, ∀ᶠ x in 𝓝 q, x ∈ K.space ∩ {y | ℓ y = ℓ p} ↔ x ∈ J :=
    fun _ hq => eventually_mem_fiber_iff_mem_levelPolygon_of_ne_vertex K hK hdimE ℓ.toLinearMap
        hlinear hinj hp hJ hq.1 hq.2
  rcases eventually_mem_halfSpace_along_levelPolygon_disk_partition K hK hdimE ℓ hℓ hinj hp hJ hgA
      hgB
    hunion hinter hgAJ hgBJ with hge | hle
  · refine Or.inl fun q hq => ?_
    exact (hge q hq).and (eventually_mem_opposite_halfSpace_of_partition hunion hinter ℓ (ℓ p)
        (hlocal q hq) (hge q hq))
  · refine Or.inr fun q hq => ?_
    have hJneg : ∀ᶠ x in 𝓝 q, x ∈ K.space ∩ {y | -ℓ y = -ℓ p} ↔ x ∈ J := by
      simpa only [neg_inj] using hlocal q hq
    have hAneg : ∀ᶠ x in 𝓝 q, x ∈ A ↔ x ∈ K.space ∧ -ℓ p ≤ -ℓ x := by
      simpa only [neg_le_neg_iff] using hle q hq
    have hB := eventually_mem_opposite_halfSpace_of_partition hunion hinter (fun x => -ℓ x) (-ℓ p)
        hJneg hAneg
    have hB' : ∀ᶠ x in 𝓝 q, x ∈ B ↔ x ∈ K.space ∧ ℓ p ≤ ℓ x := by
      simpa only [neg_le_neg_iff] using hB
    exact (hle q hq).and hB'

end DifferentialGeometry.Topology.PiecewiseLinear
end HeightSides

section HeightStarDecomposition

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem biUnion_heightSectionCells_subset_closedStar_eq
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hdim : Module.finrank ℝ E = 3) (hK : closure (interior K.space) = K.space)
    (ℓ : E →ₗ[ℝ] ℝ) (hinj : InjOn ℓ K.vertices) {p : E} (hp : {p} ∈ K.faces)
    (hD : IsPLBall 2 (K.space ∩ {x | ℓ x = ℓ p})) :
    (⋃ C ∈ (heightSectionCells 2 K ℓ (ℓ p)).filter (fun C => C ⊆ closedStar K p), C) =
      closedStar K p ∩ {x | ℓ x = ℓ p} := by
  classical
  let cells := (heightSectionCells 2 K ℓ (ℓ p)).filter (fun C => C ⊆ closedStar K p)
  have hclosed : IsClosed (⋃ C ∈ cells, C) := cells.finite_toSet.isClosed_biUnion
    (fun _ hC => (isPLBall_of_mem_heightSectionCells (Finset.mem_filter.mp
        hC).1).isPolyhedron.isClosed)
  have hverts : K.vertices.Finite :=
    (Set.toFinite K.faces).preimage Finset.singleton_injective.injOn
  have hsub : (closedStar K p ∩ {x | ℓ x = ℓ p}) \ K.vertices ⊆ ⋃ C ∈ cells, C := by
    rintro x ⟨⟨hx, hxr⟩, hxnot⟩
    obtain ⟨s, ⟨hs, hps⟩, hxs⟩ := mem_iUnion₂.mp hx
    obtain ⟨t, ht, hst, hcard⟩ :=
      exists_face_superset_card_eq_finrank_succ K isOpen_interior hK.symm hs
    have hpt : p ∈ t := hst ((Geometry.SimplicialComplex.vertex_mem_convexHull_iff (K := K) hp hs).mp hps)
    have hxt := convexHull_mono (Finset.coe_subset.mpr hst) hxs
    have htverts : (t : Set E) ⊆ K.vertices := fun v hv =>
      K.down_closed ht (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    rcases convexHull_inter_fiber_eq_singleton_or_exists_lt_and_gt t (K.indep ht)
      ℓ (hinj.mono htverts) ⟨x, hxt, hxr⟩ with ⟨v, hv, heq⟩ | ⟨hbelow, habove⟩
    · have hxv : x = v := heq.subset ⟨hxt, hxr⟩
      exact (hxnot (hxv.symm ▸ htverts hv)).elim
    · refine mem_iUnion₂.mpr ⟨convexHull ℝ (t : Set E) ∩ {x | ℓ x = ℓ p}, ?_, hxt, hxr⟩
      refine Finset.mem_filter.mpr ⟨mem_heightSectionCells_iff.mpr
        ⟨t, ht, by simpa only [hdim] using hcard, hbelow, habove, rfl⟩, ?_⟩
      intro y hy
      exact mem_iUnion₂.mpr ⟨t, ⟨ht, subset_convexHull ℝ _ hpt⟩, hy.1⟩
  apply Subset.antisymm
  · refine iUnion₂_subset fun C hC => ?_
    obtain ⟨hC, hCstar⟩ := Finset.mem_filter.mp hC
    exact fun x hx => ⟨hCstar hx, (subset_fiber_of_mem_heightSectionCells hC hx).2⟩
  · have h := closure_mono hsub
    have hstar : IsPLBall 2 (closedStar K p ∩ {x | ℓ x = ℓ p}) :=
      isPLBall_closedStar_inter_fiber K hp ℓ hD
    rwa [hstar.closure_sdiff_of_finite hverts, hclosed.closure_eq] at h

theorem exists_free_heightSectionCell_outside_closedStar
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hdim : Module.finrank ℝ E = 3) (hK : closure (interior K.space) = K.space)
    (ℓ : E →ₗ[ℝ] ℝ) (hinj : InjOn ℓ K.vertices) {p : E} (hp : {p} ∈ K.faces)
    (hD : IsPLBall 2 (K.space ∩ {x | ℓ x = ℓ p}))
    (hne : closedStar K p ∩ {x | ℓ x = ℓ p} ≠ K.space ∩ {x | ℓ x = ℓ p}) :
    ∃ (L : Geometry.SimplicialComplex ℝ E) (C : Set E), L.faces.Finite ∧
      L.space = K.space ∩ {x | ℓ x = ℓ p} ∧
      IsPLDiskDecomposition L (heightSectionCells 2 K ℓ (ℓ p)) ∧
      C ∈ heightSectionCells 2 K ℓ (ℓ p) ∧ ¬C ⊆ closedStar K p ∧ IsFreeDiskCell L C := by
  classical
  obtain ⟨L, hLfin, hLspace, hdec⟩ :=
    exists_isPLDiskDecomposition_heightSectionCells K hdim hK ℓ hinj (ℓ p) hD
  have hcover := biUnion_heightSectionCells_subset_closedStar_eq K hdim hK ℓ hinj hp hD
  obtain ⟨C, hC, hnot, hfree⟩ := hdec.exists_free_disk_cell_not_subset
    (Finset.filter_subset (fun C => C ⊆ closedStar K p) _)
    (isPLBall_closedStar_inter_fiber K hp ℓ hD) hcover.symm
    (fun heq => hne (heq.trans hLspace))
  refine ⟨L, C, hLfin, hLspace, hdec, hC, ?_, hfree⟩
  intro hCstar
  exact hnot (fun x hx => ⟨hCstar hx, (subset_fiber_of_mem_heightSectionCells hC hx).2⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
end HeightStarDecomposition
