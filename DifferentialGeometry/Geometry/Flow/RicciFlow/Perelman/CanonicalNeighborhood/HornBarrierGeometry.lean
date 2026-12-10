module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornDefs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornBarriersRadialNesting
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Analysis.Asymptotics.AsymptoticRatio

@[expose] public section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff ENNReal

universe u

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]

omit [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.isCompact_range_hornBarrierSphere {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} {H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g}
    {ray : Geometry.EndRay H.endpoint} {d : ℕ → ℝ} (b : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.HornBarriers H ray d) (i : ℕ) :
    IsCompact (Set.range (b.sphere i)) := by
  have h : IsCompact (Set.image (b.sphere i) Set.univ) :=
    (Topology.IsEmbedding.isCompact_iff (b.embedding i)).mp isCompact_univ
  rwa [Set.image_univ] at h

omit [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.isConnected_range_hornBarrierSphere {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    {H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g} {ray : Geometry.EndRay H.endpoint} {d : ℕ → ℝ}
    (b : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.HornBarriers H ray d) (i : ℕ) : IsConnected (Set.range (b.sphere i)) := by
  let : ConnectedSpace (Sphere 2) := Subtype.connectedSpace
    (isConnected_sphere (E := EuclideanSpace ℝ (Fin 3))
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 zero_le_one)
  exact isConnected_range (b.embedding i).continuous

omit [SigmaCompactSpace W] in
def _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.endDistance (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) (x : W) : ℝ :=
  dist (x : UniformSpace.Completion W) H.endpoint

omit [SigmaCompactSpace W] in
def _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.hornScaleAnnulus (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) (delta d : ℝ) :
    Set W :=
  {x : W | (1 - delta) * d < endDistance g H x ∧ endDistance g H x < (1 + delta) * d}

omit [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.eventually_range_hornBarrierSphere_subset_annulus {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    {H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g} {ray : Geometry.EndRay H.endpoint} {d : ℕ → ℝ} (b : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.HornBarriers H ray d)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∀ᶠ i in Filter.atTop, Set.range (b.sphere i) ⊆ hornScaleAnnulus g H delta (d i) := by
  obtain ⟨L, hL, hb⟩ := b.diameter_bound
  filter_upwards [hb, DifferentialGeometry.Analysis.Asymptotics.div_sqrt_lt_mul_of_tendsto_mul_sq_atTop
    (fun i => (hd i).1) hlarge hL hdelta] with i hi hsmall
  intro x hx
  have hcenter : dist (ray.point (d i)) x ≤
      L / Real.sqrt (metricScalarAt g (ray.point (d i))) := hi x hx
  have hle : dist (ray.point (d i)) x < delta * d i := lt_of_le_of_lt hcenter hsmall
  have hdpos : 0 < d i := (hd i).1
  have hrad : dist (ray.point (d i) : UniformSpace.Completion W) H.endpoint = d i :=
    ray.radial (d i) (hd i)
  have hdist_px : dist (ray.point (d i) : UniformSpace.Completion W)
      (x : UniformSpace.Completion W) = dist (ray.point (d i)) x :=
    UniformSpace.Completion.dist_eq _ _
  have hdist_xp : dist (x : UniformSpace.Completion W)
      (ray.point (d i) : UniformSpace.Completion W) = dist (ray.point (d i)) x := by
    rw [UniformSpace.Completion.dist_eq, dist_comm]
  constructor
  · rw [endDistance]
    have htri := dist_triangle (ray.point (d i) : UniformSpace.Completion W)
      (x : UniformSpace.Completion W) H.endpoint
    rw [hdist_px, hrad] at htri
    nlinarith [htri, hle]
  · rw [endDistance]
    have htri := dist_triangle (x : UniformSpace.Completion W)
      (ray.point (d i) : UniformSpace.Completion W) H.endpoint
    rw [hdist_xp, hrad] at htri
    linarith

omit [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.eventually_hornBarrierSphere_separates_paths {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    {H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g} {ray : Geometry.EndRay H.endpoint} {d : ℕ → ℝ} (b : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.HornBarriers H ray d)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    {delta : ℝ} (hdelta : 0 < delta) (hdelta10 : delta < 1 / 10) :
    ∀ᶠ i in Filter.atTop, ∀ c : C(Set.Icc (0 : ℝ) 1, W),
      dist (c ⟨0, by simp⟩ : UniformSpace.Completion W) H.endpoint < (1 - delta) * d i →
      (1 + delta) * d i < dist (c ⟨1, by simp⟩ : UniformSpace.Completion W) H.endpoint →
      ∃ t, c t ∈ Set.range (b.sphere i) := by
  filter_upwards [b.radial_barrier delta hdelta hdelta10] with i hi
  intro c hc0 hc1
  refine hi c ?_ ?_
  · rw [div_lt_iff₀ (hd i).1]
    exact hc0
  · rw [lt_div_iff₀ (hd i).1]
    exact hc1

omit [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.eventually_exists_compact_connected_hornBarrier_in_annulus
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} {H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g} {ray : Geometry.EndRay H.endpoint}
    {d : ℕ → ℝ} (b : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.HornBarriers H ray d) (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop)
    {delta : ℝ} (hdelta : 0 < delta) (hdelta10 : delta < 1 / 10) :
    ∀ᶠ i in Filter.atTop, ∃ K : Set W,
      IsCompact K ∧ IsConnected K ∧ K.Nonempty ∧
      K ⊆ hornScaleAnnulus g H delta (d i) ∧
      (∀ c : C(Set.Icc (0 : ℝ) 1, W),
        dist (c ⟨0, by simp⟩ : UniformSpace.Completion W) H.endpoint < (1 - delta) * d i →
        (1 + delta) * d i < dist (c ⟨1, by simp⟩ : UniformSpace.Completion W) H.endpoint →
        ∃ t, c t ∈ K) := by
  filter_upwards [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.eventually_range_hornBarrierSphere_subset_annulus b hd hlarge hdelta,
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.eventually_hornBarrierSphere_separates_paths b hd hdelta hdelta10]
    with i hann hsep
  exact ⟨Set.range (b.sphere i), DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.isCompact_range_hornBarrierSphere b i,
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.isConnected_range_hornBarrierSphere b i,
    (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.isConnected_range_hornBarrierSphere b i).nonempty, hann, hsep⟩

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.exists_compact_connected_nonempty_sphere_three :
    ∃ K : Set (EuclideanSpace ℝ (Fin 3)), IsCompact K ∧ IsConnected K ∧ K.Nonempty := by
  have hconn : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) _ zero_le_one
  exact ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, hconn, hconn.nonempty⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

section x_descaf_design_111_07


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.ambientMetric
attribute [local instance] DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndAngles.metric

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]

omit [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.hornRadialExitPositionAtEndChart_of_hornRadialOuterPosition
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ)
    (hout : HornRadialOuterPosition g H ray d) :
    HornRadialExitPositionAtEndChart g H ray d := by
  intro e he he10
  filter_upwards [hout e he he10] with i hi hx x hxfar
  have htube : neckTube g H ray d i = (endChart g H (ray.point (d i)) hx).cross.tube := by
    rw [neckTube, dite_eq_left hx]
  rw [htube] at hi
  exact hi x hxfar

omit [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.hornRadialExitPositionAtEndChart_iff_hornRadialOuterPosition
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0)) :
    HornRadialExitPositionAtEndChart g H ray d ↔ HornRadialOuterPosition g H ray d := by
  refine ⟨?_, fun hout =>
    hornRadialExitPositionAtEndChart_of_hornRadialOuterPosition H ray d hout⟩
  intro hexit e he he10
  filter_upwards [hexit e he he10, eventually_mem_tail g H ray d hd hzero] with i hi hgood
  intro x hxfar
  have htube : neckTube g H ray d i = (endChart g H (ray.point (d i)) hgood).cross.tube := by
    rw [neckTube, dite_eq_left hgood]
  rw [htube]
  exact hi hgood x hxfar

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.hornRadialPosition_iff_hornRadialExitPositionAtEndChart
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ)
    (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop) :
    HornRadialPosition g H ray d ↔ HornRadialExitPositionAtEndChart g H ray d :=
  (hornRadialPosition_iff_hornRadialOuterPosition H ray d hd hzero hlarge).trans
    (hornRadialExitPositionAtEndChart_iff_hornRadialOuterPosition H ray d hd hzero).symm

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.finite_horn_barriers_iff_without_endGeometry (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) :
    (∀ (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) (_endData : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndGeometry H) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ),
        (∀ i, d i ∈ Set.Ioc 0 ray.length) → Filter.Tendsto d Filter.atTop (nhds 0) →
        Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
          Filter.atTop Filter.atTop →
        Nonempty (DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.HornBarriers H ray d)) ↔
      (∀ (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (d : ℕ → ℝ),
        (∀ i, d i ∈ Set.Ioc 0 ray.length) → Filter.Tendsto d Filter.atTop (nhds 0) →
        Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
          Filter.atTop Filter.atTop →
        Nonempty (DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.HornBarriers H ray d)) := by
  constructor
  · intro h H ray d hd hzero hlarge
    exact h H (Classical.choice (finite_horn_end_rays H)) ray d hd hzero hlarge
  · intro h H _endData ray d hd hzero hlarge
    exact h H ray d hd hzero hlarge

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end x_descaf_design_111_07
