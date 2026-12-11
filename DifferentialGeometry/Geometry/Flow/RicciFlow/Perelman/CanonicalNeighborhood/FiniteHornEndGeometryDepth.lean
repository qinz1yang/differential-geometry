module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ConeConvergence
public import DifferentialGeometry.Geometry.Comparison.Ends.Shortcut

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Set Manifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.exists_finiteHorn_end_geometry_depth :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (W : Type u) [MetricSpace W] [ChartedSpace ThreeSpace W]
      [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W], ∀ (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g),
      H₀ ≤ H.collarDepth →
      (∃ d : ℝ, 0 < d ∧ ∀ a b : Geometry.EndRay H.endpoint,
        ∀ lo hi : Fin 2 → ℝ, (∀ k, 0 < lo k) →
        hi 0 ≤ a.length → hi 1 ≤ b.length → (∀ k, hi k ≤ d) →
        Nonempty (DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.RayApproximation H a b lo hi)) ∧
      Nonempty (DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndAngles H) ∧
      ∀ angles : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndAngles H, ∃ d : ℝ, 0 < d ∧ ∀ a b : Geometry.EndRay H.endpoint,
        ∀ s t : ℝ, s ∈ Ioc 0 (min a.length d) → t ∈ Ioc 0 (min b.length d) →
          DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endComparisonAngle a b s t ≤ angles.angle a b := by
  obtain ⟨H₀, hH₀, hsave⟩ := DifferentialGeometry.Geometry.Comparison.exists_no_endpoint_shortcut_depth_uniform_in_manifold.{u}
  refine ⟨H₀, hH₀, ?_⟩
  intro W _ _ _ _ g H hdepth
  have hno := hsave W g H hdepth
  obtain ⟨d, hd, hm⟩ := finiteHorn_end_angle_monotone_of_endRay_dist_lt_sum g H hno
  refine ⟨?_, finite_horn_end_angle_of_monotone H d hd hm, ?_⟩
  · obtain ⟨r, hr, happ⟩ := DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.finiteHorn_ray_approximation_in_subend_of_endRay_dist_lt_sum g H hno 0
    refine ⟨r, hr, ?_⟩
    intro a b lo hi hlo hia hib hir
    obtain ⟨A, _⟩ := happ a b lo hi hlo hia hib hir
    exact ⟨A⟩
  · intro angles
    exact DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.exists_d_endComparisonAngle_le_angle H hd hm angles

def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.hornEndGeometryDepth : ℝ :=
  Classical.choose DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.exists_finiteHorn_end_geometry_depth.{u}

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.hornEndGeometryDepth_pos : 0 < DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.hornEndGeometryDepth.{u} :=
  (Classical.choose_spec DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.exists_finiteHorn_end_geometry_depth.{u}).1

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.hornEndGeometryDepth_spec
    (W : Type u) [MetricSpace W] [ChartedSpace ThreeSpace W]
    [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g)
    (hdepth : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.hornEndGeometryDepth.{u} ≤ H.collarDepth) :
    (∃ d : ℝ, 0 < d ∧ ∀ a b : Geometry.EndRay H.endpoint,
      ∀ lo hi : Fin 2 → ℝ, (∀ k, 0 < lo k) →
      hi 0 ≤ a.length → hi 1 ≤ b.length → (∀ k, hi k ≤ d) →
      Nonempty (DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.RayApproximation H a b lo hi)) ∧
    Nonempty (DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndAngles H) ∧
    ∀ angles : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndAngles H, ∃ d : ℝ, 0 < d ∧ ∀ a b : Geometry.EndRay H.endpoint,
      ∀ s t : ℝ, s ∈ Ioc 0 (min a.length d) → t ∈ Ioc 0 (min b.length d) →
        DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.endComparisonAngle a b s t ≤ angles.angle a b :=
  (Classical.choose_spec DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.exists_finiteHorn_end_geometry_depth.{u}).2 W g H hdepth

noncomputable def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.hornDepthThreshold : ℝ := max DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.hornEndGeometryDepth.{u} 1

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.hornEndGeometryDepth_le_hornDepthThreshold :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.hornEndGeometryDepth.{u} ≤ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.hornDepthThreshold.{u} := le_max_left _ _

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.hornDepthThreshold_pos : 0 < DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.hornDepthThreshold.{u} :=
  zero_lt_one.trans_le (le_max_right _ _)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
