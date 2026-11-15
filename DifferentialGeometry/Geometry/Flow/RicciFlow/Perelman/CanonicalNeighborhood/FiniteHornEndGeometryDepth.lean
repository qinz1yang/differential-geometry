module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ConeConvergence
public import DifferentialGeometry.Geometry.Comparison.Ends.Shortcut

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Set Manifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Neck.FiniteHorn

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem _root_.DifferentialGeometry.Geometry.Neck.exists_finiteHorn_end_geometry_depth :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (W : Type u) [MetricSpace W] [ChartedSpace ThreeSpace W]
      [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W] [SigmaCompactSpace W], ∀ (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) (H : Geometry.Neck.FiniteHorn g),
      H₀ ≤ H.collarDepth →
      (∃ d : ℝ, 0 < d ∧ ∀ a b : Geometry.EndRay H.endpoint,
        ∀ lo hi : Fin 2 → ℝ, (∀ k, 0 < lo k) →
        hi 0 ≤ a.length → hi 1 ≤ b.length → (∀ k, hi k ≤ d) →
        Nonempty (Geometry.Neck.FiniteHorn.RayApproximation H a b lo hi)) ∧
      Nonempty (Geometry.Neck.FiniteHorn.EndAngles H) ∧
      ∀ angles : Geometry.Neck.FiniteHorn.EndAngles H, ∃ d : ℝ, 0 < d ∧ ∀ a b : Geometry.EndRay H.endpoint,
        ∀ s t : ℝ, s ∈ Ioc 0 (min a.length d) → t ∈ Ioc 0 (min b.length d) →
          Geometry.Neck.endComparisonAngle a b s t ≤ angles.angle a b := by
  obtain ⟨H₀, hH₀, hsave⟩ := DifferentialGeometry.Geometry.Comparison.exists_no_endpoint_shortcut_depth_uniform_in_manifold.{u}
  refine ⟨H₀, hH₀, ?_⟩
  intro W _ _ _ _ g H hdepth
  have hno := hsave W g H hdepth
  obtain ⟨d, hd, hm⟩ := finiteHorn_end_angle_monotone_of_endRay_dist_lt_sum g H hno
  refine ⟨?_, finite_horn_end_angle_of_monotone H d hd hm, ?_⟩
  · obtain ⟨r, hr, happ⟩ := Geometry.Neck.FiniteHorn.finiteHorn_ray_approximation_in_subend_of_endRay_dist_lt_sum g H hno 0
    refine ⟨r, hr, ?_⟩
    intro a b lo hi hlo hia hib hir
    obtain ⟨A, _⟩ := happ a b lo hi hlo hia hib hir
    exact ⟨A⟩
  · intro angles
    exact Geometry.Neck.FiniteHorn.exists_d_endComparisonAngle_le_angle H hd hm angles

def _root_.DifferentialGeometry.Geometry.Neck.hornEndGeometryDepth : ℝ :=
  Classical.choose exists_finiteHorn_end_geometry_depth.{u}

theorem _root_.DifferentialGeometry.Geometry.Neck.hornEndGeometryDepth_pos : 0 < hornEndGeometryDepth.{u} :=
  (Classical.choose_spec exists_finiteHorn_end_geometry_depth.{u}).1

theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.hornEndGeometryDepth_spec
    (W : Type u) [MetricSpace W] [ChartedSpace ThreeSpace W]
    [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) (H : Geometry.Neck.FiniteHorn g)
    (hdepth : hornEndGeometryDepth.{u} ≤ H.collarDepth) :
    (∃ d : ℝ, 0 < d ∧ ∀ a b : Geometry.EndRay H.endpoint,
      ∀ lo hi : Fin 2 → ℝ, (∀ k, 0 < lo k) →
      hi 0 ≤ a.length → hi 1 ≤ b.length → (∀ k, hi k ≤ d) →
      Nonempty (Geometry.Neck.FiniteHorn.RayApproximation H a b lo hi)) ∧
    Nonempty (Geometry.Neck.FiniteHorn.EndAngles H) ∧
    ∀ angles : Geometry.Neck.FiniteHorn.EndAngles H, ∃ d : ℝ, 0 < d ∧ ∀ a b : Geometry.EndRay H.endpoint,
      ∀ s t : ℝ, s ∈ Ioc 0 (min a.length d) → t ∈ Ioc 0 (min b.length d) →
        Geometry.Neck.endComparisonAngle a b s t ≤ angles.angle a b :=
  (Classical.choose_spec exists_finiteHorn_end_geometry_depth.{u}).2 W g H hdepth

noncomputable def _root_.DifferentialGeometry.Geometry.Neck.hornDepthThreshold : ℝ := max hornEndGeometryDepth.{u} 1

theorem _root_.DifferentialGeometry.Geometry.Neck.hornEndGeometryDepth_le_hornDepthThreshold :
    hornEndGeometryDepth.{u} ≤ hornDepthThreshold.{u} := le_max_left _ _

theorem _root_.DifferentialGeometry.Geometry.Neck.one_le_hornDepthThreshold : (1 : ℝ) ≤ hornDepthThreshold.{u} := le_max_right _ _

theorem _root_.DifferentialGeometry.Geometry.Neck.hornDepthThreshold_pos : 0 < hornDepthThreshold.{u} :=
  zero_lt_one.trans_le one_le_hornDepthThreshold.{u}

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
