module

public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn
public import DifferentialGeometry.Geometry.Comparison.Ends.Collar
public import DifferentialGeometry.Geometry.Geodesic.Minimizing.MetricSegmentRegularity

public section

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry.Geometry.Geodesic.Minimizing

namespace DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]

theorem endRay_smooth_geodesic
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : FiniteHorn g) :
    ∃ d : ℝ, 0 < d ∧ ∀ a : EndRay H.endpoint,
      ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ a.point (Ioo 0 (min a.length d)) ∧
      Geodesic.Equation.IsGeodesicOn g a.point (Ioo 0 (min a.length d)) := by
  have hmetric : ∀ x y : W, edist x y = riemannianEDistOf g x y := fun x y =>
    (edist_dist x y).trans (edist_eq_ofReal_dist g H x y).symm
  refine ⟨1, zero_lt_one, ?_⟩
  intro a
  have hpoint (t : ℝ) (ht : t ∈ Ioo 0 (min a.length 1)) :
      ContMDiffAt 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ a.point t ∧
      Geodesic.Equation.HasGeodesicEquationAt g a.point t := by
    have htlength : t < a.length := ht.2.trans_le (min_le_left _ _)
    let R : ℝ := min t (min (a.length - t) 1) / 2
    have hmin : 0 < min t (min (a.length - t) 1) :=
      lt_min ht.1 (lt_min (sub_pos.mpr htlength) zero_lt_one)
    have hR : 0 < R := half_pos hmin
    have hRt : R < t := (half_lt_self hmin).trans_le (min_le_left _ _)
    have hRl : R < a.length - t := (half_lt_self hmin).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
    have hparam (s : ℝ) (hs : s ∈ Icc (-R) R) : t + s ∈ Ioc 0 a.length :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hdist : ∀ s ∈ Icc (-R) R, ∀ v ∈ Icc (-R) R,
        dist (a.point (t + s)) (a.point (t + v)) = |s - v| := by
      intro s hs v hv
      rw [a.minimizing (t + s) (hparam s hs) (t + v) (hparam v hv)]
      congr 1
      ring
    exact (contMDiffAt_and_geodesicEquationAt_of_metric_segment g hmetric a.point t hR hdist).imp
      id And.left
  exact ⟨fun t ht => (hpoint t ht).1.contMDiffWithinAt, fun t ht => (hpoint t ht).2⟩

end DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn
