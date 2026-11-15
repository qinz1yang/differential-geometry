module

public import DifferentialGeometry.Geometry.Geodesic.Minimizing.MetricSegmentRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornRadialNeighborhood
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.BasisPoints

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.Geometry.Neck.FiniteHorn

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
section Local
variable {W : Type u} [TopologicalSpace W] [T2Space W] [ChartedSpace ThreeSpace W]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]
end Local

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]

theorem finiteHorn_endRay_smooth_geodesic
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) (H : Geometry.Neck.FiniteHorn g) :
    ∃ d : ℝ, 0 < d ∧ ∀ a : Geometry.EndRay H.endpoint,
      ContMDiffOn 𝓘(ℝ, ℝ) Topology.Manifold.ThreeSpaceModel ∞ a.point (Ioo 0 (min a.length d)) ∧
      Geodesic.IsGeodesicOn g a.point (Ioo 0 (min a.length d)) := by
  have hmetric : ∀ x y : W, edist x y = riemannianEDistOf g x y := fun x y =>
    (edist_dist x y).trans (Geometry.Neck.FiniteHorn.edist_eq_ofReal_dist g H x y).symm
  refine ⟨1, zero_lt_one, ?_⟩
  intro a
  have hpoint (t : ℝ) (ht : t ∈ Ioo 0 (min a.length 1)) :
      ContMDiffAt 𝓘(ℝ, ℝ) Topology.Manifold.ThreeSpaceModel ∞ a.point t ∧
      Geodesic.HasGeodesicEquationAt g a.point t := by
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

end DifferentialGeometry.Geometry.Neck.FiniteHorn
