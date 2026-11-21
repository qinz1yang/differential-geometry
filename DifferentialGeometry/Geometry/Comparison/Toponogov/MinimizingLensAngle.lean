module

public import DifferentialGeometry.Geometry.Comparison.Toponogov.CompleteTriangleEquality
public import DifferentialGeometry.Geometry.Curvature.Nonnegative
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.BasisPoints
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Geometry.Comparison.Toponogov.ComparisonAngle
public import DifferentialGeometry.Geometry.Comparison.Toponogov.CompleteShortening

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem comparisonAngle_le_of_equal_radius_minimizing_lenses
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M) (hcomplete : RiemannianMetricComplete g)
    (hsec : HasNonnegativeSectionalCurvature g) (y p z q w : M) {r : ℝ}
    (hr : 0 < r) (hrp : r < Metric.metricDistance g y p) (hrz : r < Metric.metricDistance g y z)
    (hq : Metric.metricDistance g y q = r) (hw : Metric.metricDistance g y w = r)
    (hqp : Metric.metricDistance g q p = Metric.metricDistance g y p - r)
    (hwz : Metric.metricDistance g w z = Metric.metricDistance g y z - r) :
    comparisonAngle (Metric.metricDistance g y p) (Metric.metricDistance g y z) (Metric.metricDistance g p z) ≤
      comparisonAngle r r (Metric.metricDistance g q w) := by
  let : IsManifold Topology.Manifold.ThreeSpaceModel 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace Topology.Manifold.ThreeSpaceModel M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace Topology.Manifold.ThreeSpaceModel x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ThreeSpace (fun x : M => TangentSpace Topology.Manifold.ThreeSpaceModel x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric Topology.Manifold.ThreeSpaceModel M
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (I := Topology.Manifold.ThreeSpaceModel) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  have hd (a b : M) : (riemannianEDist Topology.Manifold.ThreeSpaceModel a b).toReal = Metric.metricDistance g a b := by
    rw [Metric.metricDistance, riemannianEDistOf_eq_riemannianEDist g hEnorm]
  obtain ⟨u, hu, huq⟩ := exists_unit_intrinsic_vector_of_pos_distance g hEnorm y q
    (by rw [hd, hq]; exact hr)
  rw [hd, hq] at huq
  obtain ⟨v, hv, hvw⟩ := exists_unit_intrinsic_vector_of_pos_distance g hEnorm y w
    (by rw [hd, hw]; exact hr)
  rw [hd, hw] at hvw
  have hup : intrinsicGeodesic g hEnorm y u (Metric.metricDistance g y p) = p := by
    have hh := intrinsicGeodesic_continues_of_distance_add g hEnorm y p u hu hr
      (sub_pos.mpr hrp) (by
        rw [add_sub_cancel, ← hd, ENNReal.ofReal_toReal (riemannianEDist_ne_top (I := Topology.Manifold.ThreeSpaceModel) y p)])
      (by
        rw [huq, ← hqp, ← hd, ENNReal.ofReal_toReal (riemannianEDist_ne_top (I := Topology.Manifold.ThreeSpaceModel) q p)])
    simpa only [add_sub_cancel] using hh
  have hvz : intrinsicGeodesic g hEnorm y v (Metric.metricDistance g y z) = z := by
    have hh := intrinsicGeodesic_continues_of_distance_add g hEnorm y z v hv hr
      (sub_pos.mpr hrz) (by
        rw [add_sub_cancel, ← hd, ENNReal.ofReal_toReal (riemannianEDist_ne_top (I := Topology.Manifold.ThreeSpaceModel) y z)])
      (by
        rw [hvw, ← hwz, ← hd, ENNReal.ofReal_toReal (riemannianEDist_ne_top (I := Topology.Manifold.ThreeSpaceModel) w z)])
    simpa only [add_sub_cancel] using hh
  have hh := complete_comparisonAngle_shortening g hEnorm hsec y u v
    r (Metric.metricDistance g y p) r (Metric.metricDistance g y z) hr hrp.le hr hrz.le hu hv
    (by rw [hup, hd]) (by rw [hvz, hd])
  simpa only [hup, hvz, huq, hvw, hd] using hh

end DifferentialGeometry.Geometry.Comparison.Toponogov
