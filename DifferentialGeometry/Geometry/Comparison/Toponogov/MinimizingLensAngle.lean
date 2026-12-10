module

public import DifferentialGeometry.Geometry.Comparison.Toponogov.CompleteTriangleEquality
public import DifferentialGeometry.Geometry.Curvature.Nonnegative
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.BasisPoints
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Geometry.Comparison.Toponogov.ComparisonAngle
public import DifferentialGeometry.Geometry.Comparison.Toponogov.CompleteShortening

public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem comparisonAngle_le_of_equal_radius_minimizing_lenses
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (hcomplete : RiemannianMetricComplete g)
    (hsec : HasNonnegativeSectionalCurvature g) (y p z q w : M) {r : ℝ}
    (hr : 0 < r) (hrp : r < Neck.metricDistance g y p) (hrz : r < Neck.metricDistance g y z)
    (hq : Neck.metricDistance g y q = r) (hw : Neck.metricDistance g y w = r)
    (hqp : Neck.metricDistance g q p = Neck.metricDistance g y p - r)
    (hwz : Neck.metricDistance g w z = Neck.metricDistance g y z - r) :
    comparisonAngle (Neck.metricDistance g y p) (Neck.metricDistance g y z) (Neck.metricDistance g p z) ≤
      comparisonAngle r r (Neck.metricDistance g q w) := by
  let : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ThreeSpace (fun x : M => TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  have hd (a b : M) : (riemannianEDist DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel a b).toReal = Neck.metricDistance g a b := by
    rw [Neck.metricDistance, riemannianEDistOf_eq_riemannianEDist g hEnorm]
  obtain ⟨u, hu, huq⟩ := exists_unit_intrinsic_vector_of_pos_distance g hEnorm y q
    (by rw [hd, hq]; exact hr)
  rw [hd, hq] at huq
  obtain ⟨v, hv, hvw⟩ := exists_unit_intrinsic_vector_of_pos_distance g hEnorm y w
    (by rw [hd, hw]; exact hr)
  rw [hd, hw] at hvw
  have hup : Intrinsic.Geodesic.intrinsicGeodesic g hEnorm y u (Neck.metricDistance g y p) = p := by
    have hh := intrinsicGeodesic_continues_of_distance_add g hEnorm y p u hu hr
      (sub_pos.mpr hrp) (by
        rw [add_sub_cancel, ← hd, ENNReal.ofReal_toReal (riemannianEDist_ne_top (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) y p)])
      (by
        rw [huq, ← hqp, ← hd, ENNReal.ofReal_toReal (riemannianEDist_ne_top (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) q p)])
    simpa only [add_sub_cancel] using hh
  have hvz : Intrinsic.Geodesic.intrinsicGeodesic g hEnorm y v (Neck.metricDistance g y z) = z := by
    have hh := intrinsicGeodesic_continues_of_distance_add g hEnorm y z v hv hr
      (sub_pos.mpr hrz) (by
        rw [add_sub_cancel, ← hd, ENNReal.ofReal_toReal (riemannianEDist_ne_top (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) y z)])
      (by
        rw [hvw, ← hwz, ← hd, ENNReal.ofReal_toReal (riemannianEDist_ne_top (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) w z)])
    simpa only [add_sub_cancel] using hh
  have hh := complete_comparisonAngle_shortening g hEnorm hsec y u v
    r (Neck.metricDistance g y p) r (Neck.metricDistance g y z) hr hrp.le hr hrz.le hu hv
    (by rw [hup, hd]) (by rw [hvz, hd])
  simpa only [hup, hvz, huq, hvw, hd] using hh

end DifferentialGeometry.Geometry.Comparison.Toponogov
