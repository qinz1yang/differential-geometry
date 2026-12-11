module

public import DifferentialGeometry.Geometry.Neck.RecenteringBounds

public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Neck.StaticCap

namespace DifferentialGeometry.Geometry

theorem roundCylinder_vertical (x : NeckCylinder) (V : TangentSpace NeckCylinderModel x)
    (h1 : V.1 = 0) (h2 : V.2 = 1) : roundCylinderMetric.inner x V V = 1 := by
  rw [Neck.roundCylinderMetric_eq_geometry, DifferentialGeometry.Geometry.Metric.roundCylinderMetric_inner,
    h1, h2]
  have hz : DifferentialGeometry.Geometry.dIncl (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2) x.1
      (0 : TangentSpace (𝓡 2) x.1) = 0 := map_zero _
  simp only [inner_self_eq_norm_sq_to_K, Real.ringHom_apply, mul_one, add_eq_right, mul_eq_zero,
    OfNat.ofNat_ne_zero, ne_eq, not_false_eq_true, pow_eq_zero_iff, norm_eq_zero, false_or]
  exact hz

end DifferentialGeometry.Geometry
