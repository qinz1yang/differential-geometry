module

public import DifferentialGeometry.Geometry.Neck.CylinderReferenceModel

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry.Neck

theorem CylinderReference.metric_eq_cylinderReferenceMetric (C : CylinderReference) {s : ℝ}
    (hs : s ≤ 0) : C.metric s = cylinderReferenceMetric s := by
  apply SmoothRiemannianMetric.ext_inner
  intro y v w
  rw [C.inner_eq s hs, cylinderReferenceMetric_inner s hs]

end DifferentialGeometry.Geometry.Neck
