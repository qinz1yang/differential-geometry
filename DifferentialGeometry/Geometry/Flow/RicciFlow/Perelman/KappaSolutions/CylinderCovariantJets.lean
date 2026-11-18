module

public import DifferentialGeometry.Geometry.Metric.Cylinder.ShrinkingCylinderConnection
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle _root_.Manifold
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Metric.Cylinder
open scoped _root_.Manifold ContDiff

theorem shrinkingCylinder_metricCovDerivStep_eq
    (s t : ℝ) (hs : s < 1) (ht : t < 1) (a : ℕ)
    (A : Tensor0SField (I := SpatialNeckCylinderModel)
      (M := SpatialNeckCylinder) (n := ∞) (a + 2)) :
    metricCovDerivStep (Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric s hs) a A =
      metricCovDerivStep (Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric t ht) a A := by
  apply ContMDiffSection.ext
  intro x
  rw [metricCovDerivStep_apply, metricCovDerivStep_apply]
  unfold totalNabla0SFun
  rw [shrinkingCylinder_connectionEndomorphism_eq s t hs ht]

theorem shrinkingCylinder_tensor02CovDeriv_eq
    (s t : ℝ) (hs : s < 1) (ht : t < 1)
    (A : Tensor0SField (I := SpatialNeckCylinderModel)
      (M := SpatialNeckCylinder) (n := ∞) 2) (a : ℕ) :
    tensor02CovDeriv A (Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric s hs) a =
      tensor02CovDeriv A (Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric t ht) a := by
  have hstep :
      (fun (b : ℕ) (B : Tensor0SField (I := SpatialNeckCylinderModel)
        (M := SpatialNeckCylinder) (n := ∞) (b + 2)) =>
          metricCovDerivStep (Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric s hs) b B) =
      (fun (b : ℕ) (B : Tensor0SField (I := SpatialNeckCylinderModel)
        (M := SpatialNeckCylinder) (n := ∞) (b + 2)) =>
          metricCovDerivStep (Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric t ht) b B) := by
    funext b B
    exact shrinkingCylinder_metricCovDerivStep_eq s t hs ht b B
  unfold tensor02CovDeriv
  rw [hstep]

theorem shrinkingCylinder_tensor02CovDerivNormWith_eq
    (s t : ℝ) (hs : s < 1) (ht : t < 1)
    (A : Tensor0SField (I := SpatialNeckCylinderModel)
      (M := SpatialNeckCylinder) (n := ∞) 2) (a : ℕ)
    (gNorm : SmoothRiemannianMetric SpatialNeckCylinderModel SpatialNeckCylinder)
    (x : SpatialNeckCylinder) :
    tensor02CovDerivNormWith a A (Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric s hs) gNorm x =
      tensor02CovDerivNormWith a A (Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric t ht) gNorm x := by
  rw [tensor02CovDerivNormWith, tensor02CovDerivNormWith,
    shrinkingCylinder_tensor02CovDeriv_eq s t hs ht]

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
