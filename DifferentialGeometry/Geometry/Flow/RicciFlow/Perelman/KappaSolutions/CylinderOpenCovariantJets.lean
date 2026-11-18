module

public import DifferentialGeometry.Geometry.Curvature.Naturality.OpenSubtype
public import DifferentialGeometry.Geometry.Metric.Cylinder.ShrinkingCylinderConnection
public import DifferentialGeometry.Geometry.Metric.Cylinder.ShrinkingCylinderOpenCovariantJets
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle _root_.Manifold
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Metric.Cylinder
open scoped _root_.Manifold ContDiff

abbrev CylinderOpenCovariantJets.CylinderModel := EuclideanSpace ℝ (Fin 2) × ℝ

theorem shrinkingCylinder_open_tensor02CovDerivNormWith_eq
    (s t : ℝ) (hs : s < 1) (ht : t < 1)
    (U : TopologicalSpace.Opens SpatialNeckCylinder)
    (A : Tensor0SField (I := SpatialNeckCylinderModel) (M := U) (n := ∞) 2) (a : ℕ)
    (gNorm : SmoothRiemannianMetric SpatialNeckCylinderModel U) (x : U) :
    tensor02CovDerivNormWith a A ((Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric s hs).restrictOpen U) gNorm x =
      tensor02CovDerivNormWith a A ((Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric t ht).restrictOpen U) gNorm x := by
  rw [tensor02CovDerivNormWith, tensor02CovDerivNormWith,
    scalarOneShrinkingCylinderMetric_open_tensor02CovDeriv_eq s t hs ht U]

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
