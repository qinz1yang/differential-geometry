import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.OperatorField.Composition
import DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.NirenbergInterior.EffectiveSourceRegularity
import DifferentialGeometry.Analysis.Estimates.GeometricTail
import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Convolution.LinearChangeOfVariables
import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation.ConnectionDifference
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Regularity.PointwiseDerivative
import DifferentialGeometry.Analysis.Sobolev.Solutions.SobolevToCinftyRep
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.Coefficient.L2JetBound
import DifferentialGeometry.Analysis.Spectral.Intrinsic.ConnectionLaplacianMaximalRegularity
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.CenteredDecomposition
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Composition.PartialDiffeomorph
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Existence
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.BoundedGeometry
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Cage
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Composition
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.HatBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Framed
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.EndpointInverse
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLowerBound
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Polar
import DifferentialGeometry.Geometry.Comparison.Volume.Intrinsic.Ratio
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Coordinates.RadialPairing
import DifferentialGeometry.Geometry.Curvature.DimensionTwo.RicciScalar
import DifferentialGeometry.Geometry.Metric.Family.Continuity
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import DifferentialGeometry.Geometry.Metric.Family.Regularity.Gradient
import DifferentialGeometry.Geometry.Metric.Family.Uhlenbeck
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Inequality
import DifferentialGeometry.Geometry.Operator.Laplacian.Rough
import DifferentialGeometry.Geometry.Operator.OrthonormalTrace
import DifferentialGeometry.Geometry.Thurston.EquivariantRoundMetricA4
import DifferentialGeometry.Topology.LocallyLipschitzOperations
import DifferentialGeometry.Topology.Manifold.CountableAtlas
import DifferentialGeometry.Topology.Manifold.Paths
import DifferentialGeometry.Topology.Manifold.ProductOrientation
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.DeTurck (lieDerivMetric lieDerivMetric_smul_vectorField)
open DifferentialGeometry.RicciFlow.Pullback
  (cartan_formula_for_lie_deriv_metric deTurck_evalForm_chain_hasDerivWithinAt)
open DifferentialGeometry.Tensor0SBundle
open Bundle Filter Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {T : ℝ} {hT : 0 < T}

omit [CompactSpace M] in
theorem lieDerivMetric_gradFun_eq_two_hessFun
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (x : M) (v w : TangentSpace I x) :
    lieDerivMetric (I := I) g
        (⟨fun y => gradFun (I := I) g f y,
          gradFun_contMDiff_total_section (I := I) g f.contMDiff⟩ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x v w =
      2 * hessFun (I := I) g f x v w := by
  let W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun y => gradFun (I := I) g f y, gradFun_contMDiff_total_section (I := I) g f.contMDiff⟩
  change lieDerivMetric (I := I) g W x v w = _
  rw [cartan_formula_for_lie_deriv_metric]
  change g.inner x
      ((LeviCivita (I := I) g) (fun y => gradFun (I := I) g f y) x v) w +
    g.inner x v
      ((LeviCivita (I := I) g) (fun y => gradFun (I := I) g f y) x w) = _
  rw [← hessFun_eq_cov_grad (I := I) g f.contMDiff x v w, g.symm x v,
    ← hessFun_eq_cov_grad (I := I) g f.contMDiff x w v,
    hessFun_symm_of_boundaryless (I := I) g f.contMDiff x w v]
  ring

def tracelessHessAt [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) : Tensor0SSpace (E := E) (H := H) (I := I) (M := M) 2 x :=
  hessTensorAt g f x - (ΔG g f x / 2) • metricTensor0S g x

omit [T2Space M] [CompactSpace M] in
theorem tracelessHessAt_vec2 [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) (v w : TangentSpace I x) :
    tracelessHessAt g f x (vec2 v w) = hessFun g f x v w - ΔG g f x / 2 * g.inner x v w := by
  simp only [tracelessHessAt, sub_apply,
    smul_apply, hessTensorAt_apply, metricTensor0S_apply, smul_eq_mul]
  rfl

end DifferentialGeometry.Geometry
