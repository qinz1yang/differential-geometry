import Mathlib
import DifferentialGeometry.Analysis.Calculus.AnalyticTransfer
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.CoefficientPullback
import DifferentialGeometry.Analysis.Integration.L2.Basic
import DifferentialGeometry.Analysis.Sobolev.Chart.BanachCompleteness.BanachManifold
import DifferentialGeometry.Analysis.Sobolev.Chart.CrossChartBounds.CrossChartBound
import DifferentialGeometry.Analysis.Sobolev.Chart.CrossChartBounds.CrossChartIdentity
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Morrey.Basic
import DifferentialGeometry.Analysis.Sobolev.HebeyBlock.FiberNorm.FiberNormRiemannianBridge
import DifferentialGeometry.Analysis.Sobolev.Tensor.Chart.Components
import DifferentialGeometry.Analysis.Sobolev.Tensor.PartitionOfUnity.WeightedNorm
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.ContractionLeibnizGrid
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.Covariant
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.OrderZero
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.Scalar
import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent.ComponentL2Bound
import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChristoffelCorrection.ChristoffelBound
import DifferentialGeometry.Analysis.Spectral.Tensor.Rellich.Resolvent
import DifferentialGeometry.Geometry.Bundle.ContinuousLinearMapSection.Basic
import DifferentialGeometry.External.DeGiorgi.SobolevPoincare
import DifferentialGeometry.Geometry.Connection.Realization.Basic
import DifferentialGeometry.Geometry.Connection.Realization.TensorNabla
import DifferentialGeometry.Geometry.Connection.RicciIdentity.MixedComponents
import DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.Formula
import DifferentialGeometry.Geometry.Connection.TensorNabla.Regularity.TensorRS
import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.ConnectionDifference
import DifferentialGeometry.Geometry.Coordinates.NablaComponents.TensorRS.RankOneTwo
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Defs
import DifferentialGeometry.Geometry.Curvature.Riemann.Ricci
import DifferentialGeometry.Geometry.Metric.Comparison.BallMonotonicity
import DifferentialGeometry.Geometry.Metric.PointwiseInner.SlotPermutation
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Inner
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Calculus.CovariantDerivative
import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.RiemannianBundle
import DifferentialGeometry.Geometry.Operator.Family.Basic
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization
import DifferentialGeometry.Geometry.Operator.Hessian.TraceFormula
import DifferentialGeometry.Analysis.Multilinear.Curry.Basic
import DifferentialGeometry.Analysis.Multilinear.Smoothness.LinearIsometry
import DifferentialGeometry.Geometry.TensorField.Product.Basis
import DifferentialGeometry.Geometry.TensorField.PositiveSemidefinite

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq
  riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

private local instance tensorRSRiemannianNormedAddCommGroup_local
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M ↦ TensorRSSpace r s I b)] (b : M) :
    NormedAddCommGroup (TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
omit [CompleteSpace E] in
lemma riemannianFiberNormSq_eq_bundle_norm_sq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M) (z : TensorRSSpace r s I x) :
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r s
    riemannianFiberNormSq (I := I) (M := M) g r s x z = ‖z‖ ^ 2 := by
  let : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r s
  have h_inner :
      (DifferentialGeometry.Tensor.TensorRSRiemannianBundle.tensorRSRiemannianInnerCLM
          (I := I) (M := M) g r s x z z : ℝ) =
        riemannianFiberNormSq (I := I) (M := M) g r s x z := by
    rw [DifferentialGeometry.Tensor.TensorRSRiemannianBundle.tensorRSRiemannianInnerCLM_apply]
    exact (riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x z).symm
  have hself : (inner ℝ z z : ℝ) =
      riemannianFiberNormSq (I := I) (M := M) g r s x z := by
    rw [← h_inner]; rfl
  rw [← hself, real_inner_self_eq_norm_sq]

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
theorem riemannianFiberNormSq_clm_apply_le_of_sqrt_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (φ : TensorRSSpace 0 r I x →L[ℝ] TensorRSSpace 0 s I x) (μ : ℝ) (hμ : 0 ≤ μ)
    (hbound : ∀ v : TensorRSSpace 0 r I x,
      Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g 0 s x (φ v)) ≤
        μ * Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g 0 r x v)) :
    ∀ v : TensorRSSpace 0 r I x,
      riemannianFiberNormSq (I := I) (M := M) g 0 s x (φ v) ≤
        μ ^ 2 * riemannianFiberNormSq (I := I) (M := M) g 0 r x v := by
  let instSource : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 r I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g 0 r
  let instTarget : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 s I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g 0 s
  intro v
  have hsrc_nn : 0 ≤ riemannianFiberNormSq (I := I) (M := M) g 0 r x v :=
    riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 r x v
  have htgt_nn : 0 ≤ riemannianFiberNormSq (I := I) (M := M) g 0 s x (φ v) :=
    riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 s x (φ v)
  have hb := hbound v
  have hrhs_nn : 0 ≤ μ * Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g 0 r x v) :=
    mul_nonneg hμ (Real.sqrt_nonneg _)
  have hsq :
      (Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g 0 s x (φ v))) ^ 2 ≤
        (μ * Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g 0 r x v)) ^ 2 := by
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2
  rw [Real.sq_sqrt htgt_nn] at hsq
  rw [mul_pow, Real.sq_sqrt hsrc_nn] at hsq
  exact hsq

end Spectral
end Analysis
end DifferentialGeometry

end
