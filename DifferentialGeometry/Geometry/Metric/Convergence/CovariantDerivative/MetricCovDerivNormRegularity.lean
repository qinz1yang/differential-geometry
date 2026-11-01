import Mathlib
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ParametricComponents
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity
import DifferentialGeometry.Geometry.Metric.Family.ConnectionRegularity
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.JointRegularity

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [CompleteSpace E] [T2Space M] [I.Boundaryless]
variable (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ)
  (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j)
      (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))

omit [CompleteSpace E] [T2Space M] [I.Boundaryless] in
include hgram in
theorem metricFrameComponents_contMDiffOn (x₀ : M)
    (idx : Fin 2 → CoordinateIdx (𝕜 := ℝ) E) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => frameComp0S (metricTensorField (g p.1))
        (coordinateFrameAt (I := I) x₀) p.2 idx)
      (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
  exact DifferentialGeometry.Geometry.Metric.contDiffOn_metricFrameComponents g J hgram x₀ idx

include hgram in
theorem referenceCovariantMetricComponents_contMDiffOn (gRef : SmoothRiemannianMetric I M)
    (x₀ : M) (a : ℕ) (n : Fin (2 + a) → CoordinateIdx (𝕜 := ℝ) E) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => iterCov gRef 2 (metricTensorField (g p.1)) a p.2
        (frameTuple (coordinateFrameAt (I := I) x₀) p.2 n))
      (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
  exact (DifferentialGeometry.Geometry.Metric.contDiffOn_metricCovDerivNorm g gRef J hgram a).2.1 x₀ n

include hgram in
theorem referenceCovariantMetricNormSq_contMDiffOn (gRef : SmoothRiemannianMetric I M) (a : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => normSq0S gRef p.2 (2 + a)
        (iterCov gRef 2 (metricTensorField (g p.1)) a p.2)) (J ×ˢ (univ : Set M)) := by
  exact (DifferentialGeometry.Geometry.Metric.contDiffOn_metricCovDerivNorm g gRef J hgram a).2.2.1

include hgram in
theorem metricCovDerivNorm_joint_continuousOn (gRef : SmoothRiemannianMetric I M) (a : ℕ) :
    ContinuousOn (fun p : ℝ × M => metricCovDerivNorm a (g p.1) gRef p.2)
      (J ×ˢ (univ : Set M)) := by
  exact (DifferentialGeometry.Geometry.Metric.contDiffOn_metricCovDerivNorm g gRef J hgram a).2.2.2

end DifferentialGeometry.RicciFlow
