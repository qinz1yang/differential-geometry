import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Regularity
import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.ChartCurvatureSmoothness
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ParametricComponents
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
variable (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (hJ : UniqueDiffOn ℝ J)
  (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j)
      (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))

include hJ hgram in
theorem riemannChartComponents_contMDiffOn (x₀ : M) (idx : Fin 4 → Fin (Module.finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => metricRm04 (g p.1) p.2
        (fun q => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ (idx q) p.2))
      (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
  exact (DifferentialGeometry.Geometry.Metric.contDiffOn_riemannCovDerivNorm g J hJ hgram 0).2.1 x₀ idx

include hJ hgram in
theorem riemannComponents_contMDiffOn (x₀ : M) (idx : Fin 4 → CoordinateIdx (𝕜 := ℝ) E) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => frameComp0S (metricRm04 (g p.1))
        (coordinateFrameAt (I := I) x₀) p.2 idx)
      (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
  exact (DifferentialGeometry.Geometry.Metric.contDiffOn_riemannCovDerivNorm g J hJ hgram 0).1 x₀ idx

include hJ hgram in
theorem covariantRiemannComponents_contMDiffOn (x₀ : M) (a : ℕ)
    (n : Fin (4 + a) → CoordinateIdx (𝕜 := ℝ) E) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => iterCov (g p.1) 4 (metricRm04 (g p.1)) a p.2
        (frameTuple (coordinateFrameAt (I := I) x₀) p.2 n))
      (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
  exact (DifferentialGeometry.Geometry.Metric.contDiffOn_riemannCovDerivNorm g J hJ hgram a).2.2.1 x₀ n

include hJ hgram in
theorem covariantRiemannNormSq_contMDiffOn (a : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => normSq0S (g p.1) p.2 (4 + a)
        (iterCov (g p.1) 4 (metricRm04 (g p.1)) a p.2)) (J ×ˢ (univ : Set M)) := by
  exact (DifferentialGeometry.Geometry.Metric.contDiffOn_riemannCovDerivNorm g J hJ hgram a).2.2.2

end DifferentialGeometry.RicciFlow
