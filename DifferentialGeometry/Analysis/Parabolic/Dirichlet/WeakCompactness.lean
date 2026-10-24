import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib
import DifferentialGeometry.Analysis.Calculus.AnalyticTransfer
import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletH1Compl
import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletSeparability
import DifferentialGeometry.Analysis.InnerProductSpace.WeakCompactness
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.CoefficientPullback
import DifferentialGeometry.Analysis.Integration.L2.Basic
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.L2
import DifferentialGeometry.Analysis.Sobolev.Chart.BanachCompleteness.BanachManifold
import DifferentialGeometry.Analysis.Sobolev.Chart.CrossChartBounds.CrossChartBound
import DifferentialGeometry.Analysis.Sobolev.Chart.CrossChartBounds.CrossChartIdentity
import DifferentialGeometry.Analysis.Sobolev.WithBoundary.Chart.Banach
import DifferentialGeometry.Analysis.Sobolev.WithBoundary.Embedding.EvenReflectionExtension
import DifferentialGeometry.Analysis.Sobolev.WithBoundary.Embedding.IteratedTower
import DifferentialGeometry.Analysis.Sobolev.WithBoundary.Euclidean.Morrey
import DifferentialGeometry.Geometry.Bundle.Hom
import DifferentialGeometry.External.DeGiorgi.SobolevPoincare
import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace
import DifferentialGeometry.Geometry.Connection.Realization.Basic
import DifferentialGeometry.Geometry.Connection.RicciIdentity.MixedComponents
import DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.Formula
import DifferentialGeometry.Geometry.Connection.TensorNabla.Regularity.TensorRS
import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.ConnectionDifference
import DifferentialGeometry.Geometry.Coordinates.NablaComponents.TensorRS.RankOneTwo
import DifferentialGeometry.Geometry.Curvature.Riemann.Ricci
import DifferentialGeometry.Geometry.Metric.Comparison.BallMonotonicity
import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetricField
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Calculus.CovariantDerivative
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization
import DifferentialGeometry.Analysis.Multilinear.Curry.Basic
import DifferentialGeometry.Analysis.Multilinear.Smoothness.LinearIsometry
import DifferentialGeometry.Geometry.TensorField.Product.Basis
import DifferentialGeometry.Geometry.TensorField.PositiveSemidefinite

noncomputable section

open Bundle Filter Manifold MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal
  RealInnerProductSpace Topology

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

private abbrev I_half (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

theorem exists_weakly_convergent_subsequence_timeL2
    (q : SmoothRiemannianMetric (I_half n) M) {T C : ℝ}
    (U : ℕ → timeL2 (H1ComplDirichlet q) T)
    (hU : ∀ m, ‖U m‖ ≤ C) :
    ∃ φ : ℕ → ℕ, ∃ u : timeL2 (H1ComplDirichlet q) T,
      StrictMono φ ∧
        ∀ z, Tendsto (fun m => inner ℝ (U (φ m)) z) atTop
          (𝓝 (inner ℝ u z)) := by
  let _ : SecondCountableTopology (H1ComplDirichlet q) :=
    UniformSpace.secondCountable_of_separable _
  let _ : IsSeparable (timeMeasure T) := inferInstance
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact ((2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : SecondCountableTopology (timeL2 (H1ComplDirichlet q) T) :=
    Lp.SecondCountableTopology
  let _ : TopologicalSpace.SeparableSpace
      (timeL2 (H1ComplDirichlet q) T) :=
    TopologicalSpace.SecondCountableTopology.to_separableSpace
  exact DifferentialGeometry.Analysis.InnerProductSpace.exists_weakly_convergent_subsequence_of_norm_bounded
    U hU

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

end
