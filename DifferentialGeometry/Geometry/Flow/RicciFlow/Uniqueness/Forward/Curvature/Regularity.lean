module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.IteratedCovariantDerivativeFields
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Algebra.TensorLifts
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Measure.DensityRegularity
public import Mathlib.Topology.Compactness.SigmaCompact
public import DifferentialGeometry.Geometry.Coordinates.NablaComponents.Regularity

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle _root_.Manifold Set
open scoped _root_.Manifold _root_.Topology ContDiff BigOperators

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Coordinates.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M]
variable [CompactSpace M] [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem nablaKRmChartJoint
    (g : Real → SmoothRiemannianMetric I M) {J : Set Real}
    (x₀ : M)
    (hgram : ∀ i j : Fin (Module.finrank Real E),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (k : ℕ) (K : Fin (4 + k) → Fin (Module.finrank Real E))
    {t : Real} (ht : t ∈ J) :
    ContMDiffWithinAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M =>
        DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I)
          (solutionOfMetric (I := I)
             g) p.1 k p.2
          (fun a : Fin (4 + k) =>
            chartBasisVecFiber (I := I) x₀ (K a) p.2))
      (J ×ˢ (Set.univ : Set M)) (t, x₀) := by
  classical
  let S := solutionOfMetric (I := I) g
  have hbase : ∀ (K : Fin 4 → Fin (Module.finrank Real E)) {t : Real}, t ∈ J →
      ContMDiffWithinAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M =>
          CovariantDerivative.riemannCurvature04At (I := I) (g p.1)
            (metricCov (I := I) (g p.1)) (metricCov_smooth (I := I) (g p.1)) p.2
            (fun a : Fin 4 => chartBasisVecFiber (I := I) x₀ (K a) p.2))
        (J ×ˢ (Set.univ : Set M)) (t, x₀) := by
    intro K t ht
    exact DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.riemann04_chart_jointContMDiffOn (I := I) g g x₀ hgram hgram K ht
  have hmain : ∀ (k : ℕ) (K : Fin (4 + k) → Fin (Module.finrank Real E)) {t : Real},
      t ∈ J → ContMDiffWithinAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M =>
          DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S p.1 k p.2
            (fun a : Fin (4 + k) => chartBasisVecFiber (I := I) x₀ (K a) p.2))
        (J ×ˢ (Set.univ : Set M)) (t, x₀) := by
    intro k
    induction k with
    | zero =>
        intro K t ht
        refine (hbase K ht).congr ?_ ?_
        · intro p hp
          simp only [DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_zero, S, solutionOfMetric, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04,
            metricRm04]
          rfl
        · simp only [DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_zero, S, solutionOfMetric, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04,
            metricRm04]
          rfl
    | succ k ih =>
        intro K t ht
        have hstep :=
          DifferentialGeometry.Geometry.Coordinates.contMDiffWithinAt_metricNabla_chartComponents
            (I := I) g (fun r => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S r k) x₀ hgram
            (fun L t ht => ih L ht) K ht
        refine hstep.congr ?_ ?_
        · intro p hp
          simp only [DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_succ, metricNabla0S, S, solutionOfMetric,
            DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, metricCov]
          rfl
        · simp only [DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_succ, metricNabla0S, S, solutionOfMetric,
            DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, metricCov]
          rfl
  exact hmain k K ht

end DifferentialGeometry.RicciFlow
