module

public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.ManifoldComponents
public import DifferentialGeometry.Geometry.Coordinates.NablaComponents.Regularity
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
public import DifferentialGeometry.Geometry.Operator.CovariantTensor
public import DifferentialGeometry.Geometry.TensorField.Field

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold _root_.Topology ContDiff BigOperators

open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Tensor.Coordinates

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M] [I.Boundaryless]

theorem crossRm1Chart_jointContMDiffWithinAt
    (gL gC gD : Real → SmoothRiemannianMetric I M) {J : Set Real}
    (x₀ : M)
    (hgramL : ∀ i j : Fin (Module.finrank Real E),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => chartGramMatrix (I := I) (gL p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgramC : ∀ i j : Fin (Module.finrank Real E),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => chartGramMatrix (I := I) (gC p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgramD : ∀ i j : Fin (Module.finrank Real E),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => chartGramMatrix (I := I) (gD p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (K : Fin 5 → Fin (Module.finrank Real E))
    {t : Real} (ht : t ∈ J) :
    ContMDiffWithinAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M =>
        metricNabla0S (I := I) (gD p.1)
          (CovariantDerivative.rm04Section (I := I) (gL p.1)
            (metricCov (I := I) (gC p.1))
            (metricCov_smooth (I := I) (gC p.1))) p.2
          (fun a : Fin 5 =>
            chartBasisVecFiber (I := I) x₀ (K a) p.2))
      (J ×ˢ (Set.univ : Set M)) (t, x₀) := by
  apply DifferentialGeometry.Geometry.Coordinates.contMDiffWithinAt_metricNabla_chartComponents
    (I := I) gD
    (fun r => CovariantDerivative.rm04Section (I := I) (gL r)
      (metricCov (I := I) (gC r)) (metricCov_smooth (I := I) (gC r)))
    x₀ hgramD
  · intro L r hr
    simpa only [CovariantDerivative.rm04Section_apply] using
      (riemann04_chart_jointContMDiffOn (I := I) gL gC x₀ hgramL hgramC L hr)
  · exact ht

theorem crossRm2Chart_jointContMDiffWithinAt
    (gL gC gD : Real → SmoothRiemannianMetric I M) {J : Set Real}
    (x₀ : M)
    (hgramL : ∀ i j : Fin (Module.finrank Real E),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => chartGramMatrix (I := I) (gL p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgramC : ∀ i j : Fin (Module.finrank Real E),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => chartGramMatrix (I := I) (gC p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgramD : ∀ i j : Fin (Module.finrank Real E),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M => chartGramMatrix (I := I) (gD p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (K : Fin 6 → Fin (Module.finrank Real E))
    {t : Real} (ht : t ∈ J) :
    ContMDiffWithinAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M =>
        metricNabla0S (I := I) (gD p.1)
          (metricNabla0S (I := I) (gD p.1)
            (CovariantDerivative.rm04Section (I := I) (gL p.1)
              (metricCov (I := I) (gC p.1))
              (metricCov_smooth (I := I) (gC p.1)))) p.2
          (fun a : Fin 6 =>
            chartBasisVecFiber (I := I) x₀ (K a) p.2))
      (J ×ˢ (Set.univ : Set M)) (t, x₀) := by
  apply DifferentialGeometry.Geometry.Coordinates.contMDiffWithinAt_metricNabla_chartComponents
    (I := I) gD
    (fun r => metricNabla0S (I := I) (gD r)
      (CovariantDerivative.rm04Section (I := I) (gL r)
        (metricCov (I := I) (gC r)) (metricCov_smooth (I := I) (gC r))))
    x₀ hgramD
  · intro L r hr
    exact crossRm1Chart_jointContMDiffWithinAt (I := I) gL gC gD x₀
      hgramL hgramC hgramD L hr
  · exact ht

end DifferentialGeometry.Geometry.Curvature
