import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.Ricci
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.CoefficientEvolution
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricDeriv
import DifferentialGeometry.Geometry.Curvature.Components.Basic

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Bundle Manifold Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff _root_.Topology BigOperators

abbrev CurvatureTimePolynomialVariable (n : ℕ) :=
  (Fin n × Fin n) ⊕ (ℕ × (Fin 4 → Fin n))

def curvatureTimeRicciPolynomial {n : ℕ} (i j : Fin n) :
    MvPolynomial (CurvatureTimePolynomialVariable n) ℝ :=
  ∑ a : Fin n, ∑ c : Fin n,
    MvPolynomial.X (Sum.inl (a, c)) *
      MvPolynomial.X (Sum.inr (0, slots4 a i j c))

def curvatureTimeSharpPolynomial {n : ℕ} (i j : Fin n) :
    MvPolynomial (CurvatureTimePolynomialVariable n) ℝ :=
  ∑ k : Fin n, MvPolynomial.X (Sum.inl (j, k)) * curvatureTimeRicciPolynomial i k

def curvatureTimeEvolution (n : ℕ) :
    CurvatureTimePolynomialVariable n → MvPolynomial (CurvatureTimePolynomialVariable n) ℝ
  | Sum.inl ij => 2 * ∑ a : Fin n, ∑ c : Fin n,
      MvPolynomial.X (Sum.inl (ij.1, a)) * MvPolynomial.X (Sum.inl (ij.2, c)) *
        curvatureTimeRicciPolynomial a c
  | Sum.inr qs => MvPolynomial.X (Sum.inr (qs.1 + 1, qs.2)) -
      ∑ k : Fin 4, ∑ e : Fin n, curvatureTimeSharpPolynomial (qs.2 k) e *
        MvPolynomial.X (Sum.inr (qs.1, Function.update qs.2 k e))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
