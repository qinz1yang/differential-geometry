module

public import Mathlib.Topology.Instances.Matrix
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.JetPolynomials
public import DifferentialGeometry.Analysis.InnerProductSpace.GramMatrix
public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
public import DifferentialGeometry.Geometry.Metric.LinearAlgebra.MetricForm
public import DifferentialGeometry.Geometry.Metric.Family.Continuity
public import DifferentialGeometry.Geometry.Metric.Family.SpatialCurvatureJetContinuity
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.TerminalRicciHessian
public import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.JetOperators
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Analysis.Calculus.CInfConvergence
public import DifferentialGeometry.Analysis.Calculus.TimeJet.PolynomialConvergence

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Evolution.Curvature

open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Calculus.MapConvergence
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Coordinates.Frame

section Scalar

end Scalar

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

export DifferentialGeometry.Geometry.Metric.Convergence.Coordinates (mapCInfConvergence_chartInvGram_of_gram)

variable [T2Space M]

def chartCurvatureJetPolynomialValues
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (N : ℕ) (t : ℝ) (p : M) (y : E) :
    CurvatureJetPolynomialVariable (Module.finrank ℝ E) N → ℝ
  | Sum.inl ij => chartInvGramOnE (I := I) (S.metric t) p ij.1 ij.2 y
  | Sum.inr js => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S t js.1.val ((extChartAt I p).symm y)
      (fun k => chartBasisVecFiber (I := I) p (js.2 k) ((extChartAt I p).symm y))

theorem chartCurvatureJetPolynomialValues_contDiffOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (N : ℕ) (t : ℝ) (p : M)
    {W : Set E} (hWt : W ⊆ (extChartAt I p).target)
    (v : CurvatureJetPolynomialVariable (Module.finrank ℝ E) N) :
    ContDiffOn ℝ ∞ (fun y => chartCurvatureJetPolynomialValues S N t p y v) W := by
  cases v with
  | inl ij => exact (chartInvGramOnE_contDiffOn (I := I) (S.metric t) p ij.1 ij.2).mono hWt
  | inr js =>
    exact Tensor.tensor_field_chart_components_contDiffOn (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S t js.1.val) p hWt js.2

theorem curvatureJetPolynomialValues_eq_chart
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (N : ℕ) (t : ℝ) (p : M) {y : E}
    (hy : (extChartAt I p).symm y ∈ (trivializationAt E (TangentSpace I) p).baseSet) :
    curvatureJetPolynomialValues S N t (chartBasisFamily (I := I) p hy) =
      chartCurvatureJetPolynomialValues S N t p y := by
  funext v
  cases v with
  | inl ij =>
    simp only [curvatureJetPolynomialValues, chartCurvatureJetPolynomialValues,
      basisInvMetric_eq_matrix_inv, chartInvGramOnE_def, chartInvGramMatrix]
    have hGram : Matrix.of (fun i j => (S.metric t).inner ((extChartAt I p).symm y)
        (chartBasisFamily (I := I) p hy i) (chartBasisFamily (I := I) p hy j)) =
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (S.metric t) p ((extChartAt I p).symm y) := by
      ext i j
      simp only [Matrix.of_apply, chartBasisFamily_apply, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply]
    rw [hGram]
  | inr js =>
    simp only [curvatureJetPolynomialValues, chartCurvatureJetPolynomialValues,
      DifferentialGeometry.Geometry.TensorField.Coordinates.component0S_apply, chartBasisFamily_apply]

variable [CompleteSpace E] [I.Boundaryless] [BoundarylessManifold I M]

omit [BoundarylessManifold I M] in
theorem curvature_jet_polynomial_mapCInf_of_gram
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (S₀ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (τ : ℕ → ℝ) (t₀ : ℝ) (p : M)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : DifferentialGeometry.Geometry.Coordinates.CoordinateIdx (𝕜 := ℝ) E, MapCInfConvergenceOnCompacts W
      (fun n => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) ((S n).metric (τ n)) p i j)
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S₀.metric t₀) p i j))
    (N : ℕ) (P : MvPolynomial (CurvatureJetPolynomialVariable (Module.finrank ℝ E) N) ℝ) :
    MapCInfConvergenceOnCompacts W
      (fun n y => MvPolynomial.eval (chartCurvatureJetPolynomialValues (S n) N (τ n) p y) P)
      (fun y => MvPolynomial.eval (chartCurvatureJetPolynomialValues S₀ N t₀ p y) P) := by
  apply DifferentialGeometry.Analysis.Calculus.TimeJet.mapCInfConvergence_polynomial_eval hW
    (hv := fun n => chartCurvatureJetPolynomialValues_contDiffOn (S n) N (τ n) p hWt)
    (hv₀ := chartCurvatureJetPolynomialValues_contDiffOn S₀ N t₀ p hWt)
  intro v
  cases v with
  | inl ij =>
    exact mapCInfConvergence_chartInvGram_of_gram (fun n => (S n).metric (τ n))
      (S₀.metric t₀) p hW hWt hgram ij.1 ij.2
  | inr js =>
    apply mapCInf_apply hW (DifferentialGeometry.Geometry.Metric.Family.spatial_curvature_jets_mapCInf_of_gram S S₀ τ t₀ p hW hWt hgram js.1.val)
    · intro n
      exact contDiffOn_pi.mpr
        (Tensor.tensor_field_chart_components_contDiffOn (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (S n) (τ n) js.1.val) p hWt)
    · exact contDiffOn_pi.mpr
        (Tensor.tensor_field_chart_components_contDiffOn (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S₀ t₀ js.1.val) p hWt)

end Geometry
end DifferentialGeometry.RicciFlow.Evolution.Curvature
