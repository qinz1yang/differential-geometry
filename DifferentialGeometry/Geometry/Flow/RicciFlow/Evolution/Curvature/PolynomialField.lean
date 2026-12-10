module

public import Mathlib.Topology.Instances.Matrix
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.JetPolynomials
public import DifferentialGeometry.Analysis.InnerProductSpace.GramMatrix
public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
public import DifferentialGeometry.Geometry.Metric.LinearAlgebra.MetricForm
public import DifferentialGeometry.Geometry.Metric.Family.Continuity
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Chart.Inner
public import DifferentialGeometry.Analysis.Calculus.TimeJet.PolynomialConvergence

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Evolution.Curvature

open DifferentialGeometry.Geometry.Coordinates.Frame
open _root_.Bundle _root_.Manifold Filter Set
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

private local instance polynomialFieldC2 : IsManifold I 2 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

private def chartCurvatureValues
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (N : ℕ) (t : ℝ) (x₀ x : M) :
    CurvatureJetPolynomialVariable (Module.finrank ℝ E) N → ℝ
  | Sum.inl ij => (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (S.metric t) x₀ x)⁻¹ ij.1 ij.2
  | Sum.inr js => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S t js.1.val x
      (fun k => chartBasisVecFiber (I := I) x₀ (js.2 k) x)

private theorem chartCurvatureValues_contMDiffAt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (N : ℕ) (t : ℝ) (x₀ : M)
    (v : CurvatureJetPolynomialVariable (Module.finrank ℝ E) N) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun x => chartCurvatureValues S N t x₀ x v) x₀ := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  cases v with
  | inl ij =>
    exact (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Chart.chartGramMatrix_inv_entry_contMDiffOn
      (I := I) (S.metric t) x₀ ij.1 ij.2 x₀ hx₀).contMDiffAt
      (e.open_baseSet.mem_nhds hx₀)
  | inr js =>
    exact Multilinear.Bundle.contMDiffAt_section_apply
      (I := I) (T := fun x => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S t js.1.val x)
      ((DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S t js.1.val).contMDiff x₀)
      (v := fun k x => chartBasisVecFiber (I := I) x₀ (js.2 k) x)
      (fun k => (chartBasisVec_contMDiffOn (I := I) x₀ (js.2 k) x₀ hx₀).contMDiffAt
        (e.open_baseSet.mem_nhds hx₀))

private theorem curvatureValues_eq_chartValues
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (N : ℕ) (t : ℝ) (x₀ : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    curvatureJetPolynomialValues S N t (chartBasisFamily (I := I) x₀ hx) =
      chartCurvatureValues S N t x₀ x := by
  funext v
  cases v with
  | inl ij =>
    simp only [curvatureJetPolynomialValues, chartCurvatureValues,
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.basisInvMetric_eq_matrix_inv]
    have hGram : Matrix.of (fun i j => (S.metric t).inner x
        (chartBasisFamily (I := I) x₀ hx i) (chartBasisFamily (I := I) x₀ hx j)) =
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (S.metric t) x₀ x := by
      ext i j
      simp only [Matrix.of_apply, chartBasisFamily_apply, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply]
    rw [hGram]
  | inr js =>
    simp only [curvatureJetPolynomialValues, chartCurvatureValues,
      Coordinates.component0S_apply, chartBasisFamily_apply]

theorem exists_curvature_polynomial_field
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (N r : ℕ) (t : ℝ)
    (P : (Fin r → Fin (Module.finrank ℝ E)) →
      MvPolynomial (CurvatureJetPolynomialVariable (Module.finrank ℝ E) N) ℝ)
    (T : (x : M) → Tensor0SSpace r I x)
    (hT : ∀ x : M, ∀ basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x),
      ∀ slots, Coordinates.component0S (I := I) basis (T x) slots =
        MvPolynomial.eval (curvatureJetPolynomialValues S N t basis) (P slots)) :
    ∃ A : Coordinates.Field.Tensor0SField (I := I) (M := M) (n := ∞) r, ∀ x, A x = T x := by
  let := tensor0SBundleTopology (𝕜 := ℝ) (I := I) (M := M) r
  refine ⟨⟨T, ?_⟩, fun _ => rfl⟩
  let b := Analysis.Multilinear.Coordinates.chartModelBasis E
  refine (contMDiff_multilinearSection_iff_coord (TangentSpace I) ∞ b T).mpr ?_
  intro slots x₀
  have hpoly := DifferentialGeometry.Analysis.polynomial_eval_contMDiffAt_of_variables
    (I := I) (chartCurvatureValues_contMDiffAt S N t x₀) (P slots)
  refine hpoly.congr_of_eventuallyEq ?_
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
  rw [continuousMultilinearMap_basis_repr]
  change (tensor0SSpaceFiberContinuousLinearEquiv (I := I) (M := M) r x (T x)).compContinuousLinearMap
    (fun _ : Fin r => e.symmL ℝ x) (fun k => b (slots k)) = _
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    tensor0SSpaceFiberContinuousLinearEquiv_apply_apply]
  have h := hT x (chartBasisFamily (I := I) x₀ hx) slots
  rw [curvatureValues_eq_chartValues S N t x₀ hx] at h
  simpa only [Coordinates.component0S_apply, chartBasisFamily_apply, chartBasisVecFiber, b, e] using h

end DifferentialGeometry.RicciFlow.Evolution.Curvature
