module

public import Mathlib.Topology.Algebra.MvPolynomial
public import DifferentialGeometry.Analysis.Calculus.Polynomial.Bounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.IteratedCovariantDerivativeFields

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Evolution.Curvature

open _root_.Bundle _root_.Manifold Filter DifferentialGeometry.Geometry.TensorField.Coordinates
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

abbrev CurvatureJetPolynomialVariable (n N : ℕ) :=
  (Fin n × Fin n) ⊕ (Σ j : Fin (N + 1), Fin (4 + j.val) → Fin n)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def tensorOfPolynomialComponents {n r : ℕ} {σ : Type*} {x : M}
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (P : (Fin r → Fin n) → MvPolynomial σ ℝ) (v : σ → ℝ) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace r I x :=
  (coordEquiv0S (I := I) basis r).symm (fun slots => MvPolynomial.eval v (P slots))

omit [IsManifold I ∞ M] in
theorem component0S_tensorOfPolynomialComponents
    {n r : ℕ} {σ : Type*} {x : M}
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (P : (Fin r → Fin n) → MvPolynomial σ ℝ) (v : σ → ℝ)
    (slots : Fin r → Fin n) :
    component0S (I := I) basis (tensorOfPolynomialComponents basis P v) slots =
      MvPolynomial.eval v (P slots) := by
  have h := congrFun ((coordEquiv0S (I := I) basis r).apply_symm_apply
    (fun slots => MvPolynomial.eval v (P slots))) slots
  simpa only [tensorOfPolynomialComponents, coordEquiv0S_apply] using h

omit [IsManifold I ∞ M] in
theorem tensorOfPolynomialComponents_eq_of_components
    {n r : ℕ} {σ : Type*} {x : M}
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (P : (Fin r → Fin n) → MvPolynomial σ ℝ) (v : σ → ℝ)
    (A : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace r I x)
    (hA : ∀ slots, component0S (I := I) basis A slots = MvPolynomial.eval v (P slots)) :
    tensorOfPolynomialComponents basis P v = A := by
  apply ext0S_basis basis
  intro slots
  rw [component0S_tensorOfPolynomialComponents, hA slots]

theorem tensorOfPolynomialComponents_continuousWithinAt
    {n r : ℕ} {σ : Type*} {x : M}
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (P : (Fin r → Fin n) → MvPolynomial σ ℝ)
    {v : ℝ → σ → ℝ} {J : Set ℝ} {t : ℝ}
    (hv : ∀ i, ContinuousWithinAt (fun s => v s i) J t) :
    ContinuousWithinAt (fun s => tensorOfPolynomialComponents basis P (v s)) J t := by
  let L : ((Fin r → Fin n) → ℝ) →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace r I x :=
    (coordEquiv0S (I := I) basis r).symm.toLinearMap.toContinuousLinearMap
  have hvals : ContinuousWithinAt v J t := continuousWithinAt_pi.mpr hv
  have heval : ContinuousWithinAt
      (fun s slots => MvPolynomial.eval (v s) (P slots)) J t := by
    exact continuousWithinAt_pi.mpr fun slots =>
      (P slots).continuous_eval.continuousAt.comp_continuousWithinAt hvals
  exact L.continuous.continuousAt.comp_continuousWithinAt heval

section Flow

variable [CompleteSpace E] [T2Space M]

def curvatureJetPolynomialValues
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (N : ℕ) (t : ℝ) {n : ℕ} {x : M}
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x)) :
    CurvatureJetPolynomialVariable n N → ℝ
  | Sum.inl ij => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric.basisInvMetric (I := I) (S.metric t) x basis ij.1 ij.2
  | Sum.inr js => component0S (I := I) basis (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S t js.1.val x) js.2

end Flow

end DifferentialGeometry.RicciFlow.Evolution.Curvature

end
