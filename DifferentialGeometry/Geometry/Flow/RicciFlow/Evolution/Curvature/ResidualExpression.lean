module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.CanonicalCurvatureEvolution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.CurvatureExpression
public import DifferentialGeometry.Geometry.Neck.ResidualExpression

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.RicciFlow

def _root_.DifferentialGeometry.Geometry.Neck.CurvatureExpression.gamma (k : ℕ) : DifferentialGeometry.Geometry.Neck.CurvatureExpression (4 + (k + 1)) :=
  .add (.add
    (.smul (-1) (DifferentialGeometry.Geometry.Neck.CurvatureExpression.sumFin (4 + k) (fun q => DifferentialGeometry.Geometry.Neck.CurvatureExpression.binaryContraction (k + 1) 1 k (sigmaRic1 k q))))
    (.smul (-1) (DifferentialGeometry.Geometry.Neck.CurvatureExpression.sumFin (4 + k) (fun q => DifferentialGeometry.Geometry.Neck.CurvatureExpression.binaryContraction (k + 1) 1 k (sigmaRic2 k q)))))
    (DifferentialGeometry.Geometry.Neck.CurvatureExpression.sumFin (4 + k) (fun q => DifferentialGeometry.Geometry.Neck.CurvatureExpression.binaryContraction (k + 1) 1 k (sigmaRic3 k q)))

protected def _root_.DifferentialGeometry.Geometry.Neck.CurvatureExpression.comm (k : ℕ) : DifferentialGeometry.Geometry.Neck.CurvatureExpression (4 + (k + 1)) :=
  .smul (-1) (.add (.add
    (DifferentialGeometry.Geometry.Neck.CurvatureExpression.sumFin (4 + k) (fun q => DifferentialGeometry.Geometry.Neck.CurvatureExpression.binaryContraction (k + 1) 1 k (sigmaDiffA k q)))
    (DifferentialGeometry.Geometry.Neck.CurvatureExpression.sumFin (4 + k) (fun q => DifferentialGeometry.Geometry.Neck.CurvatureExpression.binaryContraction (k + 1) 0 (k + 1) (sigmaDiffB k q))))
    (DifferentialGeometry.Geometry.Neck.CurvatureExpression.sumFin (4 + (k + 1)) (fun q =>
      if hq : q.val = 0 then DifferentialGeometry.Geometry.Neck.CurvatureExpression.binaryContraction (k + 1) (k + 1) 0 (sigmaCurv0 k)
      else DifferentialGeometry.Geometry.Neck.CurvatureExpression.binaryContraction (k + 1) (k + 1) 0 (sigmaCurvPos k q hq))))

protected def _root_.DifferentialGeometry.Geometry.Neck.CurvatureExpression.residual : (k : ℕ) → DifferentialGeometry.Geometry.Neck.CurvatureExpression (4 + k)
  | 0 => DifferentialGeometry.Geometry.Neck.CurvatureExpression.baseResidual
  | k + 1 => .add (.add (DifferentialGeometry.Geometry.Neck.CurvatureExpression.residual k).spatialDerivative (.smul (-1) (DifferentialGeometry.Geometry.Neck.CurvatureExpression.comm k)))
      (.smul (-1) (DifferentialGeometry.Geometry.Neck.CurvatureExpression.gamma k))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem _root_.DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_sumFin
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ) {s : ℕ} (n : ℕ)
    (A : Fin n → DifferentialGeometry.Geometry.Neck.CurvatureExpression s) :
    (DifferentialGeometry.Geometry.Neck.CurvatureExpression.sumFin n A).eval S t = ∑ q : Fin n, (A q).eval S t := by
  induction n with
  | zero => simp only [DifferentialGeometry.Geometry.Neck.CurvatureExpression.sumFin, DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval, Fin.sum_univ_zero]
  | succ n ih =>
      change (A 0).eval S t + (DifferentialGeometry.Geometry.Neck.CurvatureExpression.sumFin n (fun q => A q.succ)).eval S t = _
      rw [ih, Fin.sum_univ_succ]

variable [CompleteSpace E]

theorem _root_.DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_binaryContraction
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ) (k a b : ℕ)
    (e : Fin ((4 + a) + (4 + b)) ≃ Fin ((4 + k) + 4)) :
    (DifferentialGeometry.Geometry.Neck.CurvatureExpression.binaryContraction k a b e).eval S t = starBaseField S t k a b 0 e := by
  rfl

theorem _root_.DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_gamma
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ) (k : ℕ) :
    (DifferentialGeometry.Geometry.Neck.CurvatureExpression.gamma k).eval S t = gammaStarField S t k := by
  simp only [DifferentialGeometry.Geometry.Neck.CurvatureExpression.gamma, DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval, DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_sumFin, DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_binaryContraction, gammaStarField]

theorem _root_.DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_comm {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Analysis.TimeInterval.RealTimeInterval.RegularTime D) (k : ℕ) :
    (DifferentialGeometry.Geometry.Neck.CurvatureExpression.comm k).eval S (t : ℝ) = commStarField S t k := by
  simp only [DifferentialGeometry.Geometry.Neck.CurvatureExpression.comm, DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval, DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_sumFin, DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_binaryContraction, commStarField]
  congr 2
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : q.val = 0
  · simp only [dite_eq_left hq, DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_binaryContraction]
  · simp only [dite_eq_right hq, DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_binaryContraction]

theorem _root_.DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_residual {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Analysis.TimeInterval.RealTimeInterval.RegularTime D) (k : ℕ) :
    (DifferentialGeometry.Geometry.Neck.CurvatureExpression.residual k).eval S (t : ℝ) = rmResidualField S t k := by
  induction k with
  | zero => exact DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_baseResidual S (t : ℝ)
  | succ k ih =>
      simp only [DifferentialGeometry.Geometry.Neck.CurvatureExpression.residual, DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval, DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_spatialDerivative, DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_comm, DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_gamma,
        rmResidualField, resStarNext, ih]

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]

theorem covariantTimeDerivWithin_curvature_fixed_expression {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (k : ℕ) (t : Analysis.TimeInterval.RealTimeInterval.RegularTime D) (x : M) :
    DifferentialGeometry.Geometry.Metric.covariantTimeDerivWithin S.metric (fun r => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S r k x) D.carrier (t : ℝ) =
      metricTraceFirstTwo0STensor (S.metric (t : ℝ))
        (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S (t : ℝ) (k + 2) x) + (DifferentialGeometry.Geometry.Neck.CurvatureExpression.residual k).eval S (t : ℝ) x +
      DifferentialGeometry.Geometry.Metric.ricciTimeCorrection (S.metric (t : ℝ)) (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S (t : ℝ) k x) := by
  rw [DifferentialGeometry.Geometry.Neck.CurvatureExpression.eval_residual]
  exact covariantTimeDerivWithin_curvature_canonical_residual S hS k t x
end DifferentialGeometry.RicciFlow
