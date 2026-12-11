module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.CurvatureDerivativeNormIdentity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.JetPolynomials
public import DifferentialGeometry.Analysis.Calculus.Polynomial.Bounds

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Evolution.Curvature

open _root_.Bundle _root_.Manifold DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open scoped _root_.Manifold ContDiff BigOperators

def polynomialArrayBound {ι σ : Type*} [Fintype ι] [Fintype σ]
    (P : ι → MvPolynomial σ ℝ) (C : σ → ℝ) : ℝ :=
  ∑ i : ι, Analysis.Calculus.polynomialCoefficientBound (P i) C

theorem polynomialArrayBound_nonneg {ι σ : Type*} [Fintype ι] [Fintype σ]
    (P : ι → MvPolynomial σ ℝ) {C : σ → ℝ} (hC : ∀ i, 0 ≤ C i) :
    0 ≤ polynomialArrayBound P C :=
  Finset.sum_nonneg fun i _ => DifferentialGeometry.Analysis.Calculus.polynomialCoefficientBound_nonneg (P i) hC

theorem abs_polynomial_eval_le_arrayBound {ι σ : Type*} [Fintype ι] [Fintype σ]
    (P : ι → MvPolynomial σ ℝ) {v C : σ → ℝ}
    (hC : ∀ i, 0 ≤ C i) (hv : ∀ i, |v i| ≤ C i) (j : ι) :
    |MvPolynomial.eval v (P j)| ≤ polynomialArrayBound P C := by
  classical
  have hmain : |MvPolynomial.eval v (P j)| ≤ Analysis.Calculus.polynomialCoefficientBound (P j) C := by
    simpa only [Analysis.Calculus.polynomialCoefficientBound] using
      DifferentialGeometry.Analysis.abs_mvPolynomial_eval_le_coefficientBound (P j) hv
  exact hmain.trans
    (Finset.single_le_sum (fun i _ => DifferentialGeometry.Analysis.Calculus.polynomialCoefficientBound_nonneg (P i) hC)
      (Finset.mem_univ j))

def curvatureJetVariableBound (n N : ℕ) (C : ℕ → ℝ) :
    CurvatureJetPolynomialVariable n N → ℝ
  | Sum.inl _ => 1
  | Sum.inr js => max 1 (C js.1.val)

theorem curvatureJetVariableBound_nonneg (n N : ℕ) (C : ℕ → ℝ)
    (i : CurvatureJetPolynomialVariable n N) :
    0 ≤ curvatureJetVariableBound n N C i := by
  cases i with
  | inl _ => exact zero_le_one
  | inr js => exact zero_le_one.trans (le_max_left _ _)

def curvatureJetPolynomialNormBound {n r N : ℕ}
    (P : (Fin r → Fin n) → MvPolynomial (CurvatureJetPolynomialVariable n N) ℝ)
    (C : ℕ → ℝ) : ℝ :=
  Real.sqrt ((n : ℝ) ^ r * (polynomialArrayBound P (curvatureJetVariableBound n N C)) ^ 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

private local instance jetPolynomialBoundC2 : IsManifold I 2 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

theorem norm_le_curvatureJetPolynomialNormBound
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : ℝ) {x : M} {n r N : ℕ}
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hON : ∀ i j, (S.metric t).inner x (basis i) (basis j) = if i = j then 1 else 0)
    (P : (Fin r → Fin n) → MvPolynomial (CurvatureJetPolynomialVariable n N) ℝ)
    (A : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace r I x)
    (hP : ∀ slots, DifferentialGeometry.Geometry.TensorField.Coordinates.component0S (I := I) basis A slots =
      MvPolynomial.eval (curvatureJetPolynomialValues S N t basis) (P slots))
    (C : ℕ → ℝ)
    (hjet : ∀ j ≤ N, curvDerivNorm (I := I) j (S.metric t) x ≤ C j) :
    Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric t) x r A) ≤
      curvatureJetPolynomialNormBound P C := by
  classical
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (S.metric t) x basis
      (identityInvMetric (Idx := Fin n)) :=
    metricInverseInBasis_of_orthonormal (I := I) (S.metric t) basis hON
  have hinvEq : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric.basisInvMetric (I := I) (S.metric t) x basis =
      identityInvMetric (Idx := Fin n) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis.unique (I := I) (S.metric t) x basis _ _
      (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.basisInvMetric_isInverse (I := I) (S.metric t) x basis) hinv
  have hv (i : CurvatureJetPolynomialVariable n N) :
      |curvatureJetPolynomialValues S N t basis i| ≤ curvatureJetVariableBound n N C i := by
    cases i with
    | inl ij =>
      change |DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric.basisInvMetric (I := I) (S.metric t) x basis ij.1 ij.2| ≤ 1
      rw [hinvEq]
      by_cases h : ij.1 = ij.2 <;> simp [identityInvMetric, diagonalInvMetric, h]
    | inr js =>
      have hcomp := abs_apply_le_sqrt_normSq_mul_prod (I := I) (S.metric t) x (4 + js.1.val)
        (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S t js.1.val x) (fun k => basis (js.2 k))
      have hn : Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric t) x (4 + js.1.val)
          (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S t js.1.val x)) =
          curvDerivNorm (I := I) js.1.val (S.metric t) x :=
        congrArg Real.sqrt (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.curvNormSq_eq (I := I) S js.1.val t x).symm
      have hc : |DifferentialGeometry.Geometry.TensorField.Coordinates.component0S (I := I) basis (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S t js.1.val x) js.2| ≤
          curvDerivNorm (I := I) js.1.val (S.metric t) x := by
        simpa only [DifferentialGeometry.Geometry.TensorField.Coordinates.component0S_apply, hON, ite_true, Real.sqrt_one,
          Finset.prod_const_one, mul_one, hn] using hcomp
      exact (hc.trans (hjet js.1.val (Nat.le_of_lt_succ js.1.isLt))).trans (le_max_right _ _)
  let W : ℝ := polynomialArrayBound P (curvatureJetVariableBound n N C)
  have hW : 0 ≤ W := polynomialArrayBound_nonneg P (curvatureJetVariableBound_nonneg n N C)
  have hcomp (slots : Fin r → Fin n) : |DifferentialGeometry.Geometry.TensorField.Coordinates.component0S (I := I) basis A slots| ≤ W := by
    rw [hP slots]
    have hmain : |MvPolynomial.eval (curvatureJetPolynomialValues S N t basis) (P slots)| ≤
        Analysis.Calculus.polynomialCoefficientBound (P slots) (curvatureJetVariableBound n N C) := by
      simpa only [Analysis.Calculus.polynomialCoefficientBound] using
        DifferentialGeometry.Analysis.abs_mvPolynomial_eval_le_coefficientBound
          (P slots) hv
    exact hmain.trans
      (Finset.single_le_sum
        (fun i _ => DifferentialGeometry.Analysis.Calculus.polynomialCoefficientBound_nonneg (P i)
          (curvatureJetVariableBound_nonneg n N C))
        (Finset.mem_univ slots))
  have hnorm := Real.sqrt_le_sqrt
    (normSq0S_le_card_of_component_bound (I := I) (S.metric t) x r basis hinv A W hW hcomp)
  simpa only [curvatureJetPolynomialNormBound, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, W] using hnorm

end DifferentialGeometry.RicciFlow.Evolution.Curvature

end
