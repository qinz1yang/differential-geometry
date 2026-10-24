import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.LeastEigenvalue
import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorNormalization

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M]

theorem six_mul_leastCurvatureOperatorEigenvalueAt_le_metricScalarAt
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3) (x : M) :
    6 * leastCurvatureOperatorEigenvalueAt g x (metricAlgebraicCurvatureTensorAt g x) ≤
      metricScalarAt g x := by
  have hdimT : Module.finrank ℝ (TangentSpace I x) = 3 := by
    change Module.finrank ℝ E = 3
    exact hdim
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt g x hdimT
  let A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
    metricAlgebraicCurvatureTensorAt g x
  let Mat := traceNormalizedMetricCurvatureOperatorMatrixAt (I := I) (M := M) g x basis
  have hM : Mat.IsHermitian := by
    simpa [Mat, A, traceNormalizedMetricCurvatureOperatorMatrixAt] using
      (traceNormalizedCurvatureOperatorMatrixAt_isHermitian (I := I) x basis A)
  have hleast : hM.eigenvalues₀ 2 =
      2 * leastCurvatureOperatorEigenvalueAt (I := I) g x A := by
    simpa [Mat, A, traceNormalizedMetricCurvatureOperatorMatrixAt] using
      (traceNormalizedCurvatureOperatorMatrixAt_least_eigenvalue
        (I := I) (M := M) g x basis horth A)
  have htrace : Mat.trace = metricScalarAt (I := I) (M := M) g x :=
    traceNormalizedMetricCurvatureOperatorMatrixAt_trace_eq_metricScalarAt
      (I := I) (M := M) g x basis horth
  have hsum : Mat.trace = ∑ i, hM.eigenvalues i :=
    Matrix.IsHermitian.trace_eq_sum_eigenvalues hM
  have hge : ∀ i : Fin 3, hM.eigenvalues₀ 2 ≤ hM.eigenvalues i := by
    intro i
    rw [Matrix.IsHermitian.eigenvalues]
    exact hM.eigenvalues₀_antitone
      (Fin.le_last ((Fintype.equivOfCardEq (Fintype.card_fin 3)).symm i))
  calc
    6 * leastCurvatureOperatorEigenvalueAt (I := I) g x A
        = 3 * hM.eigenvalues₀ 2 := by rw [hleast]; ring
    _ ≤ ∑ i, hM.eigenvalues i := by
          rw [Fin.sum_univ_three]
          have h0 := hge 0
          have h1 := hge 1
          have h2 := hge 2
          linarith
    _ = Mat.trace := hsum.symm
    _ = metricScalarAt (I := I) (M := M) g x := htrace

end DifferentialGeometry.Geometry.Curvature.DimensionThree
