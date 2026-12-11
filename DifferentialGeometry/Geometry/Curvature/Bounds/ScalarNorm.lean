module

public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciOperatorNorm
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm

public section


set_option autoImplicit false

noncomputable section

open DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
theorem scalar_abs_le_rm (g : SmoothRiemannianMetric I M) (x : M) :
    |metricScalarAt (I := I) (M := M) g x| ≤
      (Module.finrank ℝ (TangentSpace I x) : ℝ) ^ 2 *
        Real.sqrt (normSq0S (I := I) g x 4
          (metricRm04At (I := I) (M := M) g x)) := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis hON
  have htrace : metricScalarAt (I := I) (M := M) g x =
      ∑ i, metricRicciAt (I := I) (M := M) g x
        (vec2 (I := I) (basis i) (basis i)) := by
    rw [metricScalarAt_def (I := I) g x,
      metricTracePair0SAt_eq_sum_basis (I := I) g basis
        (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x))))
        hinv (metricRicciAt (I := I) (M := M) g x)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp only [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric_apply_self, one_mul]
    · intro j _ hji
      have hij : i ≠ j := fun hij => hji hij.symm
      rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric_eq_zero_of_ne hij, zero_mul]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  rw [htrace]
  calc
    |∑ i, metricRicciAt (I := I) (M := M) g x
        (vec2 (I := I) (basis i) (basis i))| ≤
        ∑ i, |metricRicciAt (I := I) (M := M) g x
          (vec2 (I := I) (basis i) (basis i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (TangentSpace I x)),
        (Module.finrank ℝ (TangentSpace I x) : ℝ) *
          Real.sqrt (normSq0S (I := I) g x 4
            (metricRm04At (I := I) (M := M) g x)) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [Fintype.card_fin] using
        metricRicciComp_le (I := I) (M := M) g basis hON i i
    _ = (Module.finrank ℝ (TangentSpace I x) : ℝ) ^ 2 *
        Real.sqrt (normSq0S (I := I) g x 4
          (metricRm04At (I := I) (M := M) g x)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

omit [SigmaCompactSpace M] in
theorem metricScalarAt_eq_zero_of_finrank_eq_zero
    (g : SmoothRiemannianMetric I M) (hE : Module.finrank ℝ E = 0) (x : M) :
    metricScalarAt (I := I) g x = 0 := by
  have h := scalar_abs_le_rm g x
  change |metricScalarAt (I := I) g x| ≤ (Module.finrank ℝ E : ℝ) ^ 2 * _ at h
  simpa only [hE, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, abs_nonpos_iff] using h

omit [SigmaCompactSpace M] in
theorem sq_mul_scalar_abs_le_of_rm_bound
    (g : SmoothRiemannianMetric I M) (x : M) {r : ℝ}
    (hbound : r ^ 4 * normSq0S g x 4 (metricRm04At g x) ≤ 1) :
    r ^ 2 * |metricScalarAt g x| ≤ (Module.finrank ℝ E : ℝ) ^ 2 := by
  have hsq : (r ^ 2 * Real.sqrt (normSq0S g x 4 (metricRm04At g x))) ^ 2 ≤ 1 := by
    rw [mul_pow, ← pow_mul, Real.sq_sqrt (normSq0S_nonneg _ _ _ _)]
    exact hbound
  have hnorm : r ^ 2 * Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤ 1 := by
    nlinarith
  have hscalar := scalar_abs_le_rm g x
  change |metricScalarAt g x| ≤ (Module.finrank ℝ E : ℝ) ^ 2 * _ at hscalar
  have hscaled := mul_le_mul_of_nonneg_right hscalar (sq_nonneg r)
  have hdim := mul_le_mul_of_nonneg_left hnorm (sq_nonneg (Module.finrank ℝ E : ℝ))
  nlinarith

omit [SigmaCompactSpace M] in
theorem scalar_abs_le_div_sq_of_rm_bound
    (g : SmoothRiemannianMetric I M) (x : M) {r : ℝ} (hr : r ≠ 0)
    (hbound : r ^ 4 * normSq0S g x 4 (metricRm04At g x) ≤ 1) :
    |metricScalarAt g x| ≤ (Module.finrank ℝ E : ℝ) ^ 2 / r ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_ne_zero hr)).mpr
  simpa only [mul_comm] using sq_mul_scalar_abs_le_of_rm_bound g x hbound

omit [SigmaCompactSpace M] in
theorem metricScalarAt_le_of_curvDerivNormSq_zero_le
    (g : SmoothRiemannianMetric I M) (x : M) {K : ℝ}
    (h : curvDerivNormSq 0 g x ≤ K ^ 2) :
    metricScalarAt (I := I) (M := M) g x ≤ (Module.finrank ℝ E : ℝ) ^ 2 * |K| := by
  have hsq : Real.sqrt (normSq0S (I := I) g x 4
      (metricRm04At (I := I) (M := M) g x)) ≤ |K| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h
  have hdim : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  have h1 := (le_abs_self _).trans ((scalar_abs_le_rm (I := I) (M := M) g x).trans
    (mul_le_mul_of_nonneg_left hsq (by positivity)))
  simpa [hdim] using h1

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff

theorem metricScalarAt_le_nine_abs_of_curvDerivNormSq_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (x : M) {K : ℝ}
    (h : curvDerivNormSq 0 g x ≤ K ^ 2) :
    metricScalarAt g x ≤ 9 * |K| := by
  have hsq : Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤ |K| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h
  have hrank0 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hrank : Module.finrank ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) = 3 := hrank0
  have h1 := (le_abs_self _).trans ((scalar_abs_le_rm g x).trans
    (mul_le_mul_of_nonneg_left hsq (by positivity)))
  rw [hrank] at h1
  norm_num at h1
  exact h1

end DifferentialGeometry.Geometry.Curvature
