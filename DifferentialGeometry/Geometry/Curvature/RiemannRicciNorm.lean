module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciReaction
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.RiemannRicciNorm

public section

open DifferentialGeometry.RicciFlow

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Curvature
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem norm_bound_of_three_dimensional_trace
    (g : SmoothRiemannianMetric I M) (x : M)
    (Ric : Tensor02At (I := I) (M := M) x) (scalar : ℝ)
    (Rm : Tensor04At (I := I) (M := M) x)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (htrace : RiemannFromRicci3DTraceDataAt g Ric scalar Rm basis) :
    Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g x 4 Rm) ≤ 63 * Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g x 2 Ric) := by
  have hgen := norm_rm_le_ricci_of_finrank_three htrace.curvature_symmetries
  rw [normSq0S_four_eq_standardRmNormSq3 (I := I) htrace.orthonormal]
  have hRicNorm : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2 Ric =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (standardRicci3 (standardRmCompAt (I := I) basis Rm) i j) ^ 2 := by
    have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
        (identityInvMetric (Idx := Fin 3)) := by
      have he : (identityInvMetric : Fin 3 → Fin 3 → ℝ) = delta3 := by
        funext i j
        simp only [identityInvMetric, diagonalInvMetric, delta3]
      rw [he]
      exact orthonormal_invBasis3 (I := I) g basis htrace.orthonormal
    rw [normSq0S_identity_eq_sum_sq (I := I) g x 2 basis hinv Ric]
    rw [sum_fin_two_fun (F := fun s => (TensorField.Coordinates.component0S (I := I) basis Ric s) ^ 2)]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have h1 : TensorField.Coordinates.component0S (I := I) basis Ric
        (fun a : Fin 2 => if a = 0 then i else j) =
          ricciCompAt (I := I) basis Ric i j := rfl
    rw [h1, htrace.ricci_trace i j]
  rw [hRicNorm]
  simpa only [standardRmNormSq3] using hgen

variable [CompleteSpace E] [T2Space M]

theorem sqrt_normSq_metricRm04_le_ricci_three
    (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3) :
    Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g x 4 (metricRm04 g x)) ≤
      63 * Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g x 2 (metricRicci g x)) := by
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt g x hdim
  have ht := metricRiemannFromRicci3DTraceDataAt g x basis horth
  have hh := norm_bound_of_three_dimensional_trace g x _ _ _ basis ht
  rw [show -(metricRicciAt (I := I) (M := M) g x) =
      (-1 : ℝ) • metricRicciAt (I := I) (M := M) g x by rw [neg_one_smul],
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.sqrt_normSq0S_smul] at hh
  simpa only [metricRm04_apply, metricRicci_apply, abs_neg, abs_one, one_mul] using hh
end DifferentialGeometry.Geometry.Curvature
