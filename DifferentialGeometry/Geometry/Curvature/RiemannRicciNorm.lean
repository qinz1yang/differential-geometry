import DifferentialGeometry.Geometry.Connection.MetricTrace.NormBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.Evolution.Solution
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling
import DifferentialGeometry.Analysis.TimeInterval
import DifferentialGeometry.Geometry.Curvature.Components.Basic
import DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra.Curvature
import DifferentialGeometry.Geometry.Curvature.DimensionThree.Reconstruction.RicciControlsRiemann
import DifferentialGeometry.Geometry.Curvature.DimensionThree.Reconstruction.RiemannFromRicci
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Curvature.Riemann.Tensor
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.Riemannian
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import DifferentialGeometry.Geometry.Curvature.DimensionThree.RiemannRicciNorm

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Curvature
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem sum_fin_two_arrow {Idx : Type*} [Fintype Idx] {α : Type*}
    [AddCommMonoid α] (F : (Fin 2 → Idx) → α) :
    (∑ s : Fin 2 → Idx, F s) =
      ∑ i : Idx, ∑ j : Idx,
        F (fun a : Fin 2 => if a = 0 then i else j) := by
  classical
  rw [Fintype.sum_equiv (finTwoArrowEquiv Idx) F
    (fun p : Idx × Idx => F (fun a : Fin 2 => if a = 0 then p.1 else p.2))]
  · rw [Fintype.sum_prod_type]
  · intro s
    congr 1
    funext a
    fin_cases a <;> simp [finTwoArrowEquiv]

private theorem norm_bound_of_three_dimensional_trace
    (g : SmoothRiemannianMetric I M) (x : M)
    (Ric : Tensor02At (I := I) (M := M) x) (scalar : ℝ)
    (Rm : Tensor04At (I := I) (M := M) x)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (htrace : RiemannFromRicci3DTraceDataAt g Ric scalar Rm basis) :
    Real.sqrt (normSq0S g x 4 Rm) ≤ 63 * Real.sqrt (normSq0S g x 2 Ric) := by
  have hgen := norm_rm_le_ricci_of_finrank_three htrace.curvature_symmetries
  rw [normSq0S_four_eq_standardRmNormSq3 (I := I) htrace.orthonormal]
  have hRicNorm : normSq0S (I := I) g x 2 Ric =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (standardRicci3 (standardRmCompAt (I := I) basis Rm) i j) ^ 2 := by
    have hinv : MetricInverseInBasis (I := I) g x basis
        (identityInvMetric (Idx := Fin 3)) := by
      have he : (identityInvMetric : Fin 3 → Fin 3 → ℝ) = delta3 := by
        funext i j
        simp only [identityInvMetric, diagonalInvMetric, delta3]
      rw [he]
      exact orthonormal_invBasis3 (I := I) g basis htrace.orthonormal
    rw [normSq0S_identity_eq_sum_sq (I := I) g x 2 basis hinv Ric]
    rw [sum_fin_two_arrow (F := fun s => (component0S (I := I) basis Ric s) ^ 2)]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have h1 : component0S (I := I) basis Ric
        (fun a : Fin 2 => if a = 0 then i else j) =
          ricciCompAt (I := I) basis Ric i j := rfl
    rw [h1, htrace.ricci_trace i j]
  rw [hRicNorm]
  simpa only [standardRmNormSq3] using hgen

variable [CompleteSpace E] [T2Space M]

theorem sqrt_normSq_metricRm04_le_ricci_three
    (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3) :
    Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤
      63 * Real.sqrt (normSq0S g x 2 (metricRicci g x)) := by
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt g x hdim
  let S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 0 le_rfl) :=
    { base := { metric := fun _ => g } }
  have ht := riemann_from_ricci_trace S (t := 0) horth
  have hh := norm_bound_of_three_dimensional_trace g x _ _ _ basis ht
  change Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤
    63 * Real.sqrt (normSq0S g x 2 (-(metricRicci g x))) at hh
  rw [show -(metricRicci g x) = (-1 : ℝ) • metricRicci g x by rw [neg_one_smul],
    sqrt_normSq0S_smul] at hh
  simpa only [abs_neg, abs_one, one_mul] using hh
end DifferentialGeometry.Geometry.Curvature
