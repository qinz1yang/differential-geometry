module

public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.PreHilbert
public import DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormIdentity

public section

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Integration.L2.Tensor

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_nonneg)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [SigmaCompactSpace M]

theorem tensorL2Norm_le_of_fibreNormSq_le {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (S : SmoothCcTensor g r s) {K : ℝ} (hK : 0 ≤ K)
    (hS : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g r s x (S.toSection x) ≤ K ^ 2) :
    ‖S‖ ≤ K *
      Real.sqrt ((riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ) := by
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have hvol : 0 ≤ (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ :=
    ENNReal.toReal_nonneg
  have hsq : ‖S‖ ^ 2 =
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g r s x (S.toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    rw [SmoothCcTensor.norm_def S]
    exact tensorL2Norm_sq_eq_integral_riemannianFiberNormSq (I := I) (M := M) g r s
      (fun x => S.toSection x)
  have hint : ∫ x, riemannianFiberNormSq (I := I) (M := M) g r s x (S.toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
      (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ * K ^ 2 := by
    have hle := MeasureTheory.integral_mono_of_nonneg
      (μ := riemannianVolumeMeasure (I := I) (M := M) g)
      (f := fun x => riemannianFiberNormSq (I := I) (M := M) g r s x (S.toSection x))
      (g := fun _ : M => K ^ 2)
      (Filter.Eventually.of_forall
        (fun x => riemannianFiberNormSq_nonneg (I := I) (M := M) g r s x _))
      (MeasureTheory.integrable_const _)
      (Filter.Eventually.of_forall hS)
    simpa only [MeasureTheory.integral_const, smul_eq_mul] using hle
  have hfinal : ‖S‖ ^ 2 ≤
      (K * Real.sqrt ((riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ)) ^ 2 := by
    rw [hsq, mul_pow, Real.sq_sqrt hvol, mul_comm (K ^ 2)]
    exact hint
  have hsqrt := Real.sqrt_le_sqrt hfinal
  rwa [Real.sqrt_sq (norm_nonneg S),
    Real.sqrt_sq (mul_nonneg hK (Real.sqrt_nonneg _))] at hsqrt

end DifferentialGeometry.Analysis.Integration.L2.Tensor
