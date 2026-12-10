module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Spectrum.TailSummability
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Regularity.Chart
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Order.Notation

@[expose] public section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Counting




open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

def EigenvalueCountingBound (g : SmoothRiemannianMetric I M) (r s : ℕ) : Prop :=
  ∃ (q : ℕ) (A : ℝ), 0 ≤ A ∧
    ∃ count : ℝ → Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s),
      (∀ (Λ : ℝ) (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s),
        1 + TensorEigenIdx.lambda (I := I) (M := M) i < Λ → i ∈ count Λ) ∧
      (∀ Λ : ℝ, ((count Λ).card : ℝ) ≤ A * Λ ^ q)

omit [NeZero (Module.finrank ℝ E)] in
theorem eigenvalueTailSummable_of_countingBound
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h : EigenvalueCountingBound (I := I) (M := M) g r s) :
    Reconstruction.EigenvalueTailSummable (I := I) (M := M) g r s := by
  obtain ⟨q, A, hA, count, hcount_mem, hcount_card⟩ := h
  refine eigenvalueTailSummable_of_polynomial_counting_bound (I := I) (M := M) g r s q A hA
    (fun n => count ((2 : ℝ) ^ (n + 1))) ?_ ?_
  · intro n i hi
    exact hcount_mem ((2 : ℝ) ^ (n + 1)) i hi
  · intro n
    refine (hcount_card ((2 : ℝ) ^ (n + 1))).trans (le_of_eq ?_)
    congr 1
    rw [← pow_mul]

theorem spectralChartRegularity_of_countingBound
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h : EigenvalueCountingBound (I := I) (M := M) g r s) :
    Reconstruction.SpectralChartRegularity (I := I) (M := M) g r s :=
  Regularity.spectralChartRegularity_of_eigenvalueTailSummable (I := I) (M := M) g r s
    (eigenvalueTailSummable_of_countingBound (I := I) (M := M) g r s h)

theorem spectralSmoothRealizesAsSmooth_of_countingBound
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h : EigenvalueCountingBound (I := I) (M := M) g r s) :
    SpectralSmoothRealizesAsSmooth (I := I) (M := M) g r s :=
  Regularity.spectralSmoothRealizesAsSmooth_of_eigenvalueTailSummable (I := I) (M := M) g r s
    (eigenvalueTailSummable_of_countingBound (I := I) (M := M) g r s h)




end DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Counting

end
