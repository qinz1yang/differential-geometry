module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.Estimates

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
theorem integral_norm_duhamel_solution_sq_le
    {g : SmoothRiemannianMetric I M} {a T : ℝ} (hT : 0 < T)
    (f : timeL2 (TensorHs (I := I) (M := M) g 0 2 a) T) :
    ∫ t, ‖maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT
        (0 : TensorHs (I := I) (M := M) g 0 2 (a + 2)) f t‖ ^ 2 ∂(timeMeasure T) ≤
      ((1 + T) * ‖f‖) ^ 2 := by
  let fld : timeL2 (TensorHs (I := I) (M := M) g 0 2 (a + 2)) T :=
    maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT
      (0 : TensorHs (I := I) (M := M) g 0 2 (a + 2)) f
  have hint : ∫ t, ‖fld t‖ ^ 2 ∂(timeMeasure T) = ‖fld‖ ^ 2 :=
    (norm_sq_eq_integral fld).symm
  have hle : ‖fld‖ ≤ (1 + T) * ‖f‖ :=
    norm_maximalRegularityDuhamelSolutionField_zero_le (I := I) (M := M) (g₀ := g) hT f
  change ∫ t, ‖fld t‖ ^ 2 ∂(timeMeasure T) ≤ ((1 + T) * ‖f‖) ^ 2
  rw [hint]
  nlinarith [norm_nonneg fld, hle]

end DifferentialGeometry.Analysis.Parabolic
