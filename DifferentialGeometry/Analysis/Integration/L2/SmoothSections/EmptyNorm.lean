module

public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.PreHilbert

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry
namespace Integral
namespace L2
namespace SmoothCcTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem norm_eq_zero_of_isEmpty [hM : IsEmpty M] (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (V : SmoothCcTensor g r s) : ‖V‖ = 0 := by
  rw [SmoothCcTensor.norm_def, tensorL2Norm_def, tensorL2Inner,
    MeasureTheory.integral_of_isEmpty, Real.sqrt_zero]

end SmoothCcTensor
end L2
end Integral
end DifferentialGeometry
