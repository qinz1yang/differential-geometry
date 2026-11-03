module

public import DifferentialGeometry.Analysis.Sobolev.Tools.Mollification.Basic
public import DifferentialGeometry.Analysis.Sobolev.Mollification.Lp

@[expose] public section

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise BigOperators

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem eLpNorm_mollifyEps_le
    {ε : ℝ} (hε : 0 < ε) {u : E → ℝ}
    (hu : MemLp u 2 (volume : Measure E)) :
    eLpNorm (mollifyEps (d := d) hε u) 2 (volume : Measure E) ≤
      eLpNorm u 2 (volume : Measure E) := by
  rw [show mollifyEps (d := d) hε u =
      (mollifierEps (d := d) hε ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
        (volume : Measure E)] u) from by
    funext x
    rw [mollifyEps_eq_convolution_swap, convolution_lsmul, convolution_lsmul_swap]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun t => mul_comm _ _))]
  exact eLpNorm_convolution_le_of_integral_eq_one
    (μ := (volume : Measure E)) (η := mollifierEps (d := d) hε) (u := u)
    (mollifierEps_continuous hε) (mollifierEps_compactSupport hε)
    (mollifierEps_nonneg hε) (mollifierEps_integral_eq_one hε) hu

end DifferentialGeometry.Analysis.Sobolev
