import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.L2
import DifferentialGeometry.Analysis.Parabolic.Nemytskii

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {T : ℝ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace X] [NormedSpace ℝ Y] [CompleteSpace Y] in
theorem nemytskiiTame_time_bound
    (ι : X →L[ℝ] H) {N : X → Y} {K : ℝ≥0} {Minf Dinf : ℝ}
    (hMinf : 0 ≤ Minf) (hDinf : 0 ≤ Dinf)
    (htame : ∀ (x x' : X),
      ‖N x - N x'‖ ≤
        (K : ℝ) * ((1 + max ‖ι x‖ ‖ι x'‖) * ‖x - x'‖ + max ‖x‖ ‖x'‖ * ‖ι (x - x')‖))
    (u v : timeL2 X T) (w w' : timeL2 Y T)
    (hw : w =ᵐ[timeMeasure T] fun t => N (u t))
    (hw' : w' =ᵐ[timeMeasure T] fun t => N (v t))
    (huM : ∀ᵐ t ∂(timeMeasure T), ‖ι (u t)‖ ≤ Minf)
    (hvM : ∀ᵐ t ∂(timeMeasure T), ‖ι (v t)‖ ≤ Minf)
    (hdiff : ∀ᵐ t ∂(timeMeasure T), ‖ι (u t - v t)‖ ≤ Dinf) :
    ‖w - w'‖ ≤
      (K : ℝ) * (1 + Minf) * ‖u - v‖ + (K : ℝ) * Dinf * ‖u‖ + (K : ℝ) * Dinf * ‖v‖ := by
  exact DifferentialGeometry.Analysis.Parabolic.nemytskii_tame_time_bound
    ι hMinf hDinf htame u v w w' hw hw' huM hvM hdiff

omit [CompleteSpace X] [NormedSpace ℝ Y] [CompleteSpace Y] in
theorem nemytskiiTame_time_bound_L2
    (ι : X →L[ℝ] H) {N : X → Y} {K : ℝ≥0} {Minf Dinf M₂ : ℝ}
    (hMinf : 0 ≤ Minf) (hDinf : 0 ≤ Dinf)
    (htame : ∀ (x x' : X),
      ‖N x - N x'‖ ≤
        (K : ℝ) * ((1 + max ‖ι x‖ ‖ι x'‖) * ‖x - x'‖ + max ‖x‖ ‖x'‖ * ‖ι (x - x')‖))
    (u v : timeL2 X T) (w w' : timeL2 Y T)
    (hw : w =ᵐ[timeMeasure T] fun t => N (u t))
    (hw' : w' =ᵐ[timeMeasure T] fun t => N (v t))
    (huM : ∀ᵐ t ∂(timeMeasure T), ‖ι (u t)‖ ≤ Minf)
    (hvM : ∀ᵐ t ∂(timeMeasure T), ‖ι (v t)‖ ≤ Minf)
    (hdiff : ∀ᵐ t ∂(timeMeasure T), ‖ι (u t - v t)‖ ≤ Dinf)
    (hu2 : ‖u‖ ≤ M₂) (hv2 : ‖v‖ ≤ M₂) :
    ‖w - w'‖ ≤ (K : ℝ) * (1 + Minf) * ‖u - v‖ + 2 * ((K : ℝ) * Dinf * M₂) := by
  exact DifferentialGeometry.Analysis.Parabolic.nemytskii_tame_time_bound_L2
    ι hMinf hDinf htame u v w w' hw hw' huM hvM hdiff hu2 hv2

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
