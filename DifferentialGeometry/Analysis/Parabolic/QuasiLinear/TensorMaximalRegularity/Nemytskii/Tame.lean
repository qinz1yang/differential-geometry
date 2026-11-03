module

public import DifferentialGeometry.Analysis.Integration.Lp.Bilinear

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {T : ℝ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
