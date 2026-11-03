module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

theorem liftSecondOrderNonlinearity_inclusion
    {H1 H2 H3 H4 : Type*}
    [NormedAddCommGroup H1] [NormedSpace ℝ H1]
    [NormedAddCommGroup H2] [NormedSpace ℝ H2]
    [NormedAddCommGroup H3] [NormedSpace ℝ H3]
    [NormedAddCommGroup H4] [NormedSpace ℝ H4]
    (i21 : H2 →L[ℝ] H1) (i32 : H3 →L[ℝ] H2) (i43 : H4 →L[ℝ] H3)
    (A2Hi : H2 → H4 → H2) (A2Lo : H2 → H3 → H1)
    (FHi : H3 → H3 → H2) (FLo : H3 → H2 → H1)
    (statHi : H2) (statLo : H1)
    (hstat : i21 statHi = statLo)
    (w : H2) (u : H3) (rHi : H4) (rLo : H3)
    (hA2 : i21 (A2Hi w rHi) = A2Lo w (i43 rHi))
    (hF : i21 (FHi u rLo) = FLo u (i32 rLo))
    (hrad : i43 rHi = rLo) :
    i21 (statHi + A2Hi w rHi + FHi u rLo) =
      statLo + A2Lo w rLo + FLo u (i32 rLo) := by
  rw [map_add, map_add, hstat, hA2, hrad, hF]

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
