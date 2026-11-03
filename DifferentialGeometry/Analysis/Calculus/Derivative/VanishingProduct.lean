module

public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

namespace DifferentialGeometry.Analysis

open Filter

open scoped Topology

theorem hasDerivWithinAt_zero_of_vanishing_product
    {K : Set ℝ} {s : ℝ} {a c : ℝ → ℝ} {c' : ℝ}
    (ha0 : a s = 0) (hc0 : c s = 0)
    (ha : Tendsto a (𝓝[K] s) (𝓝 0))
    (hc : HasDerivWithinAt c c' K s) :
    HasDerivWithinAt (fun r : ℝ => a r * c r) 0 K s := by
  have hslope : Tendsto (slope c s) (𝓝[K \ {s}] s) (𝓝 c') :=
    hasDerivWithinAt_iff_tendsto_slope.mp hc
  have ha' : Tendsto a (𝓝[K \ {s}] s) (𝓝 0) :=
    ha.mono_left (nhdsWithin_mono s Set.sdiff_subset)
  have hmul : Tendsto (fun r : ℝ => a r * slope c s r)
      (𝓝[K \ {s}] s) (𝓝 (0 * c')) := ha'.mul hslope
  rw [zero_mul] at hmul
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine hmul.congr fun r => ?_
  rw [slope_def_field, slope_def_field, ha0, hc0]
  ring

end DifferentialGeometry.Analysis
