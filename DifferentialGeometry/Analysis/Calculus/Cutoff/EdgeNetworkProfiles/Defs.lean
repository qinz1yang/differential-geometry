module

public import DifferentialGeometry.Analysis.Calculus.Cutoff.IntervalProfiles

@[expose] public section

set_option autoImplicit false
open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis

noncomputable def edgeCoordinateProfile : ℝ → ℝ := intervalPlateauProfile (-9) (-8) 8 9
noncomputable def edgeHeightProfile : ℝ → ℝ := descendingIntervalProfile 8 9
noncomputable def jointHeightProfile : ℝ → ℝ := intervalPlateauProfile (1 / 5) (3 / 10) 8 9
noncomputable def edgeSumProfile (x : ℝ) : ℝ := 1 - descendingIntervalProfile (1 / 2) 1 x

end DifferentialGeometry.Analysis
