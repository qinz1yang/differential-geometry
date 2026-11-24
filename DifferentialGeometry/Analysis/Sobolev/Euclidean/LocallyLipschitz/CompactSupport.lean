module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.LipschitzW1

@[expose] public section

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

open scoped NNReal

variable {d : ℕ}

theorem exists_lipschitzWith_of_locallyLipschitz_hasCompactSupport
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : LocallyLipschitz u) (huc : HasCompactSupport u) :
    ∃ C : ℝ≥0, LipschitzWith C u :=
  DifferentialGeometry.exists_lipschitzWith_of_locallyLipschitz_of_hasCompactSupport hu huc

end DifferentialGeometry.Analysis.Sobolev.Euclidean
