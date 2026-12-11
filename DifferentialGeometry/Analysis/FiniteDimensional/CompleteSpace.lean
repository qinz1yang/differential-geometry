module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

public section

namespace DifferentialGeometry.Analysis

theorem completeSpace_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

end DifferentialGeometry.Analysis
