module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace DifferentialGeometry.Analysis

theorem finrank_euclideanSpace_three :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by
  rw [finrank_euclideanSpace_fin]

end DifferentialGeometry.Analysis
