module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option autoImplicit false

open Function

namespace DifferentialGeometry.Analysis

theorem injective_fderiv_id {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    Injective (fderiv ℝ (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) x) := by
  rw [fderiv_id]
  exact fun _ _ h => h

end DifferentialGeometry.Analysis
