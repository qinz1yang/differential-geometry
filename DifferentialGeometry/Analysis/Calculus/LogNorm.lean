module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

noncomputable section

open InnerProductSpace

namespace DifferentialGeometry.Analysis

theorem hasFDerivAt_log_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z : E} (hz : z ≠ 0) :
    HasFDerivAt (fun x : E => Real.log ‖x‖) (((‖z‖ ^ 2)⁻¹ : ℝ) • innerSL ℝ z) z := by
  have hsq : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hl := ((hasFDerivAt_id z).norm_sq.log hsq).const_mul (1 / 2 : ℝ)
  have heq : (fun x : E => (1 / 2 : ℝ) * Real.log (‖x‖ ^ 2)) =
      (fun x : E => Real.log ‖x‖) := by
    funext x
    rw [Real.log_pow]
    ring
  simp only [id_eq] at hl
  rw [heq] at hl
  convert! hl using 1
  ext v
  simp [innerSL_apply_apply]
  ring

end DifferentialGeometry.Analysis
