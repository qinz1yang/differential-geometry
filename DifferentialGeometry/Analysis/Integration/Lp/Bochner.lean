module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

namespace MemLp

theorem norm_toLp_le_of_ae_norm_le {α Z : Type*} [MeasurableSpace α]
    [NormedAddCommGroup Z] {μ : Measure α} [IsFiniteMeasure μ] {f : α → Z}
    (hf : MemLp f 2 μ)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) :
    ‖hf.toLp f‖ ≤ M * Real.sqrt (μ.real Set.univ) := by
  rw [Lp.norm_toLp]
  have hle := eLpNorm_le_of_ae_bound (μ := μ) (p := 2) hf.aestronglyMeasurable h
  refine le_trans (ENNReal.toReal_mono ?_ hle) ?_
  · exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ Set.univ))
      ENNReal.ofReal_ne_top
  · have hExp : ((2 : ℝ≥0∞).toReal)⁻¹ = (1 / 2 : ℝ) := by norm_num
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hM,
      measureReal_def, hExp, ← Real.sqrt_eq_rpow]
    exact le_of_eq (mul_comm _ _)

end MemLp

end MeasureTheory
