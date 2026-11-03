module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {X Y Z : Type*} [NormedAddCommGroup X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem memLp_clm_of_affine_norm_le
    (u : Lp X 2 μ) (A : α → Y →L[ℝ] Z) (hA : AEStronglyMeasurable A μ)
    {L Z0 : ℝ} (hL : 0 ≤ L) (hZ0 : 0 ≤ Z0)
    (hbound : ∀ᵐ t ∂μ, ‖A t‖ ≤ Z0 + L * ‖u t‖) :
    ∃ h : MemLp A 2 μ,
      ‖h.toLp A‖ ≤ L * ‖u‖ + Real.sqrt (μ.real Set.univ) * Z0 := by
  let U : α → ℝ := fun t => ‖(u : α → X) t‖
  let C : α → ℝ := fun _ => Z0
  have hU : MemLp U 2 μ := by
    simpa only [U] using (Lp.memLp u).norm
  have hC : MemLp C 2 μ := by
    simpa only [C] using (memLp_const (μ := μ) Z0)
  have hCU : MemLp (C + L • U) 2 μ :=
    hC.add (hU.const_smul L)
  have hmajor : ∀ᵐ t ∂μ, ‖A t‖ ≤ ‖(C + L • U) t‖ := by
    filter_upwards [hbound] with t ht
    have hnonneg : 0 ≤ Z0 + L * ‖u t‖ :=
      add_nonneg hZ0 (mul_nonneg hL (norm_nonneg _))
    simpa only [C, U, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_of_nonneg hnonneg] using ht
  let hmem : MemLp A 2 μ := hCU.mono hA hmajor
  refine ⟨hmem, ?_⟩
  have hdom :
      ∀ᵐ t ∂μ, ‖(hmem.toLp A) t‖ ≤ ‖(hCU.toLp (C + L • U)) t‖ := by
    filter_upwards [hmem.coeFn_toLp, hCU.coeFn_toLp, hmajor] with t hAt hCUt ht
    simpa only [hAt, hCUt] using ht
  have hCnorm : ‖hC.toLp C‖ ≤ Real.sqrt (μ.real Set.univ) * Z0 := by
    change ‖Lp.const 2 μ Z0‖ ≤ Real.sqrt (μ.real Set.univ) * Z0
    rw [Real.sqrt_eq_rpow, mul_comm]
    have h := Lp.norm_const_le (p := 2) (μ := μ) (c := Z0)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hZ0,
      show (1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num] using h
  have hUnorm : ‖hU.toLp U‖ = ‖u‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    simpa only [U] using congrArg ENNReal.toReal
      (eLpNorm_norm (p := (2 : ℝ≥0∞)) (μ := μ)
        (u : α → X) (Lp.aestronglyMeasurable u))
  calc
    ‖hmem.toLp A‖ ≤ ‖hCU.toLp (C + L • U)‖ :=
      Lp.norm_le_norm_of_ae_le hdom
    _ = ‖hC.toLp C + L • hU.toLp U‖ := by
      rw [hC.toLp_add (hU.const_smul L), hU.toLp_const_smul]
    _ ≤ ‖hC.toLp C‖ + L * ‖hU.toLp U‖ := by
      calc
        ‖hC.toLp C + L • hU.toLp U‖ ≤ ‖hC.toLp C‖ + ‖L • hU.toLp U‖ :=
          norm_add_le _ _
        _ = ‖hC.toLp C‖ + L * ‖hU.toLp U‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hL]
    _ ≤ Real.sqrt (μ.real Set.univ) * Z0 + L * ‖u‖ := by
      exact add_le_add hCnorm (mul_le_mul_of_nonneg_left (le_of_eq hUnorm) hL)
    _ = L * ‖u‖ + Real.sqrt (μ.real Set.univ) * Z0 := by ring

end MeasureTheory
