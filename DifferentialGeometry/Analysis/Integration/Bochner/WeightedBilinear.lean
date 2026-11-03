module

public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.L2

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace MeasureTheory

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

theorem norm_integral_weighted_bilinear_le
    {Y Z : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {T : ℝ} (u : timeL2 Y T)
    (B : ℝ → Y →L[ℝ] Z →L[ℝ] ℝ)
    (hB : ∀ y z, AEStronglyMeasurable (fun t => B t y z) (timeMeasure T))
    {C : ℝ} (hC : ∀ᵐ t ∂(timeMeasure T), ‖B t‖ ≤ C)
    (c : ℝ → ℝ) (hc : AEStronglyMeasurable c (timeMeasure T))
    {K : ℝ} (hK : ∀ᵐ t ∂(timeMeasure T), ‖c t‖ ≤ K)
    (z : Z) :
    ‖∫ t in Icc (0 : ℝ) T, c t * B t (u t) z‖ ≤
      max 0 K * max 0 C * Real.sqrt T * ‖u‖ * ‖z‖ := by
  have hint := integrable_weighted_bilinear_of_apply_aestronglyMeasurable
    u B hB hC c hc hK z
  have hmajor : Integrable
      (fun t => max 0 K * max 0 C * ‖u t‖ * ‖z‖) (timeMeasure T) :=
    (((DifferentialGeometry.Analysis.Parabolic.TimeSobolev.integrable u).norm.const_mul
      (max 0 K * max 0 C)).mul_const ‖z‖)
  have hpoint : ∀ᵐ t ∂(timeMeasure T),
      ‖c t * B t (u t) z‖ ≤
        max 0 K * max 0 C * ‖u t‖ * ‖z‖ := by
    filter_upwards [hC, hK] with t hBt hct
    calc
      ‖c t * B t (u t) z‖ = ‖c t‖ * ‖B t (u t) z‖ := norm_mul _ _
      _ ≤ ‖c t‖ * (‖B t‖ * (‖u t‖ * ‖z‖)) := by
        gcongr
        calc
          ‖B t (u t) z‖ ≤ ‖B t (u t)‖ * ‖z‖ := (B t (u t)).le_opNorm z
          _ ≤ (‖B t‖ * ‖u t‖) * ‖z‖ := by
            gcongr
            exact (B t).le_opNorm (u t)
          _ = ‖B t‖ * (‖u t‖ * ‖z‖) := by ring
      _ ≤ max 0 K * (max 0 C * (‖u t‖ * ‖z‖)) := by
        gcongr
        · exact hct.trans (le_max_right 0 K)
        · exact hBt.trans (le_max_right 0 C)
      _ = max 0 K * max 0 C * ‖u t‖ * ‖z‖ := by ring
  change ‖∫ t, c t * B t (u t) z ∂(timeMeasure T)‖ ≤ _
  calc
    ‖∫ t, c t * B t (u t) z ∂(timeMeasure T)‖ ≤
        ∫ t, ‖c t * B t (u t) z‖ ∂(timeMeasure T) :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t, max 0 K * max 0 C * ‖u t‖ * ‖z‖ ∂(timeMeasure T) :=
      integral_mono_ae hint.norm hmajor hpoint
    _ = max 0 K * max 0 C * (∫ t, ‖u t‖ ∂(timeMeasure T)) * ‖z‖ := by
      rw [integral_mul_const, integral_const_mul]
    _ ≤ max 0 K * max 0 C * (Real.sqrt T * ‖u‖) * ‖z‖ := by
      gcongr
      exact DifferentialGeometry.Analysis.Parabolic.TimeSobolev.integral_norm_le u
    _ = max 0 K * max 0 C * Real.sqrt T * ‖u‖ * ‖z‖ := by ring

end MeasureTheory
