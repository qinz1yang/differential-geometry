module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section

open MeasureTheory

namespace DifferentialGeometry.Analysis.Integration.Measure

variable {X : Type*} [MeasurableSpace X]

private theorem mul_sub_center_lower_bound_pointwise
    {d h K H : ℝ} (hK : 0 < K) (hh : |h| ≤ H) :
    -(1 / (4 * K)) * d ^ 2 - K * H ^ 2 ≤ h * d := by
  have hh_bounds := abs_le.mp hh
  have hh_sq : h ^ 2 ≤ H ^ 2 := by nlinarith
  have hsquare : 0 ≤ (d + 2 * K * h) ^ 2 := sq_nonneg _
  have hraw : -d ^ 2 - 4 * K ^ 2 * H ^ 2 ≤ 4 * K * (h * d) := by
    nlinarith
  have hden : 0 < 4 * K := mul_pos (by norm_num) hK
  calc
    -(1 / (4 * K)) * d ^ 2 - K * H ^ 2 =
        (-d ^ 2 - 4 * K ^ 2 * H ^ 2) / (4 * K) := by
          field_simp [hK.ne']
    _ ≤ (4 * K * (h * d)) / (4 * K) :=
      (div_le_div_iff_of_pos_right hden).mpr hraw
    _ = h * d := by field_simp [hK.ne']

theorem integral_mul_sub_center_lower_bound
    (mu : Measure X) (w u h : X → ℝ) (c : ℝ) {K H : ℝ}
    (hK : 0 < K) (hw : ∀ x, 0 ≤ w x) (hh : ∀ x, |h x| ≤ H)
    (hdev : Integrable (fun x => w x * (u x - c) ^ 2) mu)
    (hweight : Integrable w mu)
    (hright : Integrable (fun x => w x * h x * (u x - c)) mu) :
    -(1 / (4 * K)) * (∫ x, w x * (u x - c) ^ 2 ∂mu) -
        K * H ^ 2 * (∫ x, w x ∂mu) ≤
      ∫ x, w x * h x * (u x - c) ∂mu := by
  have hleft : Integrable
      (fun x => w x * (-(1 / (4 * K)) * (u x - c) ^ 2 - K * H ^ 2)) mu := by
    refine ((hdev.const_mul (-(1 / (4 * K)))).add
      (hweight.const_mul (-(K * H ^ 2)))).congr (ae_of_all mu fun x => ?_)
    simp only [Pi.add_apply]
    ring
  have hpoint : ∀ᵐ x ∂mu,
      w x * (-(1 / (4 * K)) * (u x - c) ^ 2 - K * H ^ 2) ≤
        w x * h x * (u x - c) := by
    filter_upwards [] with x
    have hscalar := mul_sub_center_lower_bound_pointwise
      (d := u x - c) (h := h x) hK (hh x)
    have hmul := mul_le_mul_of_nonneg_left hscalar (hw x)
    calc
      w x * (-(1 / (4 * K)) * (u x - c) ^ 2 - K * H ^ 2) ≤
          w x * (h x * (u x - c)) := hmul
      _ = w x * h x * (u x - c) := by ring
  have hmono := integral_mono_ae hleft hright hpoint
  have hleft_eq :
      (∫ x, w x * (-(1 / (4 * K)) * (u x - c) ^ 2 - K * H ^ 2) ∂mu) =
        -(1 / (4 * K)) * (∫ x, w x * (u x - c) ^ 2 ∂mu) -
          K * H ^ 2 * (∫ x, w x ∂mu) := by
    calc
      _ = ∫ x, (-(1 / (4 * K))) * (w x * (u x - c) ^ 2) +
            (-(K * H ^ 2)) * w x ∂mu := by
              apply integral_congr_ae
              filter_upwards [] with x
              ring
      _ = _ := by
        rw [integral_add (hdev.const_mul _) (hweight.const_mul _),
          integral_const_mul, integral_const_mul]
        ring
  rw [hleft_eq] at hmono
  exact hmono

end DifferentialGeometry.Analysis.Integration.Measure
