module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section

open MeasureTheory

namespace DifferentialGeometry
namespace Analysis

theorem integral_mul_sq_sub_average
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (w v : X → ℝ)
    (hw : Integrable w μ)
    (hwv : Integrable (fun x => w x * v x) μ)
    (hwv2 : Integrable (fun x => w x * v x ^ 2) μ)
    (hmass : ∫ x, w x ∂μ ≠ 0) :
    ∫ x, w x * (v x - (∫ y, w y * v y ∂μ) / (∫ y, w y ∂μ)) ^ 2 ∂μ =
      (∫ x, w x * v x ^ 2 ∂μ) -
        (∫ x, w x * v x ∂μ) ^ 2 / (∫ x, w x ∂μ) := by
  let A := (∫ x, w x * v x ∂μ) / (∫ x, w x ∂μ)
  have hpointwise : (fun x => w x * (v x - A) ^ 2) =
      (fun x => w x * v x ^ 2 -
        2 * A * (w x * v x) + A ^ 2 * w x) := by
    funext x
    ring
  rw [show (∫ x, w x * v x ∂μ) / (∫ x, w x ∂μ) = A from rfl, hpointwise]
  calc
    _ = (∫ x, w x * v x ^ 2 - 2 * A * (w x * v x) ∂μ) +
        ∫ x, A ^ 2 * w x ∂μ :=
      integral_add (hwv2.sub (hwv.const_mul (2 * A))) (hw.const_mul (A ^ 2))
    _ = ((∫ x, w x * v x ^ 2 ∂μ) -
          ∫ x, 2 * A * (w x * v x) ∂μ) +
        ∫ x, A ^ 2 * w x ∂μ := by
      rw [integral_sub hwv2 (hwv.const_mul (2 * A))]
    _ = _ := by
      rw [integral_const_mul, integral_const_mul]
      rw [show A = (∫ x, w x * v x ∂μ) / (∫ x, w x ∂μ) from rfl]
      field_simp [hmass]
      ring

end Analysis
end DifferentialGeometry

end
