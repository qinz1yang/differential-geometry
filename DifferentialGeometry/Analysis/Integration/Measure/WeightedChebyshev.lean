module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace MeasureTheory

theorem sq_mul_measure_superlevel_mul_le_integral {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (w u : X → ℝ) {c r level : ℝ} (hr : 0 ≤ r)
    (hwmeas : Measurable w) (hw : ∀ x, 0 ≤ w x) (hlevel : c + r ≤ level)
    (humeas : Measurable u)
    (hint : Integrable (fun x => w x * (u x - c) ^ 2) mu) :
    r ^ 2 * ∫ x in {x | level < u x}, w x ∂mu ≤
      ∫ x, w x * (u x - c) ^ 2 ∂mu := by
  let S : Set X := {x | level < u x}
  have hS : MeasurableSet S := measurableSet_lt measurable_const humeas
  have hpoint : ∀ x ∈ S, r ^ 2 * w x ≤ w x * (u x - c) ^ 2 := by
    intro x hx
    have hdiff : r ≤ u x - c := by
      change level < u x at hx
      linarith
    have hsq : r ^ 2 ≤ (u x - c) ^ 2 :=
      (sq_le_sq₀ hr (hr.trans hdiff)).2 hdiff
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hsq (hw x)
  have hleft_int : IntegrableOn (fun x => r ^ 2 * w x) S mu := by
    apply Integrable.mono' hint.integrableOn
    · exact (hwmeas.const_mul (r ^ 2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hS] with x hx
      calc
        ‖r ^ 2 * w x‖ = r ^ 2 * w x :=
          Real.norm_of_nonneg (mul_nonneg (sq_nonneg r) (hw x))
        _ ≤ w x * (u x - c) ^ 2 := hpoint x hx
  calc
    r ^ 2 * ∫ x in S, w x ∂mu = ∫ x in S, r ^ 2 * w x ∂mu := by
      rw [integral_const_mul]
    _ ≤ ∫ x in S, w x * (u x - c) ^ 2 ∂mu :=
      setIntegral_mono_on hleft_int hint.integrableOn hS hpoint
    _ ≤ ∫ x, w x * (u x - c) ^ 2 ∂mu :=
      setIntegral_le_integral hint
        (ae_of_all _ fun x => mul_nonneg (hw x) (sq_nonneg _))

end MeasureTheory
