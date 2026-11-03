module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Module.RCLike.Basic

@[expose] public section

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem abs_bilin_apply_le_of_abs_apply_self_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (D : V →L[ℝ] V →L[ℝ] ℝ)
    (hD : ∀ v w, D v w = D w v) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u, |D u u| ≤ c * ‖u‖ ^ 2) :
    ∀ v w, |D v w| ≤ c * ‖v‖ * ‖w‖ := by
  have hc0 : 0 ≤ c := hc
  have hAM : ∀ v w, |D v w| ≤ c / 2 * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
    intro v w
    have hpol : (4 : ℝ) * D v w = D (v + w) (v + w) - D (v - w) (v - w) := by
      simp only [map_add, map_sub, add_apply, sub_apply, hD w v]
      ring
    have hpar : ‖v + w‖ ^ 2 + ‖v - w‖ ^ 2 = 2 * ‖v‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real]
      ring
    have h1 := h (v + w)
    have h2 := h (v - w)
    have h4 : (4 : ℝ) * |D v w| ≤ c * (2 * ‖v‖ ^ 2 + 2 * ‖w‖ ^ 2) := by
      have hstep : |(4 : ℝ) * D v w| ≤ c * ‖v + w‖ ^ 2 + c * ‖v - w‖ ^ 2 := by
        rw [hpol, abs_le]
        constructor <;> linarith [abs_le.mp h1, abs_le.mp h2]
      rw [abs_mul, show |(4 : ℝ)| = 4 from by norm_num, ← mul_add] at hstep
      calc
        (4 : ℝ) * |D v w| ≤ c * (‖v + w‖ ^ 2 + ‖v - w‖ ^ 2) := hstep
        _ = c * (2 * ‖v‖ ^ 2 + 2 * ‖w‖ ^ 2) := by rw [hpar]
    linarith
  intro v w
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set a := ‖v‖ with ha
  set b := ‖w‖ with hb
  have ha0 : 0 < a := by simpa [ha] using hv0
  have hb0 : 0 < b := by simpa [hb] using hw0
  have hna : ‖(a⁻¹ : ℝ) • v‖ = 1 := by
    simpa [a] using norm_smul_inv_norm (𝕜 := ℝ) hv
  have hnb : ‖(b⁻¹ : ℝ) • w‖ = 1 := by
    simpa [b] using norm_smul_inv_norm (𝕜 := ℝ) hw
  have hDscale : D ((a⁻¹ : ℝ) • v) ((b⁻¹ : ℝ) • w) =
      a⁻¹ * b⁻¹ * D v w := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hAMs := hAM ((a⁻¹ : ℝ) • v) ((b⁻¹ : ℝ) • w)
  rw [hna, hnb, hDscale, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < a⁻¹),
    abs_of_pos (by positivity : (0 : ℝ) < b⁻¹)] at hAMs
  have hAMs' : a⁻¹ * b⁻¹ * |D v w| ≤ c := by
    have hcc : c / 2 * (1 ^ 2 + 1 ^ 2) = c := by ring
    rw [hcc] at hAMs
    exact hAMs
  have hid : a * b * (a⁻¹ * b⁻¹) = 1 := by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ ha0.ne', mul_inv_cancel₀ hb0.ne', one_mul]
  calc
    |D v w| = a * b * (a⁻¹ * b⁻¹) * |D v w| := by rw [hid, one_mul]
    _ = a * b * (a⁻¹ * b⁻¹ * |D v w|) := by ring
    _ ≤ a * b * c := mul_le_mul_of_nonneg_left hAMs' (by positivity)
    _ = c * ‖v‖ * ‖w‖ := by rw [ha, hb]; ring

end DifferentialGeometry.Analysis.InnerProductSpace
