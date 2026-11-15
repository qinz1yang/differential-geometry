module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.Cayley

@[expose] public section

noncomputable section

open scoped ContDiff

namespace Complex

def cayleyInv (w : ℂ) : ℂ := (1 - I * w) / (w - I)

theorem cayleyInv_cayley {Z : ℂ} (hZ : Z + I ≠ 0) : cayleyInv (cay Z) = Z := by
  unfold cayleyInv cay
  have hn : 1 - I * ((I * Z + 1) / (Z + I)) = 2 * Z / (Z + I) := by
    rw [eq_div_iff hZ, sub_mul, mul_assoc, div_mul_cancel₀ _ hZ]
    linear_combination (-Z) * I_sq
  have hd : (I * Z + 1) / (Z + I) - I = 2 / (Z + I) := by
    rw [eq_div_iff hZ, sub_mul, div_mul_cancel₀ _ hZ]
    linear_combination (-1 : ℂ) * I_sq
  rw [hn, hd, div_div_div_cancel_right₀ hZ]
  ring

theorem cayley_cayleyInv {w : ℂ} (hw : w ≠ I) : cay (cayleyInv w) = w := by
  have h1 : w - I ≠ 0 := sub_ne_zero.mpr hw
  unfold cay cayleyInv
  have hn : I * ((1 - I * w) / (w - I)) + 1 = 2 * w / (w - I) := by
    rw [eq_div_iff h1, add_mul, mul_assoc, div_mul_cancel₀ _ h1]
    linear_combination (-w) * I_sq
  have hd : (1 - I * w) / (w - I) + I = 2 / (w - I) := by
    rw [eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1]
    linear_combination (-1 : ℂ) * I_sq
  rw [hn, hd, div_div_div_cancel_right₀ h1]
  ring

theorem cayleyInv_im {w : ℂ} (hw : w ≠ I) :
    (cayleyInv w).im = (1 - normSq w) / normSq (w - I) := by
  have hn : normSq (w - I) ≠ 0 := (normSq_pos.mpr (sub_ne_zero.mpr hw)).ne'
  unfold cayleyInv
  rw [div_eq_mul_inv, mul_im, inv_re, inv_im]
  simp only [sub_re, sub_im, one_re, one_im, mul_re, mul_im, I_re, I_im, normSq_apply]
  field_simp
  ring

theorem cayleyInv_im_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (cayleyInv w).im := by
  have hwI : w ≠ I := by
    rintro rfl
    simp at hw
  rw [cayleyInv_im hwI]
  have h1 : normSq w < 1 := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  exact div_pos (by linarith) (normSq_pos.mpr (sub_ne_zero.mpr hwI))

theorem contDiffAt_cayleyInv {w : ℂ} (hw : w ≠ I) : ContDiffAt ℝ ∞ cayleyInv w := by
  have h1 : ContDiffAt ℝ ∞ (fun u : ℂ => 1 - I * u) w :=
    contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
  have h2 : ContDiffAt ℝ ∞ (fun u : ℂ => u - I) w := contDiffAt_id.sub contDiffAt_const
  have h := h1.mul (h2.inv (sub_ne_zero.mpr hw))
  have e : cayleyInv = fun u : ℂ => (1 - I * u) * (u - I)⁻¹ :=
    funext fun u => div_eq_mul_inv _ _
  rw [e]
  exact h

end Complex

end
