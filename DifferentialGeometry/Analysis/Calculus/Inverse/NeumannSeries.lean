module

public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

noncomputable section

namespace DifferentialGeometry
namespace Analysis
namespace Calculus

theorem norm_inverse_one_add_sub_one_le
    {R : Type*} [NormedRing R] [CompleteSpace R]
    (B : R) (h1 : ‖(1 : R)‖ ≤ 1)
    (hB : ‖B‖ ≤ (1 : ℝ) / 2) :
    ‖Ring.inverse (1 + B) - 1‖ ≤ 2 * ‖B‖ := by
  have hB0 : 0 ≤ ‖B‖ := norm_nonneg _
  have hlt : ‖B‖ < 1 := hB.trans_lt (by norm_num)
  have hneg : ‖-B‖ < 1 := by
    simpa only [norm_neg] using hlt
  have hu : IsUnit (1 + B) := by
    have h := isUnit_one_sub_of_norm_lt_one (x := -B) hneg
    simpa only [sub_neg_eq_add] using h
  have hinv :
      ‖Ring.inverse (1 + B)‖ ≤ (1 - ‖B‖)⁻¹ := by
    have hseries := tsum_geometric_le_of_norm_lt_one (-B) hneg
    rw [geom_series_eq_inverse (-B) hneg] at hseries
    have hseries' :
        ‖Ring.inverse (1 + B)‖ ≤
          ‖(1 : R)‖ - 1 + (1 - ‖B‖)⁻¹ := by
      simpa only [sub_neg_eq_add, norm_neg] using hseries
    exact hseries'.trans (by linarith)
  have hden : 0 < 1 - ‖B‖ := by
    linarith
  have hinv2 : (1 - ‖B‖)⁻¹ ≤ 2 := by
    have h : (1 : ℝ) * (1 - ‖B‖)⁻¹ ≤ 2 := by
      rw [mul_inv_le_iff₀ hden]
      linarith
    simpa only [one_mul] using h
  have hcorr :
      Ring.inverse (1 + B) - 1 =
        -(Ring.inverse (1 + B) * B) := by
    calc
      _ = Ring.inverse (1 + B) -
          Ring.inverse (1 + B) * (1 + B) := by
            rw [Ring.inverse_mul_cancel (1 + B) hu]
      _ = _ := by noncomm_ring
  rw [hcorr, norm_neg]
  calc
    ‖Ring.inverse (1 + B) * B‖ ≤
        ‖Ring.inverse (1 + B)‖ * ‖B‖ :=
      norm_mul_le _ _
    _ ≤ (1 - ‖B‖)⁻¹ * ‖B‖ :=
      mul_le_mul_of_nonneg_right hinv hB0
    _ ≤ 2 * ‖B‖ :=
      mul_le_mul_of_nonneg_right hinv2 hB0

end Calculus
end Analysis
end DifferentialGeometry

end
