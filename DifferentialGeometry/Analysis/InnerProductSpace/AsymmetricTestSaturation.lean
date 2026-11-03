module

public import DifferentialGeometry.Analysis.InnerProductSpace.DirectionalSaturation

@[expose] public section

set_option autoImplicit false

open scoped InnerProductSpace

namespace ContinuousLinearMap

theorem saturation_of_test_gain {α G ℓ ℓ₀ ς e : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ ≤ ℓ) (he : 0 ≤ e)
    (htest : |α - G / ℓ| ≤ ς) (hgain : ℓ - e ≤ G) : 1 - (ς + e / ℓ₀) ≤ α := by
  have hℓpos : 0 < ℓ := hℓ₀.trans_le hℓ
  have h1 : 1 - e / ℓ ≤ G / ℓ := by
    have hid : 1 - e / ℓ = (ℓ - e) / ℓ := by field_simp
    rw [hid]
    exact div_le_div_of_nonneg_right hgain hℓpos.le
  have h2 : e / ℓ ≤ e / ℓ₀ := div_le_div_of_nonneg_left he hℓ₀ hℓ
  linarith [(abs_le.mp htest).1]

theorem short_gain_of_long_tests {Ψx Ψy Ψz Ux Uz b ℓ t β δ E : ℝ}
    (hlong : ℓ - β ≤ Ψy - Ψx) (hcoarse : Ψy - Ψz ≤ ℓ - t + δ)
    (hx : |Ψx - (Ux + b)| ≤ E) (hz : |Ψz - (Uz + b)| ≤ E) :
    t - (β + δ + 2 * E) ≤ Uz - Ux := by
  have h1 := abs_le.mp hx
  have h2 := abs_le.mp hz
  linarith [h1.1, h1.2, h2.1, h2.2]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem norm_sub_le_of_asymmetric_tests (f g : StrongDual ℝ E) (w : E) (hw : ‖w‖ = 1)
    {ς e ℓ₀ ℓ₁ ℓ₂ G₁ G₂ : ℝ} (hς : 0 ≤ ς) (he : 0 ≤ e) (hℓ₀ : 0 < ℓ₀)
    (hf : ‖f‖ ≤ 1 + ς) (hg : ‖g‖ ≤ 1 + ς) (hℓ₁ : ℓ₀ ≤ ℓ₁) (hℓ₂ : ℓ₀ ≤ ℓ₂)
    (htest₁ : |f w - G₁ / ℓ₁| ≤ ς) (hgain₁ : ℓ₁ - e ≤ G₁)
    (htest₂ : |g w - G₂ / ℓ₂| ≤ ς) (hgain₂ : ℓ₂ - e ≤ G₂) :
    ‖f - g‖ ≤ 2 * Real.sqrt (4 * (ς + e / ℓ₀) + (ς + e / ℓ₀) ^ 2) := by
  have hε : 0 ≤ e / ℓ₀ := div_nonneg he hℓ₀.le
  exact norm_sub_le_of_common_unit_saturation f g (by positivity) (by linarith) (by linarith) w hw
    (saturation_of_test_gain hℓ₀ hℓ₁ he htest₁ hgain₁)
    (saturation_of_test_gain hℓ₀ hℓ₂ he htest₂ hgain₂)

end ContinuousLinearMap

theorem abs_affine_value_error_le {ηj ηi uj ui s a c v E : ℝ} (hs : 0 ≤ s) (ha : |a| = 1)
    (hj : |ηj - uj| ≤ v) (hi : |ηi - ui| ≤ v) (hraw : |s * uj - a * ui - c| ≤ E) :
    |s * ηj - (a * ηi + c)| ≤ s * v + E + v := by
  have he : s * ηj - (a * ηi + c) = s * (ηj - uj) + (s * uj - a * ui - c) - a * (ηi - ui) := by
    ring
  rw [he]
  calc _ ≤ |s * (ηj - uj) + (s * uj - a * ui - c)| + |a * (ηi - ui)| := abs_sub _ _
    _ ≤ |s * (ηj - uj)| + |s * uj - a * ui - c| + |a * (ηi - ui)| := by
        gcongr; exact abs_add_le _ _
    _ ≤ s * v + E + v := by
        rw [abs_mul, abs_mul, abs_of_nonneg hs, ha, one_mul]
        gcongr
