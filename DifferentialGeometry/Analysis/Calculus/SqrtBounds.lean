module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem abs_sqrt_sq_add_sq_sub_self_le {x eps : ℝ} (hx : 0 ≤ x) (heps : 0 ≤ eps) :
    |Real.sqrt (x ^ 2 + eps ^ 2) - x| ≤ eps := by
  have hleft : x ≤ Real.sqrt (x ^ 2 + eps ^ 2) := by
    calc
      x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
      _ ≤ Real.sqrt (x ^ 2 + eps ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg eps])
  have hright : Real.sqrt (x ^ 2 + eps ^ 2) ≤ x + eps := by
    apply (Real.sqrt_le_left (add_nonneg hx heps)).mpr
    nlinarith [mul_nonneg hx heps]
  exact abs_le.mpr ⟨by linarith, by linarith⟩


theorem div_sqrt_inv_mul_eq {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    a / Real.sqrt (c⁻¹ * b) = Real.sqrt c * (a / Real.sqrt b) := by
  rw [Real.sqrt_mul (inv_nonneg.mpr hc.le), Real.sqrt_inv, mul_comm (Real.sqrt c)⁻¹, ← div_div,
    div_inv_eq_mul, mul_comm]

theorem sqrt_gap_low
    {a₀ a₁ a omega T : Real} (ha₀a₁ : a₀ < a₁) (ha₁a : a₁ < a)
    (haomega : a < omega) (haT : a ≤ T) (hTomega : T ≤ omega) :
    0 < (a₁ - a₀) / (2 * Real.sqrt (omega - a₀)) ∧
      (a₁ - a₀) / (2 * Real.sqrt (omega - a₀)) ≤
        Real.sqrt (T - a₀) - Real.sqrt (T - a₁) := by
  have hTa₀ : 0 < T - a₀ := by linarith
  have hTa₁ : 0 < T - a₁ := by linarith
  have homegaa₀ : 0 < omega - a₀ := by linarith
  have hbpos : 0 < Real.sqrt (T - a₀) := Real.sqrt_pos.2 hTa₀
  have hcpos : 0 < Real.sqrt (T - a₁) := Real.sqrt_pos.2 hTa₁
  have hBpos : 0 < Real.sqrt (omega - a₀) :=
    Real.sqrt_pos.2 homegaa₀
  have hcsq : (Real.sqrt (T - a₁)) ^ 2 = T - a₁ :=
    Real.sq_sqrt hTa₁.le
  have hbsq : (Real.sqrt (T - a₀)) ^ 2 = T - a₀ :=
    Real.sq_sqrt hTa₀.le
  have hcb : Real.sqrt (T - a₁) ≤ Real.sqrt (T - a₀) :=
    Real.sqrt_le_sqrt (by linarith)
  have hbB : Real.sqrt (T - a₀) ≤ Real.sqrt (omega - a₀) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsum : Real.sqrt (T - a₀) + Real.sqrt (T - a₁) ≤
      2 * Real.sqrt (omega - a₀) := by
    linarith
  have hgap : 0 ≤ Real.sqrt (T - a₀) - Real.sqrt (T - a₁) :=
    sub_nonneg.mpr hcb
  have hid :
      (Real.sqrt (T - a₀) - Real.sqrt (T - a₁)) *
          (Real.sqrt (T - a₀) + Real.sqrt (T - a₁)) =
        a₁ - a₀ := by
    nlinarith
  refine ⟨div_pos (sub_pos.mpr ha₀a₁) (mul_pos (by norm_num) hBpos), ?_⟩
  apply (div_le_iff₀ (mul_pos (by norm_num) hBpos)).2
  rw [← hid]
  exact mul_le_mul_of_nonneg_left hsum hgap

end DifferentialGeometry.Analysis
