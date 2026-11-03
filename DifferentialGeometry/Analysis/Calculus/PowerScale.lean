module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem le_mul_rpow_of_div_sq_le {q R r C ε : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hr1 : r ≤ 1) (hC : 0 ≤ C)
    (he0 : 0 < ε) (he1 : ε < 1)
    (h : q / r ^ 2 ≤ C * (R * r) ^ (-ε)) :
    q ≤ C * R ^ (-ε) := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hmain :
      q ≤ (C * (R * r) ^ (-ε)) * r ^ 2 :=
    (div_le_iff₀ hr2).mp h
  have hrewrite :
      (C * (R * r) ^ (-ε)) * r ^ 2 =
        (C * R ^ (-ε)) * r ^ (2 - ε) := by
    rw [Real.mul_rpow hR.le hr.le, ← Real.rpow_two r]
    calc
      C * (R ^ (-ε) * r ^ (-ε)) * r ^ (2 : ℝ) =
          (C * R ^ (-ε)) *
            (r ^ (-ε) * r ^ (2 : ℝ)) := by ring
      _ = (C * R ^ (-ε)) * r ^ (2 - ε) := by
        rw [← Real.rpow_add hr]
        congr 2
        ring
  rw [hrewrite] at hmain
  have hrpow : r ^ (2 - ε) ≤ 1 :=
    Real.rpow_le_one hr.le hr1 (by linarith)
  have hcoef : 0 ≤ C * R ^ (-ε) :=
    mul_nonneg hC (Real.rpow_nonneg hR.le _)
  exact hmain.trans (by simpa using mul_le_mul_of_nonneg_left hrpow hcoef)

end DifferentialGeometry.Analysis
