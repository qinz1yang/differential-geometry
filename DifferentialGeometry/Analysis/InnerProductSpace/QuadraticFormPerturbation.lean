module

public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem quadraticForm_sub_le_of_close
    (q g₀ g₁ : V →L[ℝ] V →L[ℝ] ℝ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hq : ∀ v, 0 ≤ q v v)
    (h0 : ∀ v, |g₀ v v - q v v| ≤ ε * q v v)
    (h1 : ∀ v, |g₁ v v - q v v| ≤ ε * q v v) :
    ∀ v, |g₁ v v - g₀ v v| ≤ (2 * ε / (1 - ε)) * g₀ v v := by
  intro v
  have hden : 0 < 1 - ε := sub_pos.mpr hε1
  have hfac : 0 ≤ 2 * ε / (1 - ε) := div_nonneg (mul_nonneg (by norm_num) hε0) hden.le
  have hg0 : (1 - ε) * q v v ≤ g₀ v v := by
    have := (abs_le.mp (h0 v)).1
    nlinarith
  have hg0nonneg : 0 ≤ g₀ v v :=
    le_trans (mul_nonneg hden.le (hq v)) hg0
  have htri : |g₁ v v - g₀ v v| ≤ 2 * ε * q v v := by
    calc
      |g₁ v v - g₀ v v| ≤
          |g₁ v v - q v v| + |g₀ v v - q v v| := by
        rw [show g₁ v v - g₀ v v =
          (g₁ v v - q v v) - (g₀ v v - q v v) by ring]
        exact abs_sub _ _
      _ ≤ ε * q v v + ε * q v v := add_le_add (h1 v) (h0 v)
      _ = 2 * ε * q v v := by ring
  calc
    |g₁ v v - g₀ v v| ≤ 2 * ε * q v v := htri
    _ = (2 * ε / (1 - ε)) * ((1 - ε) * q v v) := by
      field_simp
    _ ≤ (2 * ε / (1 - ε)) * g₀ v v :=
      mul_le_mul_of_nonneg_left hg0 hfac

theorem quadraticForm_sub_le_of_close_mul
    (q g₀ g₁ : V →L[ℝ] V →L[ℝ] ℝ) {ε : ℝ}
    (h0 : ∀ v, |g₀ v v - q v v| ≤ ε * q v v)
    (h1 : ∀ v, |g₁ v v - q v v| ≤ ε * q v v) :
    ∀ v, |g₁ v v - g₀ v v| ≤ 2 * ε * q v v := by
  intro v
  calc
    |g₁ v v - g₀ v v| ≤
        |g₁ v v - q v v| + |g₀ v v - q v v| := by
      rw [show g₁ v v - g₀ v v =
        (g₁ v v - q v v) - (g₀ v v - q v v) by ring]
      exact abs_sub _ _
    _ ≤ ε * q v v + ε * q v v := add_le_add (h1 v) (h0 v)
    _ = 2 * ε * q v v := by ring

end DifferentialGeometry.Analysis.InnerProductSpace
