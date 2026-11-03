module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import DifferentialGeometry.Analysis.Estimates.GaussianSeries

@[expose] public section

noncomputable section

open Real

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Euclidean

def kochLammLateWeight (d k : ℕ) : ℝ :=
  (5 * ((k + 1 : ℕ) : ℝ)) ^ d * Real.exp (-((k : ℝ) ^ 2) / 4)

def kochLammLateLinWt (d k : ℕ) : ℝ :=
  (5 * ((k + 1 : ℕ) : ℝ)) ^ d *
    Real.exp (-(4 : ℝ)⁻¹ * (k : ℝ))

theorem kochLammLateWeight_le (d k : ℕ) :
    kochLammLateWeight d k ≤ kochLammLateLinWt d k := by
  have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    by_cases hk0 : k = 0
    · simp [hk0]
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      have hkpos : 0 ≤ (k : ℝ) := by positivity
      have hkmul : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) :=
        mul_nonneg hkpos (sub_nonneg.mpr hk1)
      nlinarith
  unfold kochLammLateWeight kochLammLateLinWt
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [hk_sq])) (by positivity)

theorem kochLammLateWeight_sum (d : ℕ) : Summable (kochLammLateWeight d) := by
  have h := (summable_pow_mul_exp_neg_mul_sq d
    (by norm_num : 0 < (4 : ℝ)⁻¹)).mul_left (5 ^ d)
  refine h.congr (fun k => ?_)
  simp only [kochLammLateWeight, mul_pow]
  ring_nf

def kochLammLateSeries (d : ℕ) : ℝ :=
  ∑' k : ℕ, kochLammLateWeight d k

theorem kochLammLateSeries_nn (d : ℕ) : 0 ≤ kochLammLateSeries d := by
  unfold kochLammLateSeries
  exact tsum_nonneg fun k ↦ by unfold kochLammLateWeight; positivity

end Euclidean
end Parabolic
end Analysis
end DifferentialGeometry

end
