module

public import DifferentialGeometry.Geometry.Comparison.Volume.Model
public import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Count

public section

set_option autoImplicit false

noncomputable section

open Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Geometry.Comparison

open DifferentialGeometry.Geometry.Comparison.Volume.Model

theorem modelVolume_neg_sq_le_euclidean_mul_exp {n : ℕ} (hn : 1 ≤ n) {q R : ℝ}
    (hq : 0 ≤ q) (hR : 0 ≤ R) :
    modelVolume (-(q ^ 2)) n R ≤
      euclideanUnitBallVolume n * R ^ n * Real.exp (((n - 1 : ℕ) : ℝ) * q * R) := by
  rw [modelVolume_neg_sq q n R hq, Volume.Bishop.hyperbolicRadialVolume]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hdnonneg : 0 ≤ ((n - 1 : ℕ) : ℝ) := by positivity
  have hqd : 0 ≤ q * ((n - 1 : ℕ) : ℝ) := mul_nonneg hq hdnonneg
  have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) R,
      Volume.HyperbolicModel.hyperbolicDensity q (n - 1) t ≤
        t ^ (n - 1) * Real.exp (((n - 1 : ℕ) : ℝ) * q * R) := by
    intro t ht
    refine (Volume.Segment.hyperbolicDen_le (n - 1) hq ht.1.le).trans ?_
    apply mul_le_mul_of_nonneg_left
    · apply Real.exp_le_exp.mpr
      have htR : t ≤ R := ht.2.le
      have hmul := mul_le_mul_of_nonneg_left htR hqd
      nlinarith
    · exact pow_nonneg ht.1.le _
  have hint : ∫ t in (0 : ℝ)..R, Volume.HyperbolicModel.hyperbolicDensity q (n - 1) t ≤
      ∫ t in (0 : ℝ)..R, t ^ (n - 1) * Real.exp (((n - 1 : ℕ) : ℝ) * q * R) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hR ?_ ?_ hbound
    · exact (Volume.hyperbolicDen_continuous q (n - 1)).intervalIntegrable 0 R
    · exact ((continuous_pow (n - 1)).mul continuous_const).intervalIntegrable 0 R
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hn
  rw [intervalIntegral.integral_mul_const, integral_pow, Nat.sub_add_cancel hn, hcast] at hint
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnpos
  have hmain : ∫ t in (0 : ℝ)..R, Volume.HyperbolicModel.hyperbolicDensity q (n - 1) t ≤
      R ^ n / (n : ℝ) * Real.exp (((n - 1 : ℕ) : ℝ) * q * R) := by
    calc ∫ t in (0 : ℝ)..R, Volume.HyperbolicModel.hyperbolicDensity q (n - 1) t
        ≤ (R ^ n - 0 ^ n) / (n : ℝ) *
            Real.exp (((n - 1 : ℕ) : ℝ) * q * R) := hint
      _ = R ^ n / (n : ℝ) * Real.exp (((n - 1 : ℕ) : ℝ) * q * R) := by
          rw [zero_pow (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))]
          ring
  calc (n : ℝ) * euclideanUnitBallVolume n *
        ∫ t in (0 : ℝ)..R, Volume.HyperbolicModel.hyperbolicDensity q (n - 1) t
      ≤ (n : ℝ) * euclideanUnitBallVolume n *
          (R ^ n / (n : ℝ) * Real.exp (((n - 1 : ℕ) : ℝ) * q * R)) :=
        mul_le_mul_of_nonneg_left hmain
          (mul_nonneg hnpos.le (euclideanUnitBallVolume_pos n).le)
    _ = euclideanUnitBallVolume n * R ^ n *
          Real.exp (((n - 1 : ℕ) : ℝ) * q * R) := by
        field_simp

end DifferentialGeometry.Geometry.Comparison
