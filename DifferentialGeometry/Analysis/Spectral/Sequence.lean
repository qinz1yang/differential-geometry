module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section

noncomputable section

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

theorem summable_abs_mul_weight_of_summable_sq_mul_weight
    {ι : Type*} {a w : ι → ℝ} {N : ℕ} {p : ℝ}
    (hw : ∀ i, 0 < w i)
    (ha : Summable (fun i => w i ^ (2 * (N : ℝ) + p) * (a i) ^ 2))
    (htail : Summable (fun i => w i ^ (-p))) :
    Summable (fun i => w i ^ (N : ℝ) * |a i|) := by
  have hwle : ∀ i, 0 ≤ w i := fun i => (hw i).le
  have hdom : Summable (fun i =>
      (1 / 2) * (w i ^ (2 * (N : ℝ) + p) * (a i) ^ 2) +
        (1 / 2) * w i ^ (-p)) :=
    (ha.mul_left (1 / 2)).add (htail.mul_left (1 / 2))
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hdom
  · exact mul_nonneg (Real.rpow_nonneg (hwle i) _) (abs_nonneg _)
  · set A : ℝ := w i ^ ((N : ℝ) + p / 2) * |a i| with hA
    set B : ℝ := w i ^ (-p / 2) with hB
    have hAB : A * B = w i ^ (N : ℝ) * |a i| := by
      have hexp : (N : ℝ) + p / 2 + -p / 2 = (N : ℝ) := by ring
      have hpow : w i ^ ((N : ℝ) + p / 2) * w i ^ (-p / 2) =
          w i ^ ((N : ℝ) + p / 2 + -p / 2) :=
        (Real.rpow_add (hw i) ((N : ℝ) + p / 2) (-p / 2)).symm
      calc
        A * B = (w i ^ ((N : ℝ) + p / 2) * w i ^ (-p / 2)) * |a i| := by
          rw [hA, hB, mul_assoc, mul_comm (|a i|) (w i ^ (-p / 2)), ← mul_assoc]
        _ = w i ^ ((N : ℝ) + p / 2 + -p / 2) * |a i| := by rw [hpow]
        _ = w i ^ (N : ℝ) * |a i| := by rw [hexp]
    have hA2 : A ^ 2 = w i ^ (2 * (N : ℝ) + p) * (a i) ^ 2 := by
      have hexp : ((N : ℝ) + p / 2) * 2 = 2 * (N : ℝ) + p := by ring
      have hpow : (w i ^ ((N : ℝ) + p / 2)) ^ 2 =
          w i ^ (((N : ℝ) + p / 2) * 2) := by
        rw [← Real.rpow_natCast]
        exact (Real.rpow_mul (hwle i) ((N : ℝ) + p / 2) 2).symm
      rw [hA, mul_pow, sq_abs, hpow, hexp]
    have hB2 : B ^ 2 = w i ^ (-p) := by
      have hexp : (-p / 2) * 2 = -p := by ring
      have hpow : (w i ^ (-p / 2)) ^ 2 = w i ^ ((-p / 2) * 2) := by
        rw [← Real.rpow_natCast]
        exact (Real.rpow_mul (hwle i) (-p / 2) 2).symm
      rw [hB, hpow, hexp]
    have h := two_mul_le_add_sq A B
    rw [show 2 * A * B = 2 * (A * B) by ring, hAB, hA2, hB2] at h
    linarith

end Spectral
end Analysis
end DifferentialGeometry

end
