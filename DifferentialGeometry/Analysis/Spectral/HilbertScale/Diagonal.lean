module

public import DifferentialGeometry.Analysis.InnerProductSpace.WeightedL2

@[expose] public section

noncomputable section

open scoped BigOperators
open Filter

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

class PositiveWeights {ι : Type*} (w : ι → ℝ) : Prop where
  pos : ∀ i, 0 < w i

instance (priority := 10) factPositiveWeights {ι : Type*} {w : ι → ℝ}
    [PositiveWeights w] : Fact (∀ i, 0 < w i) :=
  ⟨PositiveWeights.pos⟩

abbrev WeightedL2 {ι : Type*} (w : ι → ℝ) : Type _ :=
  _root_.DifferentialGeometry.Analysis.WeightedL2 w

namespace WeightedL2

open DifferentialGeometry.Analysis.WeightedL2

variable {ι : Type*} {w : ι → ℝ} [hw : PositiveWeights w]
variable {v : ι → ℝ} [hv : PositiveWeights v]

def diagonalFun (a : ι → ℝ) (C : ℝ) (_hC : 0 ≤ C)
    (h : ∀ i, |a i| * Real.sqrt (w i / v i) ≤ C) (c : WeightedL2 v) :
    WeightedL2 w where
  coeff i := a i * c.coeff i
  weighted_summable := by
    have hterm : ∀ i, w i * (a i * c.coeff i) ^ 2 ≤
        C ^ 2 * (v i * (c.coeff i) ^ 2) := by
      intro i
      have hb2 : (|a i| * Real.sqrt (w i / v i)) ^ 2 ≤ C ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) (h i) 2
      have hratio : (Real.sqrt (w i / v i)) ^ 2 = w i / v i :=
        Real.sq_sqrt (div_nonneg (hw.pos i).le (hv.pos i).le)
      have hcoef : (|a i| * Real.sqrt (w i / v i)) ^ 2 =
          (a i) ^ 2 * (w i / v i) := by
        rw [mul_pow, sq_abs, hratio]
      have hcoef2 : (a i) ^ 2 * (w i / v i) ≤ C ^ 2 := by
        simpa only [hcoef] using hb2
      have hmain : w i * (a i * c.coeff i) ^ 2 =
          ((a i) ^ 2 * (w i / v i)) * (v i * (c.coeff i) ^ 2) := by
        field_simp [(hv.pos i).ne']
      rw [hmain]
      exact mul_le_mul_of_nonneg_right hcoef2
        (mul_nonneg (hv.pos i).le (sq_nonneg _))
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hw.pos i).le (sq_nonneg _))
      hterm (c.weighted_summable.mul_left (C ^ 2))

lemma diagonalFun_add (a : ι → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i, |a i| * Real.sqrt (w i / v i) ≤ C)
    (S T : WeightedL2 v) :
    diagonalFun (w := w) (v := v) a C hC h (S + T) =
      diagonalFun (w := w) (v := v) a C hC h S +
        diagonalFun (w := w) (v := v) a C hC h T := by
  apply WeightedL2.ext
  funext i
  simp only [diagonalFun, add_coeff]
  ring

lemma diagonalFun_smul (a : ι → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i, |a i| * Real.sqrt (w i / v i) ≤ C)
    (c : ℝ) (S : WeightedL2 v) :
    diagonalFun (w := w) (v := v) a C hC h (c • S) =
      c • diagonalFun (w := w) (v := v) a C hC h S := by
  apply WeightedL2.ext
  funext i
  simp only [diagonalFun, smul_coeff]
  ring

lemma norm_diagonalFun_le (a : ι → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i, |a i| * Real.sqrt (w i / v i) ≤ C) (c : WeightedL2 v) :
    ‖diagonalFun (w := w) (v := v) a C hC h c‖ ≤ C * ‖c‖ := by
  have hterm : ∀ i, w i * (a i * c.coeff i) ^ 2 ≤
      C ^ 2 * (v i * (c.coeff i) ^ 2) := by
    intro i
    have hb2 : (|a i| * Real.sqrt (w i / v i)) ^ 2 ≤ C ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) (h i) 2
    have hratio : (Real.sqrt (w i / v i)) ^ 2 = w i / v i :=
      Real.sq_sqrt (div_nonneg (hw.pos i).le (hv.pos i).le)
    have hcoef : (|a i| * Real.sqrt (w i / v i)) ^ 2 =
        (a i) ^ 2 * (w i / v i) := by
      rw [mul_pow, sq_abs, hratio]
    have hcoef2 : (a i) ^ 2 * (w i / v i) ≤ C ^ 2 := by
      simpa only [hcoef] using hb2
    have hmain : w i * (a i * c.coeff i) ^ 2 =
        ((a i) ^ 2 * (w i / v i)) * (v i * (c.coeff i) ^ 2) := by
      field_simp [(hv.pos i).ne']
    rw [hmain]
    exact mul_le_mul_of_nonneg_right hcoef2
      (mul_nonneg (hv.pos i).le (sq_nonneg _))
  have hsq : ‖diagonalFun (w := w) (v := v) a C hC h c‖ ^ 2 ≤
      (C * ‖c‖) ^ 2 := by
    rw [norm_sq_eq_tsum]
    calc
      ∑' i, w i * ((a i * c.coeff i)) ^ 2
          ≤ ∑' i, C ^ 2 * (v i * (c.coeff i) ^ 2) :=
            Summable.tsum_le_tsum hterm
              (diagonalFun (w := w) (v := v) a C hC h c).weighted_summable
              (c.weighted_summable.mul_left (C ^ 2))
      _ = C ^ 2 * ∑' i, v i * (c.coeff i) ^ 2 := by
        rw [tsum_mul_left]
      _ = (C * ‖c‖) ^ 2 := by
        rw [show (C * ‖c‖) ^ 2 = C ^ 2 * ‖c‖ ^ 2 by ring, norm_sq_eq_tsum]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg hC (norm_nonneg _))] at hsqrt

def diagonal (a : ι → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i, |a i| * Real.sqrt (w i / v i) ≤ C) :
    WeightedL2 v →L[ℝ] WeightedL2 w :=
  LinearMap.mkContinuous
    { toFun := diagonalFun (w := w) (v := v) a C hC h
      map_add' := diagonalFun_add a C hC h
      map_smul' := diagonalFun_smul a C hC h }
    C (norm_diagonalFun_le a C hC h)

@[simp] theorem diagonal_coeff (a : ι → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i, |a i| * Real.sqrt (w i / v i) ≤ C) (c : WeightedL2 v) (i : ι) :
    (diagonal (w := w) (v := v) a C hC h c).coeff i = a i * c.coeff i := rfl

theorem diagonal_opNorm_le (a : ι → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i, |a i| * Real.sqrt (w i / v i) ≤ C) :
    ‖diagonal (w := w) (v := v) a C hC h‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC
    (fun c => by
      change ‖diagonalFun (w := w) (v := v) a C hC h c‖ ≤ C * ‖c‖
      simpa only [one_mul] using norm_diagonalFun_le a C hC h c)

end WeightedL2
end Spectral
end Analysis
end DifferentialGeometry
