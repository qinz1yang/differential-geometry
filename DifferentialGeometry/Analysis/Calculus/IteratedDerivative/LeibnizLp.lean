module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Calculus

theorem eLpNorm_iteratedFDeriv_mul_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} {χ f : E → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {Cχ : ℝ} (hCχ : 0 ≤ Cχ) (j : ℕ)
    (hχ_bound : ∀ i ≤ j, ∀ x : E, ‖iteratedFDeriv ℝ i χ x‖ ≤ Cχ) :
    eLpNorm (fun z => ‖iteratedFDeriv ℝ j (fun y => χ y * f y) z‖) 2 μ ≤
      ∑ i ∈ Finset.range (j + 1), ENNReal.ofReal ((j.choose i : ℝ) * Cχ) *
        eLpNorm (fun z => ‖iteratedFDeriv ℝ (j - i) f z‖) 2 μ := by
  classical
  set g : ℕ → E → ℝ :=
    fun i z => (j.choose i : ℝ) * Cχ * ‖iteratedFDeriv ℝ (j - i) f z‖ with hg
  have h_pt : ∀ z : E,
      ‖(fun z => ‖iteratedFDeriv ℝ j (fun y => χ y * f y) z‖) z‖ ≤
        ‖(∑ i ∈ Finset.range (j + 1), g i) z‖ := by
    intro z
    have h_leib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := j)
      (f := χ) (g := f) hχ hf z (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
    have h_sum_nonneg : 0 ≤ ∑ i ∈ Finset.range (j + 1), g i z :=
      Finset.sum_nonneg fun i _ => by
        have : 0 ≤ (j.choose i : ℝ) * Cχ :=
          mul_nonneg (Nat.cast_nonneg _) hCχ
        exact mul_nonneg this (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    rw [Finset.sum_apply, Real.norm_eq_abs, abs_of_nonneg h_sum_nonneg]
    refine h_leib.trans ?_
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hi_le : i ≤ j := by rw [Finset.mem_range] at hi; omega
    have h_χ_le : ‖iteratedFDeriv ℝ i χ z‖ ≤ Cχ := hχ_bound i hi_le z
    have h_step :
        (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ z‖ *
            ‖iteratedFDeriv ℝ (j - i) f z‖ ≤
          (j.choose i : ℝ) * Cχ * ‖iteratedFDeriv ℝ (j - i) f z‖ := by
      gcongr
    simpa [hg, mul_assoc] using h_step
  have hprod_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun y => χ y * f y) := hχ.mul hf
  have h_iter_cont : Continuous
      (fun z : E => iteratedFDeriv ℝ j (fun y => χ y * f y) z) := by
    have h := hprod_smooth.iteratedFDeriv_right' (m := (⊤ : ℕ∞)) (i := j)
    simpa using h.continuous
  have h_left_meas : AEStronglyMeasurable
      (fun z : E => ‖iteratedFDeriv ℝ j (fun y => χ y * f y) z‖) μ :=
    (continuous_norm.comp h_iter_cont).aestronglyMeasurable
  refine (eLpNorm_mono h_left_meas h_pt).trans ?_
  refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
  refine Finset.sum_le_sum (fun i _ => ?_)
  have h_smul : g i = ((j.choose i : ℝ) * Cχ) •
      (fun z => ‖iteratedFDeriv ℝ (j - i) f z‖) := by
    funext z; simp [hg, smul_eq_mul, mul_assoc]
  rw [h_smul, eLpNorm_const_smul,
    Real.enorm_eq_ofReal (mul_nonneg (Nat.cast_nonneg _) hCχ)]

end DifferentialGeometry.Analysis.Calculus
