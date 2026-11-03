module

public import DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.CutoffDiffQuot
public import DifferentialGeometry.Analysis.Sobolev.Tools.DifferenceQuotient.Energy
public import Mathlib.Algebra.Ring.IsFormallyReal
public import DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.Defs

@[expose] public section

noncomputable section

open MeasureTheory Filter
open DifferentialGeometry.Analysis.Sobolev

namespace DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem integral_sq_nirenbergTestFunction_le
    {u g : E → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure E))
    (hg_l2 : MemLp g 2 (volume : Measure E))
    (k : Fin d)
    (hwp : DeGiorgi.HasWeakPartialDeriv (d := d) k g u Set.univ)
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_supp : HasCompactSupport η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    {N : ℝ} (h_fderiv_η : ∀ x : E,
      |(fderiv ℝ η x) (EuclideanSpace.single k 1)| ≤ N)
    (h : ℝ) :
    ∫ x, (nirenbergTestFunction k h η u x)^2 ∂(volume : Measure E) ≤
      8 * N^2 *
        ∫ x in tsupport η, (diffQuot k h u x)^2 ∂(volume : Measure E) +
      2 * ∫ x, (η x)^2 * (diffQuot k h g x)^2
        ∂(volume : Measure E) := by
  have hN : 0 ≤ N :=
    (abs_nonneg ((fderiv ℝ η 0) (EuclideanSpace.single k 1))).trans (h_fderiv_η 0)
  have hda : ∀ x : E,
      |(fderiv ℝ (fun y : E => (η y)^2) x) (EuclideanSpace.single k 1)| ≤ 2 * N := by
    intro x
    rw [fderiv_cutoff_sq_apply hη, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcutoff : 2 * |η x| ≤ 2 := by linarith [hη_bound x]
    exact mul_le_mul hcutoff (h_fderiv_η x) (abs_nonneg _) (by norm_num)
  change (∫ x, (diffQuot k (-h) (fun y : E => (η y)^2 * diffQuot k h u y) x)^2
      ∂(volume : Measure E)) ≤
    (8 * N^2 *
        ∫ x in tsupport η, (diffQuot k h u x)^2 ∂(volume : Measure E)) +
      2 * ∫ x, (η x)^2 * (diffQuot k h g x)^2 ∂(volume : Measure E)
  have hts : tsupport (fun y : E => (η y)^2) = tsupport η := by
    rw [tsupport, tsupport]
    congr 1
    ext x
    simp only [Function.mem_support, ne_eq, sq_eq_zero_iff]
  rw [← hts]
  exact DifferentialGeometry.Analysis.Sobolev.integral_sq_diffQuot_mul_diffQuot_le
    (a := fun y : E => (η y)^2) (k := k) (h := h) hu_l2 hg_l2 hwp (hη.pow 2)
    (by
      have hfun : (fun y : E => η y ^ 2) = (η : E → ℝ) * η := by
        funext y
        simp only [Pi.mul_apply, pow_two]
      rw [hfun]
      exact hη_supp.mul_right)
    (fun x => sq_nonneg (η x))
    (fun x => (sq_le_one_iff_abs_le_one (η x)).mpr (hη_bound x)) hN hda

end DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction

end
