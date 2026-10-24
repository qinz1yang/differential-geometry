import DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.WeakRegularity
import DifferentialGeometry.Analysis.Sobolev.Tools.DifferenceQuotient

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Pointwise BigOperators

namespace DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem nirenbergTestFunction_sub (k : Fin d) (h : ℝ) (η u v : E → ℝ) :
    nirenbergTestFunction k h η u - nirenbergTestFunction k h η v =
      nirenbergTestFunction k h η (u - v) := by
  unfold nirenbergTestFunction
  rw [← diffQuot_sub]
  congr 1
  funext x
  simp only [Pi.sub_apply, diffQuot_sub]
  ring

theorem aestronglyMeasurable_nirenbergTestFunction {η u : E → ℝ} (hη : Continuous η)
    (hu : AEStronglyMeasurable u (volume : Measure E)) (k : Fin d) (h : ℝ) :
    AEStronglyMeasurable (nirenbergTestFunction k h η u) (volume : Measure E) := by
  unfold nirenbergTestFunction
  exact aestronglyMeasurable_diffQuot k (-h)
    ((hη.pow 2).aestronglyMeasurable.mul (aestronglyMeasurable_diffQuot k h hu))

theorem memLp_nirenbergTestFunction {η u : E → ℝ} (hη : Continuous η)
    (hηc : HasCompactSupport η) (hu : MemLp u 2 (volume : Measure E)) (k : Fin d) (h : ℝ) :
    MemLp (nirenbergTestFunction k h η u) 2 (volume : Measure E) := by
  have hη_abs_cont : Continuous (fun x : E => |η x|) := hη.abs
  have hη_abs_cs : HasCompactSupport (fun x : E => |η x|) := by
    have heq : (fun x : E => |η x|) = (fun y : ℝ => |y|) ∘ η := rfl
    rw [heq]
    exact hηc.comp_left abs_zero
  obtain ⟨M, hM⟩ := hη_abs_cont.bddAbove_range_of_hasCompactSupport hη_abs_cs
  have h_inner : MemLp (fun y : E => (η y) ^ 2 * diffQuot k h u y) 2
      (volume : Measure E) := by
    refine MemLp.of_le_mul (c := M ^ 2) (memLp_diffQuot k h hu)
      ((hη.pow 2).aestronglyMeasurable.mul
        (aestronglyMeasurable_diffQuot k h hu.aestronglyMeasurable)) ?_
    refine Filter.Eventually.of_forall (fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (η y))]
    have hsq : η y ^ 2 ≤ M ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg (η y)) (hM ⟨y, rfl⟩) 2
      rwa [sq_abs] at h
    exact mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
  have h_eq : nirenbergTestFunction k h η u =
      diffQuot k (-h) (fun y : E => (η y) ^ 2 * diffQuot k h u y) := rfl
  rw [h_eq]
  exact memLp_diffQuot k (-h) h_inner

theorem eLpNorm_nirenbergTestFunction_sub_le (k : Fin d) {h : ℝ} (hh : h ≠ 0)
    {η : E → ℝ} (hη : Continuous η) {M : ℝ} (hM : 0 ≤ M)
    (hηM : ∀ x, |η x| ≤ M) {u v : E → ℝ}
    (hu : MemLp u 2 (volume : Measure E)) (hv : MemLp v 2 (volume : Measure E)) :
    eLpNorm (nirenbergTestFunction k h η u - nirenbergTestFunction k h η v) 2
        (volume : Measure E) ≤
      (2 / ENNReal.ofReal |h|) * ENNReal.ofReal (M ^ 2) *
        eLpNorm (diffQuot k h (u - v)) 2 (volume : Measure E) := by
  rw [nirenbergTestFunction_sub]
  exact eLpNorm_nirenbergTestFunction_le (d := d) k hh hη (hu.sub hv).aestronglyMeasurable
    hM hηM

end DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
