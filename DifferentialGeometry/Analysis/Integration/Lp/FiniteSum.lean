module

public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Integration.Lp

theorem exists_eLpNorm_sum_le_mul_uniform
    {α ι ν : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} (F : ι → ν → α → ℝ) (A : ν → ℝ≥0∞)
    (h : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      eLpNorm (F i n) 2 μ ≤ ENNReal.ofReal C * A n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      eLpNorm (fun x => ∑ i, F i n x) 2 μ ≤ ENNReal.ofReal C * A n := by
  classical
  choose Cf hCf_nn hCf using h
  refine ⟨(∑ i, Cf i) * (Fintype.card ι : ℝ),
    mul_nonneg (Finset.sum_nonneg (fun i _ => hCf_nn i)) (by positivity), fun n => ?_⟩
  have h_fun : (fun x => ∑ i, F i n x) = ∑ i, F i n := by
    funext x
    exact (Finset.sum_apply x Finset.univ (fun i => F i n)).symm
  rw [h_fun]
  have h_tri : eLpNorm (∑ i, F i n) 2 μ ≤ ∑ i, eLpNorm (F i n) 2 μ :=
    eLpNorm_sum_le (by norm_num)
  have h_step : ∑ i, eLpNorm (F i n) 2 μ
      ≤ ∑ _i : ι, ENNReal.ofReal (∑ k, Cf k) * A n := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    refine (hCf i n).trans ?_
    gcongr
    exact Finset.single_le_sum (fun k _ => hCf_nn k) (Finset.mem_univ i)
  have h_const : ∑ _i : ι, ENNReal.ofReal (∑ k, Cf k) * A n
      = (Fintype.card ι : ℝ≥0∞) * (ENNReal.ofReal (∑ k, Cf k) * A n) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_cast : (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (∑ k, Cf k)
      = ENNReal.ofReal ((∑ i, Cf i) * (Fintype.card ι : ℝ)) := by
    rw [mul_comm (∑ i, Cf i), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast]
  calc eLpNorm (∑ i, F i n) 2 μ
      ≤ ∑ i, eLpNorm (F i n) 2 μ := h_tri
    _ ≤ ∑ _i : ι, ENNReal.ofReal (∑ k, Cf k) * A n := h_step
    _ = (Fintype.card ι : ℝ≥0∞) * (ENNReal.ofReal (∑ k, Cf k) * A n) := h_const
    _ = ((Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (∑ k, Cf k)) * A n := by rw [mul_assoc]
    _ = ENNReal.ofReal ((∑ i, Cf i) * (Fintype.card ι : ℝ)) * A n := by rw [h_cast]

end DifferentialGeometry.Analysis.Integration.Lp
