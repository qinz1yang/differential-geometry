module

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open scoped ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Estimates

theorem exists_ofReal_mul_pow_le_mul_of_le_mul
    {ι : Type*} {A B R : ι → ℝ≥0∞} {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i)
    (hA : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, A i ≤ ENNReal.ofReal (x i * C) * B i)
    (hB : ∃ (D : ℝ) (e : ℕ), 0 ≤ D ∧
      ∀ i, B i ≤ ENNReal.ofReal (D * x i ^ e) * R i) :
    ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧
      ∀ i, A i ≤ ENNReal.ofReal (C * x i ^ e) * R i := by
  obtain ⟨C, hC, hA⟩ := hA
  obtain ⟨D, e, hD, hB⟩ := hB
  refine ⟨C * D, e + 1, mul_nonneg hC hD, fun i => ?_⟩
  calc
    A i ≤ ENNReal.ofReal (x i * C) * (ENNReal.ofReal (D * x i ^ e) * R i) :=
      (hA i).trans (mul_le_mul' le_rfl (hB i))
    _ = ENNReal.ofReal ((C * D) * x i ^ (e + 1)) * R i := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (hx i) hC)]
      congr 2
      rw [pow_succ]
      ring

end Estimates
end Analysis
end DifferentialGeometry

end
