module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

theorem finiteEigenCombo_norm_le_sqrt_mul_norm {ι : Type*} (wLow wTop : ι → ℝ)
    (hw : ∀ i, 1 ≤ wLow i) (s : Finset ι) {kappa : ℝ} (hkappa : 0 ≤ kappa)
    (h : ∀ i ∈ s, wTop i ≤ kappa * wLow i) (c : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, wTop i * (c i) ^ 2) ≤
        Real.sqrt kappa * Real.sqrt (∑ i ∈ s, wLow i * (c i) ^ 2) ∧
      Real.sqrt (∑ i ∈ s, (c i) ^ 2) ≤
        Real.sqrt (∑ i ∈ s, wLow i * (c i) ^ 2) := by
  constructor
  · rw [← Real.sqrt_mul hkappa]
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg (c i)))
  · refine Real.sqrt_le_sqrt ?_
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hwi : 0 ≤ wLow i := le_trans zero_le_one (hw i)
    calc (c i) ^ 2 = 1 * (c i) ^ 2 := by ring
      _ ≤ wLow i * (c i) ^ 2 := mul_le_mul_of_nonneg_right (hw i) (sq_nonneg (c i))

end Spectral
end Analysis
end DifferentialGeometry

end
