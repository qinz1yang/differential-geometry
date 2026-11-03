module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Tactic

@[expose] public section

noncomputable section
open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem one_le_mul_sq_of_tendsto_inv_sqrt_lt
    {q r : ℕ → ℝ} {Q R : ℝ}
    (hq : Tendsto q atTop (𝓝 Q))
    (hr : Tendsto r atTop (𝓝 R))
    (hQ : 0 < Q)
    (hlower : ∀ᶠ i in atTop, 1 / Real.sqrt (q i) < r i) :
    1 ≤ Q * R ^ 2 := by
  have hsq : Tendsto (fun i => Real.sqrt (q i)) atTop (𝓝 (Real.sqrt Q)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hq
  have hsqpos : Real.sqrt Q ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hQ)
  have hinv : Tendsto (fun i => 1 / Real.sqrt (q i)) atTop
      (𝓝 (1 / Real.sqrt Q)) := by
    exact tendsto_const_nhds.div hsq hsqpos
  have hle : 1 / Real.sqrt Q ≤ R :=
    le_of_tendsto_of_tendsto hinv hr (hlower.mono fun _ h => h.le)
  have hmul : 1 ≤ Real.sqrt Q * R := by
    simpa only [mul_comm] using (div_le_iff₀ (Real.sqrt_pos.mpr hQ)).mp hle
  calc
    1 ≤ (Real.sqrt Q * R) ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt Q * R - 1)]
    _ = Q * R ^ 2 := by rw [mul_pow, Real.sq_sqrt hQ.le]

end DifferentialGeometry.Analysis
