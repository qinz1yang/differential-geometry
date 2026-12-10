module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedNormalization

public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.RicciFlow
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem le_mul_of_rescaled_neckRadius_bounds (q : Surgery.Topology.CutoffParameters) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (Tn Tno R Qs : ℕ → ℝ) (hcT : ∀ n, c n * Tn n = Tno n)
    (hQρ : ∀ n, R n ≤ ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹)
    (hQsρ : ∀ n, (q.neckRadius (Tno n) ^ 2)⁻¹ ≤ Qs n) :
    ∀ n, R n ≤ c n * Qs n := fun n => by
  have h := hQρ n
  rw [Surgery.Topology.RetainedCoreHistory.neckRadius_rescale_inv_sq (hc n) q, hcT n] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hQsρ n) (hc n).le)



end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
