module

public import Mathlib.Topology.EMetricSpace.Basic

@[expose] public section

open scoped ENNReal

namespace DifferentialGeometry.Topology

theorem edist_le_nat_mul_of_chain {X : Type*} [PseudoEMetricSpace X] (p : ℕ → X) {d : ℝ≥0∞}
    {N : ℕ} (hchain : ∀ k < N, edist (p k) (p (k + 1)) ≤ d) :
    ∀ k ≤ N, edist (p 0) (p k) ≤ k * d := by
  intro k hk
  calc edist (p 0) (p k) ≤ ∑ _i ∈ Finset.range k, d :=
        edist_le_range_sum_of_edist_le k fun hi => hchain _ (hi.trans_le hk)
    _ = k * d := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end DifferentialGeometry.Topology
