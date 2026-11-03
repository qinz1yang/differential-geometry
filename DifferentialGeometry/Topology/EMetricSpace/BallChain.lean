module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.EMetricSpace.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

namespace DifferentialGeometry.Topology

theorem edist_lt_sum_of_mem_ball_chain {X : Type*} [PseudoEMetricSpace X] {p : ℕ → X}
    {δ : ℕ → ℝ} {N : ℕ} (hδ : ∀ k ≤ N, 0 < δ k)
    (hch : ∀ k < N, edist (p k) (p (k + 1)) < ENNReal.ofReal (δ k)) :
    ∀ k ≤ N, ∀ w, edist (p k) w < ENNReal.ofReal (δ k) →
      edist (p 0) w < ENNReal.ofReal (∑ i ∈ Finset.range (N + 1), δ i) := by
  have hS0 : ∀ j, j ≤ N → 0 ≤ ∑ i ∈ Finset.range (j + 1), δ i := fun j hj =>
    Finset.sum_nonneg fun i hi =>
      (hδ i (by have := Finset.mem_range.mp hi; omega)).le
  have hchain : ∀ j ≤ N, ∀ w, edist (p j) w < ENNReal.ofReal (δ j) →
      edist (p 0) w < ENNReal.ofReal (∑ i ∈ Finset.range (j + 1), δ i) := by
    intro j
    induction j with
    | zero =>
      intro _ w hw
      rw [Finset.sum_range_one]
      exact hw
    | succ j ih =>
      intro hj w hw
      have hpj := ih (by omega) (p (j + 1)) (hch j (by omega))
      have hδj := hδ (j + 1) hj
      calc edist (p 0) w
          ≤ edist (p 0) (p (j + 1)) + edist (p (j + 1)) w := edist_triangle _ _ _
        _ < ENNReal.ofReal (∑ i ∈ Finset.range (j + 1), δ i) + ENNReal.ofReal (δ (j + 1)) :=
            ENNReal.add_lt_add hpj hw
        _ = ENNReal.ofReal (∑ i ∈ Finset.range (j + 1 + 1), δ i) := by
            rw [← ENNReal.ofReal_add (hS0 j (by omega)) hδj.le,
              Finset.sum_range_succ _ (j + 1)]
  intro k hk w hw
  refine (hchain k hk w hw).trans_le (ENNReal.ofReal_le_ofReal
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i hi _ =>
      (hδ i (by have := Finset.mem_range.mp hi; omega)).le))

end DifferentialGeometry.Topology
