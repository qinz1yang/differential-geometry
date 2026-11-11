module

public import Mathlib.Topology.EMetricSpace.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

namespace DifferentialGeometry.Topology

theorem edist_le_nat_mul_of_chain {M : Type*} [PseudoEMetricSpace M] (p : ℕ → M) {r₀ : ℝ}
    (hr₀ : 0 ≤ r₀) {N : ℕ}
    (hchain : ∀ k < N, edist (p k) (p (k + 1)) < ENNReal.ofReal r₀) :
    ∀ k ≤ N, edist (p 0) (p k) ≤ ENNReal.ofReal (k * r₀) := by
  intro k
  induction k with
  | zero =>
      intro _
      rw [edist_self]
      exact zero_le
  | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hchain k (by omega)
      calc
        edist (p 0) (p (k + 1)) ≤ edist (p 0) (p k) + edist (p k) (p (k + 1)) :=
          edist_triangle _ _ _
        _ ≤ ENNReal.ofReal (k * r₀) + ENNReal.ofReal r₀ := add_le_add h1 h2.le
        _ = ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * r₀) := by
            rw [← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg k) hr₀) hr₀]
            congr 1
            push_cast
            ring

end DifferentialGeometry.Topology
