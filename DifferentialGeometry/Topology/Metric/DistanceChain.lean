module

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Topology.EMetricSpace.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped ENNReal

namespace DifferentialGeometry.Topology

theorem edist_le_add_of_chain {X : ℕ → Type*} [∀ k, PseudoEMetricSpace (X k)]
    {P Q : ∀ k, X k} {t : ℕ → ℝ} {Lambda : ℝ} (hLambda : 0 ≤ Lambda) (ht : Monotone t)
    (hstep : ∀ k, edist (P k) (Q k) ≤ edist (P (k + 1)) (Q (k + 1)) +
      ENNReal.ofReal (Lambda * (t (k + 1) - t k))) :
    ∀ n, edist (P 0) (Q 0) ≤ edist (P n) (Q n) +
      ENNReal.ofReal (Lambda * (t n - t 0)) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc edist (P 0) (Q 0) ≤ edist (P n) (Q n) +
          ENNReal.ofReal (Lambda * (t n - t 0)) := ih
      _ ≤ (edist (P (n + 1)) (Q (n + 1)) +
            ENNReal.ofReal (Lambda * (t (n + 1) - t n))) +
            ENNReal.ofReal (Lambda * (t n - t 0)) := add_le_add (hstep n) le_rfl
      _ = edist (P (n + 1)) (Q (n + 1)) +
            ENNReal.ofReal (Lambda * (t (n + 1) - t 0)) := by
        rw [add_assoc, ← ENNReal.ofReal_add
          (mul_nonneg hLambda (sub_nonneg.mpr (ht (Nat.le_succ n))))
          (mul_nonneg hLambda (sub_nonneg.mpr (ht (Nat.zero_le n)))),
          show Lambda * (t (n + 1) - t n) + Lambda * (t n - t 0) =
            Lambda * (t (n + 1) - t 0) by ring]

end DifferentialGeometry.Topology
