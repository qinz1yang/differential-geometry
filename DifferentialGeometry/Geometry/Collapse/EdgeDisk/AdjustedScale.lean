module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Geometry.Collapse.EdgeDisk

theorem adjustedScale_constant_le {L b N c S : ℝ} (hL : 0 ≤ L) (hb : 0 ≤ b) (hN : 0 ≤ N)
    (hc : 0 ≤ c) (hS : 0 < S) :
    80 / 3 ≤ 100 * (L + 1) * (1 + b + N * c / S) ∧
      1 + 80 * N * c * L / (3 * S) + 80 / 3 * (b * L) ≤
        100 * (L + 1) * (1 + b + N * c / S) := by
  have hq : 0 ≤ N * c / S := div_nonneg (mul_nonneg hN hc) hS.le
  have hrw : 80 * N * c * L / (3 * S) = 80 / 3 * L * (N * c / S) := by
    field_simp
  rw [hrw]
  constructor
  · nlinarith [mul_nonneg hL hb, mul_nonneg hL hq]
  · nlinarith [mul_nonneg hL hb, mul_nonneg hL hq]

end DifferentialGeometry.Geometry.Collapse.EdgeDisk
