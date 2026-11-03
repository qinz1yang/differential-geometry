module

public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

noncomputable section

open Set
open scoped NNReal

namespace DifferentialGeometry.Analysis

theorem dist_projectedFixedPoint_le
    {X : Type*} [MetricSpace X] {x xN : X} {P : X → X} {L : ℝ}
    (hL : L < 1) (h : dist xN (P x) ≤ L * dist xN x) :
    dist xN x ≤ (1 - L)⁻¹ * dist (P x) x := by
  have hpos : 0 < 1 - L := by linarith
  have htri : dist xN x ≤ L * dist xN x + dist (P x) x := by
    calc dist xN x ≤ dist xN (P x) + dist (P x) x := dist_triangle _ _ _
      _ ≤ L * dist xN x + dist (P x) x := by linarith
  rw [inv_mul_eq_div, le_div_iff₀ hpos]
  nlinarith

theorem dist_projectedFixedPoint_le_of_lipschitzWith
    {X : Type*} [MetricSpace X] {T P : X → X} {L : ℝ≥0}
    (hT : LipschitzWith L T) (hL : (L : ℝ) < 1) (hP : LipschitzWith 1 P)
    {x xN : X} (hx : T x = x) (hxN : P (T xN) = xN) :
    dist xN x ≤ (1 - (L : ℝ))⁻¹ * dist (P x) x := by
  refine dist_projectedFixedPoint_le (L := (L : ℝ)) hL ?_
  calc dist xN (P x) = dist (P (T xN)) (P (T x)) := by rw [hxN, hx]
    _ ≤ 1 * dist (T xN) (T x) := by
        simpa using hP.dist_le_mul (T xN) (T x)
    _ ≤ 1 * ((L : ℝ) * dist xN x) := by
        exact mul_le_mul_of_nonneg_left (hT.dist_le_mul xN x) zero_le_one
    _ = (L : ℝ) * dist xN x := one_mul _

end DifferentialGeometry.Analysis

end
