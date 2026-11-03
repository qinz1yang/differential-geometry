module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Geometry.Metric

theorem edist_eq_mul_of_minimizing_geodesic
    {X : Type*} [PseudoEMetricSpace X] {γ : ℝ → X} {x y : X} {L : ℝ}
    (hγ0 : γ 0 = x) (hγ1 : γ 1 = y)
    (hmin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      edist (γ s) (γ t) = ENNReal.ofReal (|s - t| * L))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    edist x (γ s) = ENNReal.ofReal (s * L) ∧
      edist (γ s) y = ENNReal.ofReal ((1 - s) * L) := by
  constructor
  · rw [← hγ0, hmin 0 (by norm_num) s hs, zero_sub, abs_neg, abs_of_nonneg hs.1]
  · rw [← hγ1, hmin s hs 1 (by norm_num), abs_of_nonpos (by linarith [hs.2]), neg_sub]

end DifferentialGeometry.Geometry.Metric
