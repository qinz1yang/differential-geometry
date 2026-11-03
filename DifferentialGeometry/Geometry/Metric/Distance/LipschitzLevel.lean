module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Geometry

theorem le_sub_dist_of_lipschitz_level_curve {X : Type*} [PseudoMetricSpace X] {p : X}
    {η : X → ℝ} {ε : NNReal} (hlip : LipschitzWith ε (fun x => η x - dist p x)) {γ : ℝ → X}
    {L s t : ℝ} (hγ : dist (γ s) (γ t) ≤ L * (t - s)) (hs : η (γ s) = s)
    (ht : η (γ t) = t) :
    (1 - ε * L) * (t - s) ≤ dist p (γ t) - dist p (γ s) := by
  have h := hlip.dist_le_mul (γ t) (γ s)
  rw [Real.dist_eq, ht, hs, dist_comm (γ t) (γ s)] at h
  have h2 := (abs_le.mp (h.trans (mul_le_mul_of_nonneg_left hγ ε.2))).2
  linarith

end DifferentialGeometry.Geometry
