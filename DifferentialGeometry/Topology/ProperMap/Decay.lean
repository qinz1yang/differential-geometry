module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

set_option autoImplicit false

open Set Filter Metric
open scoped Topology

namespace DifferentialGeometry.Topology

theorem exists_compact_exceptional_ball_of_decay {X : Type*} [MetricSpace X] [ProperSpace X]
    {f : X → ℝ} (p : X)
    (hdecay : ∀ eps : ℝ, 0 < eps → ∃ D : ℝ, 0 < D ∧
      ∀ x : X, D ≤ dist p x → f x ≤ eps) {eps : ℝ} (heps : 0 < eps) :
    ∃ D : ℝ, 0 < D ∧ IsCompact (closedBall p D) ∧
      ∀ x : X, x ∉ closedBall p D → f x ≤ eps := by
  obtain ⟨D, hD, hfar⟩ := hdecay eps heps
  refine ⟨D, hD, isCompact_closedBall p D, ?_⟩
  intro x hx
  have hx' : D < dist x p := by simpa using hx
  exact hfar x (by rw [dist_comm]; exact hx'.le)

end DifferentialGeometry.Topology
