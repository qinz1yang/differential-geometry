module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Normed.Module.Connected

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


theorem norm_unbounded_of_snd {Z : Set (ℝ × ℝ)} (h : ∀ y : ℝ, ∃ z ∈ Z, y ≤ |z.2|) :
    ∀ R : ℝ, ∃ z ∈ Z, R < ‖z‖ := by
  intro R
  obtain ⟨z, hz, hzR⟩ := h (R + 1)
  exact ⟨z, hz, by
    have : |z.2| ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    linarith⟩

end DifferentialGeometry.Topology
