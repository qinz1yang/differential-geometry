module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Connected.PathConnected

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Metric

theorem isPathConnected_ball_of_approximate_paths {X : Type*} [MetricSpace X]
    (hX : ∀ x y : X, ∀ R : ℝ, dist x y < R →
      ∃ γ : ℝ → X, ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧ γ 0 = x ∧ γ 1 = y ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, dist x (γ t) < R)
    (p : X) {r : ℝ} (hr : 0 < r) : IsPathConnected (Metric.ball p r) := by
  refine ⟨p, Metric.mem_ball_self hr, ?_⟩
  intro q hq
  have hpq : dist p q < r := by simpa only [Metric.mem_ball, dist_comm] using hq
  obtain ⟨γ, hγ, hzero, hone, hbound⟩ := hX p q r hpq
  let η : Path p q := ⟨⟨fun t => γ t, hγ.domRestrict⟩, hzero, hone⟩
  refine ⟨η, fun t => ?_⟩
  have hmem : dist p (γ t) < r := hbound t t.property
  change dist (γ (t : ℝ)) p < r
  rw [dist_comm]
  exact hmem

end Metric
