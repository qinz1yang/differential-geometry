module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Metric

namespace DifferentialGeometry.Topology

variable {X : Type*} [PseudoMetricSpace X]

structure Ray (x : X) where
  length : ℝ
  length_pos : 0 < length
  point : ℝ → X
  radial : ∀ s ∈ Ioc (0 : ℝ) length, dist (point s) x = s

theorem subset_closedBall_iff_forall_rayLength_le {S : Set X} {x : X} {r : ℝ}
    (hrays : ∀ y ∈ S, ∃ a : Ray x, a.point a.length = y) :
    S ⊆ closedBall x r ↔
      ∀ a : Ray x, a.point a.length ∈ S → a.length ≤ r := by
  constructor
  · intro h a ha
    have hd : dist (a.point a.length) x ≤ r := by
      simpa only [mem_closedBall, dist_comm] using h ha
    rwa [a.radial a.length ⟨a.length_pos, le_rfl⟩] at hd
  · intro h y hy
    obtain ⟨a, ha⟩ := hrays y hy
    have hle : a.length ≤ r := h a (by rwa [ha])
    have hd : dist (a.point a.length) x ≤ r := by
      rwa [a.radial a.length ⟨a.length_pos, le_rfl⟩]
    rw [mem_closedBall]
    simpa only [← ha, dist_comm] using hd

end DifferentialGeometry.Topology
