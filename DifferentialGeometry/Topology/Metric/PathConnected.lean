module

public import Mathlib.Topology.Connected.PathConnected

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology

namespace DifferentialGeometry.Topology

theorem pathConnectedSpace_of_forall_exists_distance_segment {Y : Type*} [MetricSpace Y]
    (y₀ : Y)
    (h : ∀ a b : Y, ∃ f : Set.Icc (0 : ℝ) 1 → Y,
      Continuous f ∧ f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (f s) (f t) = dist a b * dist s t) :
    PathConnectedSpace Y := by
  refine ⟨⟨y₀⟩, fun a b => ?_⟩
  obtain ⟨f, hf, h0, h1, -⟩ := h a b
  exact ⟨⟨⟨f, hf⟩, h0, h1⟩⟩

end DifferentialGeometry.Topology
