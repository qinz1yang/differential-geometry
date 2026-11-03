module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

open Set Metric

namespace DifferentialGeometry.Topology

theorem exists_isOpen_inter_preimage_subset_ball_union_of_compact {X M : Type*}
    [PseudoMetricSpace X] [TopologicalSpace M] [T2Space M]
    {f : X → M} {S : Set X} (hS : IsCompact S) (hf : ContinuousOn f S)
    {x₁ x₂ : X} {y : M} (hfib : ∀ x ∈ S, f x = y → x = x₁ ∨ x = x₂)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ O : Set M, IsOpen O ∧ y ∈ O ∧ S ∩ f ⁻¹' O ⊆ ball x₁ ρ ∪ ball x₂ ρ := by
  set K : Set X := S \ (ball x₁ ρ ∪ ball x₂ ρ) with hK
  have hKc : IsCompact K := hS.diff (isOpen_ball.union isOpen_ball)
  have hfK : IsCompact (f '' K) := hKc.image_of_continuousOn (hf.mono sdiff_subset)
  refine ⟨(f '' K)ᶜ, hfK.isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨x, ⟨hxS, hxb⟩, hxy⟩
    rcases hfib x hxS hxy with rfl | rfl
    · exact hxb (Or.inl (mem_ball_self hρ))
    · exact hxb (Or.inr (mem_ball_self hρ))
  · rintro x ⟨hxS, hxO⟩
    by_contra hxb
    exact hxO ⟨x, ⟨hxS, hxb⟩, rfl⟩

end DifferentialGeometry.Topology
