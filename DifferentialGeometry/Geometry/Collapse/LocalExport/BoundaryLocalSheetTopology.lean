module

public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import DifferentialGeometry.Topology.Proper.Embedding

@[expose] public section

set_option autoImplicit false

open Set Function Filter Topology

namespace DifferentialGeometry.Geometry.Collapse

theorem isEmbedding_of_proper_factor {M Y' Y : Type*} [TopologicalSpace M]
    [TopologicalSpace Y'] [MetricSpace Y] {X : Set M} {f₀ : M → Y'} {Θ : Y' → Y}
    (hf₀ : ContinuousOn f₀ X) (hΘ : ContinuousOn Θ (f₀ '' X))
    (hprop : ∀ K ⊆ Θ '' (f₀ '' X), IsCompact K →
      IsCompact (X ∩ (fun p => Θ (f₀ p)) ⁻¹' K))
    (hinj : ∀ p ∈ X, ∀ p' ∈ X, Θ (f₀ p) = Θ (f₀ p') → f₀ p = f₀ p') :
    Topology.IsEmbedding (fun x : f₀ '' X => Θ x) := by
  exact DifferentialGeometry.Topology.isEmbedding_of_proper_factor hf₀ hΘ hprop hinj

end DifferentialGeometry.Geometry.Collapse
