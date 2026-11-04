module

public import DifferentialGeometry.Topology.Compactness.Tube

@[expose] public section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem exists_short_prod_image_subset_of_compact {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {S : Set X} (hS : IsCompact S)
    {T V O : Set Y} {a b : ℝ} (hab : a < b) {f : X × ℝ → Y}
    (hf : ContinuousOn f (S ×ˢ Set.Icc a b))
    (hV : MapsTo f (S ×ˢ Set.Icc a b) V)
    (ha : ∀ x ∈ S, f (x, a) ∈ T)
    (hO : O ∈ 𝓝ˢ[V] T) :
    ∃ c : ℝ, a < c ∧ c ≤ b ∧ f '' (S ×ˢ Set.Icc a c) ⊆ O :=
  IsCompact.exists_image_prod_Icc_subset hS hab hf hV ha hO

end DifferentialGeometry.Topology
