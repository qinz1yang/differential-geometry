module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Order.Compact

@[expose] public section

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace DifferentialGeometry

theorem exists_isMinOn_of_compact_complement {X : Type*} [TopologicalSpace X] {Φ : X → ℝ}
    (hΦ : Continuous Φ) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty) {y : X}
    (hyK : y ∈ K) (hout : ∀ z : X, z ∉ K → Φ y ≤ Φ z) :
    ∃ x, ∀ z, Φ x ≤ Φ z := by
  obtain ⟨x, hxK, hxmin⟩ := hK.exists_isMinOn hKne hΦ.continuousOn
  refine ⟨x, fun z => ?_⟩
  by_cases hz : z ∈ K
  · exact hxmin hz
  · exact (hxmin hyK).trans (hout z hz)

theorem exists_isMinOn_of_proper_boundedBelow {X : Type*} [TopologicalSpace X] [Nonempty X]
    {Φ : X → ℝ} (hΦ : Continuous Φ) (hproper : IsProperMap Φ) (hbdd : BddBelow (range Φ)) :
    ∃ x, ∀ y, Φ x ≤ Φ y := by
  let x₀ : X := Classical.choice (inferInstance : Nonempty X)
  obtain ⟨a, ha⟩ := hbdd
  let K : Set X := Φ ⁻¹' Set.Icc a (Φ x₀)
  have hK : IsCompact K := hproper.isCompact_preimage isCompact_Icc
  have hx₀K : x₀ ∈ K := ⟨ha (mem_range_self x₀), le_rfl⟩
  apply exists_isMinOn_of_compact_complement hΦ hK ⟨x₀, hx₀K⟩ hx₀K
  intro z hz
  have haz : a ≤ Φ z := ha (mem_range_self z)
  have hnot : ¬ Φ z ≤ Φ x₀ := by
    intro hle
    exact hz ⟨haz, hle⟩
  exact (lt_of_not_ge hnot).le

end DifferentialGeometry
