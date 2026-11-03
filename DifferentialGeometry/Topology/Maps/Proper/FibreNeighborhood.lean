module

public import Mathlib.Topology.Maps.Basic

@[expose] public section

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem exists_isOpen_fibre_subset_of_isClosedMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsClosedMap f) {N : Set X} (hN : IsOpen N)
    {y₀ : Y} (hfib : f ⁻¹' {y₀} ⊆ N) :
    ∃ U : Set Y, IsOpen U ∧ y₀ ∈ U ∧ f ⁻¹' U ⊆ N := by
  have hev : ∀ᶠ y in 𝓝 y₀, ∀ x ∈ f ⁻¹' {y}, x ∈ N :=
    hf.eventually_nhds_fiber y₀ fun x hx => hN.mem_nhds (hfib hx)
  rw [eventually_nhds_iff] at hev
  obtain ⟨U, hUN, hUo, hyU⟩ := hev
  exact ⟨U, hUo, hyU, fun x hx => hUN (f x) hx x rfl⟩

end DifferentialGeometry.Topology
