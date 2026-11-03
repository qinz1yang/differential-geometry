module

public import Mathlib.Topology.NhdsWithin

@[expose] public section

open Set Filter Topology

namespace DifferentialGeometry.Topology

theorem eventually_exists_preimage_of_nhds_le_map
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {x : X} {S : Set X} {T : Set Y} {P : X → Prop}
    (hopen : 𝓝 (f x) ≤ Filter.map f (𝓝 x))
    (hpre : f ⁻¹' T ⊆ S) (hP : ∀ᶠ z in 𝓝[S] x, P z) :
    ∀ᶠ w in 𝓝[T] (f x), ∃ z, f z = w ∧ z ∈ S ∧ P z := by
  rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hP with ⟨U, hU, hUP⟩
  have himage : f '' U ∈ 𝓝 (f x) := hopen (Filter.image_mem_map hU)
  apply eventually_nhdsWithin_iff.mpr
  refine Filter.mem_of_superset himage ?_
  rintro w ⟨z, hz, rfl⟩ hw
  exact ⟨z, rfl, hpre hw, hUP ⟨hz, hpre hw⟩⟩

end DifferentialGeometry.Topology
