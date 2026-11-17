module

public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

open Set Filter
open scoped Topology

theorem IsProperMap.of_eventuallyEq_cocompact {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f g : X → Y} (hf : IsProperMap f) (hg : Continuous g)
    (heq : g =ᶠ[cocompact X] f) : IsProperMap g := by
  obtain ⟨K, hK, hKeq⟩ := mem_cocompact.mp heq
  rw [isProperMap_iff_ultrafilter_of_t2]
  refine ⟨hg, ?_⟩
  intro U y hy
  by_cases hUK : K ∈ U
  · obtain ⟨x, _, hx⟩ := hK.ultrafilter_le_nhds' U hUK
    exact ⟨x, hx⟩
  · have hUKc : Kᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hUK
    have heqU : g =ᶠ[U] f := by
      filter_upwards [hUKc] with x hx
      exact hKeq hx
    obtain ⟨x, _, hx⟩ := hf.ultrafilter_le_nhds_of_tendsto (hy.congr' heqU)
    exact ⟨x, hx⟩

namespace DifferentialGeometry.Topology

theorem isCompact_inter_preimage {H E : Type*} [TopologicalSpace H] [TopologicalSpace E]
    (V : Set H) (κ : H → E) (D : Set E) (φ : E → H)
    (hφ : ContinuousOn φ D) (hinv : InvOn φ κ V D) (hmaps : MapsTo φ D V) {K : Set E}
    (hKD : K ⊆ D) (hK : IsCompact K) : IsCompact (V ∩ κ ⁻¹' K) := by
  have heq : V ∩ κ ⁻¹' K = φ '' K := by
    ext w
    constructor
    · rintro ⟨hw, hwK⟩
      exact ⟨κ w, hwK, hinv.1 hw⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨hmaps (hKD hb), by rw [mem_preimage, hinv.2 (hKD hb)]; exact hb⟩
  rw [heq]
  exact hK.image_of_continuousOn (hφ.mono hKD)

end DifferentialGeometry.Topology
