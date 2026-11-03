module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Separation.Regular

@[expose] public section

noncomputable section

open Set Topology

namespace DifferentialGeometry.Topology

theorem exists_isOpen_closure_preimage_subset {B E : Type*} [TopologicalSpace B]
    [TopologicalSpace E] [LocallyCompactSpace B] [T2Space E] {pi : E → B}
    (hpi : IsProperMap pi) {c : B} {O : Set E} (hO : IsOpen O)
    (hcO : pi ⁻¹' {c} ⊆ O) {V0 : Set B} (hV0 : IsOpen V0) (hc : c ∈ V0) :
    ∃ V : Set B, IsOpen V ∧ c ∈ V ∧ V ⊆ V0 ∧
      closure (pi ⁻¹' V) ⊆ O ∩ pi ⁻¹' V0 := by
  have : WeaklyLocallyCompactSpace E :=
    ⟨fun x => by
      obtain ⟨L, hL, hLx⟩ := exists_compact_mem_nhds (pi x)
      exact ⟨pi ⁻¹' L, hpi.isCompact_preimage hL, hpi.continuous.continuousAt hLx⟩⟩
  have : RegularSpace E := inferInstance
  have hfib : IsCompact (pi ⁻¹' {c}) := hpi.isCompact_preimage isCompact_singleton
  have hUopen : IsOpen (O ∩ pi ⁻¹' V0) := hO.inter (hV0.preimage hpi.continuous)
  have hfibU : pi ⁻¹' {c} ⊆ O ∩ pi ⁻¹' V0 := by
    intro x hx
    exact ⟨hcO hx, by simpa [mem_singleton_iff.mp hx] using hc⟩
  obtain ⟨W, hWopen, hfibW, hclW⟩ :=
    hfib.exists_isOpen_closure_subset (hUopen.mem_nhdsSet.mpr hfibU)
  have hWclosed : IsClosed (pi '' Wᶜ) := hpi.isClosedMap Wᶜ hWopen.isClosed_compl
  refine ⟨V0 ∩ (pi '' Wᶜ)ᶜ, hV0.inter hWclosed.isOpen_compl, ⟨hc, ?_⟩,
    inter_subset_left, ?_⟩
  · rw [mem_compl_iff]
    rintro ⟨x, hxW, hxc⟩
    exact hxW (hfibW (by simp [hxc]))
  · intro x hx
    have hsub : pi ⁻¹' (V0 ∩ (pi '' Wᶜ)ᶜ) ⊆ W := by
      intro y hy
      by_contra hyW
      exact hy.2 ⟨y, hyW, rfl⟩
    exact hclW (closure_mono hsub hx)

end DifferentialGeometry.Topology
