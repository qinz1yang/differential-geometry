module

public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Normed.Group.Real

@[expose] public section

set_option autoImplicit false

open Set Filter Metric
open scoped Topology

namespace DifferentialGeometry.Topology

theorem isProperMap_slab_coord {X : Type*} [TopologicalSpace X] [T2Space X] {W : Set X}
    {η : X → ℝ} (hη : ContinuousOn η W) {r : ℝ} {K : Set X} (hK : IsCompact K)
    (hKW : K ⊆ W) (hencl : ∀ x ∈ W, η x ∈ ball 0 r → x ∈ K) :
    IsProperMap (fun x : {x // x ∈ W ∧ η x ∈ ball 0 r} =>
      (⟨η x, x.2.2⟩ : {y : ℝ // y ∈ ball 0 r})) := by
  let _ : LocallyCompactSpace {y : ℝ // y ∈ ball 0 r} := isOpen_ball.locallyCompactSpace
  rw [_root_.isProperMap_iff_isCompact_preimage]
  refine ⟨?_, ?_⟩
  · exact Continuous.subtype_mk (hη.comp_continuous continuous_subtype_val (fun x => x.2.1))
      (fun x => x.2.2)
  · intro C hC
    let G : Set ℝ := Subtype.val '' C
    have hG : IsCompact G := hC.image continuous_subtype_val
    have himage : Subtype.val '' ((fun x : {x // x ∈ W ∧ η x ∈ ball 0 r} =>
        (⟨η x, x.2.2⟩ : {y : ℝ // y ∈ ball 0 r})) ⁻¹' C) = K ∩ η ⁻¹' G := by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hu' := hu
        rw [mem_preimage] at hu'
        exact ⟨hencl u.1 u.2.1 u.2.2, ⟨_, hu', rfl⟩⟩
      · rintro ⟨hxK, c, hc, hcx⟩
        have hxW : x ∈ W := hKW hxK
        have hxball : η x ∈ ball 0 r := hcx ▸ c.2
        refine ⟨⟨x, hxW, hxball⟩, ?_, rfl⟩
        have hsub : (⟨η x, hxball⟩ : {y : ℝ // y ∈ ball 0 r}) = c := Subtype.ext hcx.symm
        change (⟨η x, hxball⟩ : {y : ℝ // y ∈ ball 0 r}) ∈ C
        rw [hsub]
        exact hc
    rw [Subtype.isCompact_iff, himage]
    exact hK.of_isClosed_subset ((hη.mono hKW).preimage_isClosed_of_isClosed hK.isClosed
      hG.isClosed) inter_subset_left

theorem isProperMap_slab_coord_of_closedBall {X : Type*} [PseudoMetricSpace X] [T2Space X]
    {η : X → ℝ} (hη : Continuous η) {p : X} {L a r : ℝ} (hr : r < L)
    (hcpt : IsCompact (closedBall p r))
    (hencl : ∀ x ∈ ball p L, η x ∈ ball 0 a → dist x p ≤ r) :
    IsProperMap (fun x : {x // x ∈ ball p L ∧ η x ∈ ball 0 a} =>
      (⟨η x, x.2.2⟩ : {y : ℝ // y ∈ ball 0 a})) := by
  apply isProperMap_slab_coord hη.continuousOn (W := ball p L) (K := closedBall p r) hcpt
  · intro x hx
    rw [mem_ball]
    exact lt_of_le_of_lt (by simpa [mem_closedBall] using hx) hr
  · exact hencl

end DifferentialGeometry.Topology
