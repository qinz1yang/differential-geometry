module

public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

set_option autoImplicit false

open Set Metric Topology

namespace Metric

theorem locallyCompactSpace_subtype_of_compact_closedBalls
    {X : Type*} [MetricSpace X] {U : Set X}
    (hcompact : ∀ p ∈ U, ∃ r : ℝ, 0 < r ∧ closedBall p r ⊆ U ∧ IsCompact (closedBall p r)) :
    LocallyCompactSpace U := by
  let : WeaklyLocallyCompactSpace U := ⟨fun p => by
    obtain ⟨r, hr, hsub, hK⟩ := hcompact p p.property
    refine ⟨(Subtype.val : U → X) ⁻¹' closedBall (p : X) r, ?_, ?_⟩
    · exact IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
        (by simpa only [Subtype.range_val] using hsub)
    · exact continuous_subtype_val.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ hr)⟩
  infer_instance

end Metric

namespace IsCompact

theorem exists_isOpen_isCompact_closure_subset_compl
    {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    {K F : Set X} (hK : IsCompact K) (hF : IsClosed F) (hKF : Disjoint K F) :
    ∃ O : Set X, IsOpen O ∧ K ⊆ O ∧ IsCompact (closure O) ∧ closure O ⊆ Fᶜ := by
  have hKF' : K ⊆ Fᶜ := by
    intro p hp
    exact fun hpF => Set.disjoint_left.mp hKF hp hpF
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hF.isOpen_compl hKF'
  obtain ⟨η, hη, hηc⟩ := hK.exists_isCompact_cthickening
  let r := min δ η
  have hr : 0 < r := lt_min hδ hη
  refine ⟨Metric.thickening r K, Metric.isOpen_thickening,
    Metric.self_subset_thickening hr K, ?_, ?_⟩
  · exact hηc.of_isClosed_subset isClosed_closure
      ((Metric.closure_thickening_subset_cthickening r K).trans
        (Metric.cthickening_mono (min_le_right _ _) K))
  · exact (Metric.closure_thickening_subset_cthickening r K).trans
      ((Metric.cthickening_mono (min_le_left _ _) K).trans hsub)

end IsCompact
