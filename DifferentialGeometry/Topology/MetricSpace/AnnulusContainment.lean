module

public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.SpanningDisk

@[expose] public section

noncomputable section

open Set Metric

namespace DifferentialGeometry.Topology

theorem exists_annulus_mapsTo_of_boundary
    {M : Type*} [TopologicalSpace M] (u : C(closedDisk, M))
    {V : Set M} (hV : IsOpen V)
    (hboundary : ∀ z : closedDisk, ‖(z : ℂ)‖ = 1 → u z ∈ V) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      MapsTo u {z : closedDisk | r ≤ ‖(z : ℂ)‖} V := by
  let K : Set closedDisk := (u ⁻¹' V)ᶜ
  have hK : IsCompact K := (hV.preimage u.continuous).isClosed_compl.isCompact
  by_cases hnonempty : K.Nonempty
  · obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hnonempty
      (continuous_norm.comp continuous_subtype_val).continuousOn
    have hnorm : ‖(z₀ : ℂ)‖ < 1 := by
      apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp z₀.property)
      intro heq
      exact hz₀ (hboundary z₀ heq)
    refine ⟨(‖(z₀ : ℂ)‖ + 1) / 2, by positivity, by linarith, ?_⟩
    intro z hz
    by_contra hnot
    have hzK : z ∈ K := hnot
    have hle : ‖(z : ℂ)‖ ≤ ‖(z₀ : ℂ)‖ := hmax hzK
    have hzr : (‖(z₀ : ℂ)‖ + 1) / 2 ≤ ‖(z : ℂ)‖ := hz
    linarith
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    intro z hz
    by_contra hnot
    exact hnonempty ⟨z, hnot⟩

end DifferentialGeometry.Topology
