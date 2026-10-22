import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6EventClosedWindowIdentC12A

set_option autoImplicit false

noncomputable section

open Set Bundle Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

private local instance : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp⟩

theorem survivorSlab_closedWindowGram_C12A (H : ObservedHistory.{u})
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last) (i : Fin H.eventCount)
    (hf : first ≤ i.castSucc) (hl : i.succ ≤ last) {c : ℝ} (hc : H.time i.castSucc ≤ c)
    (hcs : c < H.time i.succ)
    (x₀ : H.backwardSurvivorDomain first last hle) (j k : Fin (Module.finrank ℝ ThreeSpace)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × H.backwardSurvivorDomain first last hle =>
        Tensor.Coordinates.chartGramMatrix
          (H.backwardSurvivorSlabMetric first last hle i hf hl q.1) x₀ q.2 j k)
      (Icc c (H.time i.succ) ×ˢ
        (trivializationAt ThreeSpace (TangentSpace ThreeModel) x₀).baseSet) :=
  chartGramMatrix_closedWindow_extended_C12A (H.event i).terminal
    (H.backwardSurvivorTerminalMap first last hle i hf hl)
    (H.backwardSurvivorTerminalMap_isLocalDiffeomorph first last hle i hf hl)
    (H.backwardSurvivorSlabMetric first last hle i hf hl) hc hcs
    (fun v _ hv => by
      change localPullMetric _ _ _ = localPullMetric _ _ _
      rw [(H.event i).terminal.extendedMetric_before hv])
    (by
      change localPullMetric _ _ _ = localPullMetric _ _ _
      rw [OrientedThreeStage.IncomingSlab.TerminalLimitMetric.extendedMetric_terminal])
    x₀ j k

end DifferentialGeometry.RicciFlow.LongTime
