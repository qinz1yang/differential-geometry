module

public import DifferentialGeometry.Geometry.MinimalSurface.NeckExclusion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingSliceBandEstimates

public section

set_option autoImplicit false

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {δ : ℝ} {k : ℕ}
  {neck : Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ k} {r : ℝ}

theorem not_mem_middle_sphere_of_slice (B : IncomingBackwardNeck H i neck r)
    (hk : 2 ≤ k) (hδ : δ ≤ 1 / 40000) :
    ∃ d : ℝ, 0 < d ∧ ∀ s : ℝ, H.time i.succ - d ≤ s → s < H.time i.succ →
      ∀ q : C(closedDisk, (H.stage i.castSucc).Carrier),
        DiskSmoothInterior (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) q →
        (∀ θ : loopCircle, diskTrace q θ ∉
          closure {p : (H.stage i.castSucc).Carrier |
            p ∈ Set.range B.sliceChart ∧ |B.sliceHeight p| < 20}) →
        (∀ (z₀ : ℂ) (ρ : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < ρ →
          IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧
            MinimalSurface.diskEDist (B.sliceMetric s) q z₀ z ≤ ENNReal.ofReal ρ} →
          (∃ z ∈ Metric.ball (0 : ℂ) 1,
            MinimalSurface.diskEDist (B.sliceMetric s) q z₀ z = ENNReal.ofReal ρ) →
          (∀ z ∈ Metric.ball (0 : ℂ) 1,
            MinimalSurface.diskEDist (B.sliceMetric s) q z₀ z ≤ ENNReal.ofReal ρ →
            ∀ᶠ w in 𝓝 z, 1 / 2 ≤
              metricScalarAt (B.sliceMetric s) (diskExtension q w)) →
          ρ ≤ 2 * Real.pi * Real.sqrt (2 / (3 * (1 / 2)))) →
        ∀ ζ : closedDisk, ¬ (q ζ ∈ Set.range B.sliceChart ∧ B.sliceHeight (q ζ) = 0) := by
  obtain ⟨d, hd, h⟩ := B.slice_band_estimates_half hk hδ
  refine ⟨d, hd, fun s hs1 hs2 q hq htrace hIMS05 => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h s hs1 hs2
  exact MinimalSurface.not_mem_middle_sphere_of_stability_bound (B.sliceMetric s) hq h1
    (h2.of_le (by exact_mod_cast le_top)) h3 h5 h4 htrace hIMS05

end DifferentialGeometry.RicciFlow.LongTime
