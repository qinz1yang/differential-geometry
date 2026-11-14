module

public import DifferentialGeometry.Geometry.MinimalSurface.NeckExclusion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.NeckBandEstimates

@[expose] public section

set_option autoImplicit false

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {h : SmoothRiemannianMetric ThreeModel M} {δ : ℝ} {k : ℕ}

omit [SigmaCompactSpace M] in
theorem not_mem_middle_sphere_of_normalizedNeck (N : NormalizedNeck h δ k) (hk : 2 ≤ k)
    (hδ : δ ≤ 1 / 8646) {q : C(closedDisk, M)} (hq : DiskSmoothInterior (E := ThreeSpace) q)
    (htrace : ∀ θ : loopCircle, diskTrace q θ ∉
      closure {p : M | p ∈ Set.range (N.chart : neckBuffer δ → M) ∧ |N.height p| < 20})
    (hIMS05 : ∀ (z₀ : ℂ) (r : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < r →
      IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧
        MinimalSurface.diskEDist (scaleMetric N.scale N.scale_pos h) q z₀ z ≤ ENNReal.ofReal r} →
      (∃ z ∈ Metric.ball (0 : ℂ) 1,
        MinimalSurface.diskEDist (scaleMetric N.scale N.scale_pos h) q z₀ z = ENNReal.ofReal r) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        MinimalSurface.diskEDist (scaleMetric N.scale N.scale_pos h) q z₀ z ≤ ENNReal.ofReal r →
        ∀ᶠ w in 𝓝 z, 1 / 2 ≤
          metricScalarAt (scaleMetric N.scale N.scale_pos h) (diskExtension q w)) →
      r ≤ 2 * Real.pi * Real.sqrt (2 / (3 * (1 / 2)))) :
    ∀ ζ : closedDisk, ¬ (q ζ ∈ Set.range (N.chart : neckBuffer δ → M) ∧
      N.height (q ζ) = 0) := by
  obtain ⟨hopen, hsm, hcl, hR, hdz⟩ := N.band_estimates hk hδ
  exact MinimalSurface.not_mem_middle_sphere_of_stability_bound (scaleMetric N.scale N.scale_pos h) hq
    hopen (hsm.of_le (by exact_mod_cast le_top)) hcl hdz hR htrace hIMS05

end DifferentialGeometry.RicciFlow.LongTime
