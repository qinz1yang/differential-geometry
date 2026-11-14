module

public import DifferentialGeometry.Geometry.MinimalSurface.DiskDistance
public import DifferentialGeometry.Geometry.Geodesic.ConformalPlane.SphereStabilityRadius

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal Topology

open DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.Geometry.MinimalSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem radius_bound_of_eigen [FiniteDimensional ℝ E]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {q : C(closedDisk, M)}
    (hq : DiskSmoothInterior (E := E) q)
    (hconf : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension q) z)
    (himm : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) z))
    {σ : ℝ} (hσ : 0 < σ)
    (hU : ∀ (z₀ : ℂ) (r : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < r →
      IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧
        diskEDist g q z₀ z ≤ ENNReal.ofReal r} →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, diskEDist g q z₀ z ≤ ENNReal.ofReal r →
        ∀ᶠ w in 𝓝 z, σ ≤ metricScalarAt g (diskExtension q w)) →
      ∃ (Ω : Set ℂ) (u qq : ℂ → ℝ) (μ : ℝ), IsOpen Ω ∧ Ω ⊆ Metric.ball (0 : ℂ) 1 ∧
        {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧ diskEDist g q z₀ z ≤ ENNReal.ofReal r} ⊆ Ω ∧
        ContDiffOn ℝ ∞ u Ω ∧ (∀ z ∈ Ω, 0 < u z) ∧ ContinuousOn qq Ω ∧ 0 ≤ μ ∧
        (∀ z ∈ Ω, (diskEDist g q z₀ z).toReal ≤ r → σ / 2 ≤ qq z) ∧
        ∀ z ∈ Ω, (diskEDist g q z₀ z).toReal ≤ r →
          Laplacian.laplacian u z = diskConformalFactor g q z *
            (-Laplacian.laplacian (fun p => Real.log (diskConformalFactor g q p)) z /
              (2 * diskConformalFactor g q z) - qq z - μ) * u z) :
    ∀ (z₀ : ℂ) (r : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < r →
      IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧
        diskEDist g q z₀ z ≤ ENNReal.ofReal r} →
      (∃ z ∈ Metric.ball (0 : ℂ) 1, diskEDist g q z₀ z = ENNReal.ofReal r) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, diskEDist g q z₀ z ≤ ENNReal.ofReal r →
        ∀ᶠ w in 𝓝 z, σ ≤ metricScalarAt g (diskExtension q w)) →
      r ≤ 2 * Real.pi * Real.sqrt (2 / (3 * σ)) := by
  intro z₀ r h₀ hr hK _ hR
  obtain ⟨Ω, u, qq, μ, hΩ, hΩb, hBΩ, hu, hu0, hqq, hμ, hqσ, hpde⟩ := hU z₀ r h₀ hr hK hR
  have hiff : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (diskEDist g q z₀ z).toReal ≤ r ↔ diskEDist g q z₀ z ≤ ENNReal.ofReal r :=
    fun z hz => (ENNReal.le_ofReal_iff_toReal_le (diskEDist_ne_top g hq h₀ hz) hr.le).symm
  have hself : diskEDist g q z₀ z₀ = 0 := diskEDist_self g q h₀
  have hz₀Ω : z₀ ∈ Ω := hBΩ ⟨h₀, by rw [hself]; exact zero_le⟩
  have hset : {z : ℂ | z ∈ Ω ∧ (diskEDist g q z₀ z).toReal ≤ r} =
      {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧ diskEDist g q z₀ z ≤ ENNReal.ofReal r} := by
    ext z
    constructor
    · rintro ⟨hzΩ, hd⟩
      exact ⟨hΩb hzΩ, (hiff z (hΩb hzΩ)).mp hd⟩
    · rintro ⟨hzb, hd⟩
      exact ⟨hBΩ ⟨hzb, hd⟩, (hiff z hzb).mpr hd⟩
  refine radius_le_of_sphere hΩ ((contDiffOn_diskConformalFactor g hq).mono hΩb) hu
    (fun z hz => diskConformalFactor_pos g (himm z (hΩb hz))) hu0 hqq hσ hμ
    ((continuousOn_diskEDist_toReal g hq h₀).mono hΩb)
    (fun x y hxy => diskEDist_toReal_le_add g hq hconf h₀ (hxy.trans hΩb)) hz₀Ω ?_ hr
    (hset ▸ hK) hqσ hpde
  rw [hself]
  rfl

end DifferentialGeometry.Geometry.MinimalSurface
