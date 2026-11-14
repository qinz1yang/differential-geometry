module

public import DifferentialGeometry.Geometry.MinimalSurface.PlanarStabilityRadiusBound
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.EigenfunctionComplexNorm

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal Topology

open DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.Geometry.MinimalSurface

theorem stab_components_of_norm {Ω : Set ℂ} (hΩ : IsOpen Ω) {W : ℂ → ℝ}
    (hW : ContinuousOn W Ω) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (h : 0 ≤ ∫ x in Ω, (‖fderiv ℝ ψ x‖ ^ 2 + W x * ψ x ^ 2)) :
    0 ≤ (∫ z in Ω, ((fderiv ℝ ψ z 1) ^ 2 + (fderiv ℝ ψ z Complex.I) ^ 2)) +
      ∫ z in Ω, W z * ψ z ^ 2 := by
  rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.integral_norm_form hΩ subset_rfl hW hψ
    hψc hψΩ] at h
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem radius_bound_of_normStability [FiniteDimensional ℝ E]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {q : C(closedDisk, M)}
    (hq : DiskSmoothInterior (E := E) q)
    (hconf : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension q) z)
    (himm : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) z))
    {σ : ℝ} (hσ : 0 < σ) (VJ : ℂ → ℝ)
    (hVJ : ContDiffOn ℝ (⊤ : ℕ∞) VJ (Metric.ball (0 : ℂ) 1))
    (hVJle : ∀ z ∈ Metric.ball (0 : ℂ) 1, VJ z ≤
      -Laplacian.laplacian (fun p => Real.log (diskConformalFactor g q p)) z /
        (2 * diskConformalFactor g q z) - metricScalarAt g (diskExtension q z) / 2)
    (hstab : ∀ Ω : Set ℂ, Ω ⊆ Metric.ball (0 : ℂ) 1 →
      ∀ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
        0 ≤ ∫ x in Ω, (‖fderiv ℝ ψ x‖ ^ 2 +
          diskConformalFactor g q x * VJ x * ψ x ^ 2)) :
    ∀ (z₀ : ℂ) (r : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < r →
      IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧
        diskEDist g q z₀ z ≤ ENNReal.ofReal r} →
      (∃ z ∈ Metric.ball (0 : ℂ) 1, diskEDist g q z₀ z = ENNReal.ofReal r) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, diskEDist g q z₀ z ≤ ENNReal.ofReal r →
        ∀ᶠ w in 𝓝 z, σ ≤ metricScalarAt g (diskExtension q w)) →
      r ≤ 2 * Real.pi * Real.sqrt (2 / (3 * σ)) :=
  radius_bound_of_planarStability g hq hconf himm hσ VJ hVJ hVJle
    fun Ω hΩ hΩb ψ hψ hψc hψΩ => stab_components_of_norm hΩ
      ((((contDiffOn_diskConformalFactor g hq).mul hVJ).continuousOn).mono hΩb) hψ hψc hψΩ
      (hstab Ω hΩb ψ hψ hψc hψΩ)

end DifferentialGeometry.Geometry.MinimalSurface
