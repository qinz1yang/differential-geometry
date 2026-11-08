module

public import DifferentialGeometry.Geometry.MinimalSurface.DiskConformal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PersistentHyperbolicCores
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskMetricLocality
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDisk
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.OpenTargetDifferential

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]

omit [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] in
theorem diskSmoothInterior_comp_val {U : TopologicalSpace.Opens X} {q : C(closedDisk, U)}
    (hq : DiskSmoothInterior (E := E) q) :
    DiskSmoothInterior (E := E)
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) :=
  contMDiff_subtype_val.comp_contMDiffOn hq

theorem diskMapConformalAt_comp_val [FiniteDimensional ℝ E]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) X) {U : TopologicalSpace.Opens X}
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) U) {q : C(closedDisk, U)}
    (hloc : ∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z), G.inner y = (g.restrictOpen U).inner y)
    {z : ℂ} (hz : DiskMapConformalAt G (diskExtension q) z) :
    DiskMapConformalAt g
      (diskExtension ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q)) z := by
  have hpt : ∀ v w : TangentSpace 𝓘(ℝ, E) (diskExtension q z),
      G.inner (diskExtension q z) v w = (g.restrictOpen U).inner (diskExtension q z) v w := by
    intro v w
    have h := (hloc (diskRetraction z)).self_of_nhds
    exact congrArg (fun A => A v w) h
  exact (diskMapConformalAt_restrictOpen g U (diskExtension q) z).mp
    ((diskMapConformalAt_congr_of_metric G (g.restrictOpen U) hpt).mp hz)

theorem radius_bound [FiniteDimensional ℝ E]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) X) {U : TopologicalSpace.Opens X}
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) U) {γU : freeLoop U} {q : C(closedDisk, U)}
    (hMor : IsMorreyDisk G γU q)
    (hloc : ∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z), G.inner y = (g.restrictOpen U).inner y)
    {σ : ℝ} (hσ : 0 < σ)
    (hlam : ∀ (d : ℂ → ℝ≥0∞) (z₀ : ℂ) (r : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < r → 0 < σ →
      d z₀ = 0 →
      (∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ℂ) 1, d y ≤ d x +
        ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (diskConformalFactor g
          ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) (x + t • (y - x))) *
            ‖y - x‖)) →
      IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧ d z ≤ ENNReal.ofReal r} →
      (∃ z ∈ Metric.ball (0 : ℂ) 1, d z = ENNReal.ofReal r) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, d z ≤ ENNReal.ofReal r →
        ∀ᶠ w in 𝓝 z, σ ≤ metricScalarAt g (diskExtension
          ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) w)) →
      r ≤ 2 * Real.pi * Real.sqrt (2 / (3 * σ))) :
    ∀ (z₀ : ℂ) (r : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < r →
      IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧ diskEDist g
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) z₀ z ≤ ENNReal.ofReal r} →
      (∃ z ∈ Metric.ball (0 : ℂ) 1, diskEDist g
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) z₀ z = ENNReal.ofReal r) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, diskEDist g
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) z₀ z ≤ ENNReal.ofReal r →
        ∀ᶠ w in 𝓝 z, σ ≤ metricScalarAt g (diskExtension
          ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) w)) →
      r ≤ 2 * Real.pi * Real.sqrt (2 / (3 * σ)) :=
  radius_bound_of_conformal g (diskSmoothInterior_comp_val hMor.smoothInterior)
    (fun z hz => diskMapConformalAt_comp_val g G hloc (hMor.conformal z hz)) hσ hlam

end Generic

section Top

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

end Top

end DifferentialGeometry.RicciFlow.LongTime
