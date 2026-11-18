module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PersistentHyperbolicCores
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskMetricLocality
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.OpenTargetDifferential
public import DifferentialGeometry.Geometry.MinimalSurface.DiskConformal
public import DifferentialGeometry.Geometry.MinimalSurface.PlanarStabilityForm
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDisk

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

theorem diskExtension_eventuallyEq_of_extension {Y : Type*} [TopologicalSpace Y]
    {u : C(closedDisk, Y)} {U : ℂ → Y} (hU : ∀ w : closedDisk, U w = u w) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    diskExtension u =ᶠ[𝓝 z] U := by
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
  have hy' : y ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hy
  have h := diskExtension_coe u ⟨y, hy'⟩
  change diskExtension u y = u ⟨y, hy'⟩ at h
  rw [h, ← hU ⟨y, hy'⟩]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] in
private theorem injective_mfderiv_diskExtension_comp_val {U : TopologicalSpace.Opens X}
    {q : C(closedDisk, U)} {Q : ℂ → U} (hQ : SmoothDiskExtension (E := E) q Q) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) Q z)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E)
      (diskExtension ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q)) z) := by
  have hev : diskExtension ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) =ᶠ[𝓝 z]
      (Subtype.val ∘ Q) :=
    diskExtension_eventuallyEq_of_extension (fun w => congrArg Subtype.val (hQ.1 w)) hz
  rw [hev.mfderiv_eq, DifferentialGeometry.Topology.mfderiv_subtypeVal_comp]
  exact hinj

theorem radius_bound_of_norm_stability_and_scalar_lower_bound [CompleteSpace E]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) X) {U : TopologicalSpace.Opens X}
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) U) {γU : freeLoop U} {q : C(closedDisk, U)}
    (hMor : IsMorreyDisk G γU q)
    (hloc : ∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z), G.inner y = (g.restrictOpen U).inner y)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := E) q Q)
    (himm : ∀ z ∈ Metric.ball (0 : ℂ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) Q z))
    (VJ : ℂ → ℝ) (hVJ : ContDiffOn ℝ (⊤ : ℕ∞) VJ (Metric.ball (0 : ℂ) 1))
    (hVJle : ∀ z ∈ Metric.ball (0 : ℂ) 1, VJ z ≤
      -Laplacian.laplacian (fun p => Real.log (diskConformalFactor g
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) p)) z /
        (2 * diskConformalFactor g ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q)
          z) - metricScalarAt g
            (diskExtension ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) z) / 2)
    (hstab : ∀ Ω : Set ℂ, Ω ⊆ Metric.ball (0 : ℂ) 1 →
      ∀ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
        0 ≤ ∫ x in Ω, (‖fderiv ℝ ψ x‖ ^ 2 + diskConformalFactor g
          ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) x * VJ x * ψ x ^ 2))
    {σ : ℝ} (hσ : 0 < σ) :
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
  radius_bound_of_normStability g (diskSmoothInterior_comp_val hMor.smoothInterior)
    (fun z hz => diskMapConformalAt_comp_val g G hloc (hMor.conformal z hz))
    (fun z hz => injective_mfderiv_diskExtension_comp_val hQ hz (himm z hz)) hσ VJ hVJ hVJle
    hstab

section Top

open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold

universe u

variable {P : OrientedThreeStage.{u}} {g₀ : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g₀} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

end Top

end DifferentialGeometry.RicciFlow.LongTime
