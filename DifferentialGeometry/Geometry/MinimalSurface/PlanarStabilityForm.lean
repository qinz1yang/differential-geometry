module

public import DifferentialGeometry.Geometry.MinimalSurface.PlanarStabilityRadiusBound
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothExtension
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskMetricCoefficient
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.OpenTargetDifferential
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.EigenfunctionComplexNorm

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal Topology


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

theorem diskMapConformalCoefficient_eq_diskConformalFactor_comp_val
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [T2Space X]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) X)
    {U : TopologicalSpace.Opens X} (G : SmoothRiemannianMetric 𝓘(ℝ, E) U)
    {q : C(closedDisk, U)} {Q : ℂ → U} (hQ : SmoothDiskExtension (E := E) q Q)
    (hloc : ∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z), G.inner y = (g.restrictOpen U).inner y)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    diskMapConformalCoefficient G Q z =
      diskConformalFactor g ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) z := by
  have hev : diskExtension ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) =ᶠ[𝓝 z]
      (Subtype.val ∘ Q) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    have hw' : w ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hw
    have h := diskExtension_coe ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q)
      ⟨w, hw'⟩
    rw [h]
    exact (congrArg Subtype.val (hQ.1 ⟨w, hw'⟩)).symm
  have hz' : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hz
  have hGz : G.inner (Q z) = (g.restrictOpen U).inner (Q z) := by
    have h := (hloc ⟨z, hz'⟩).self_of_nhds
    rwa [← hQ.1 ⟨z, hz'⟩] at h
  have hpt : diskExtension ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) z =
      ((Q z : U) : X) := hev.eq_of_nhds
  have hd : diskMapPartial (E := E) (diskExtension
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q)) z 1 =
      diskMapPartial (E := E) Q z 1 := by
    have h2 := diskMapPartial_open_inclusion (E := E) U Q z 1
    unfold diskMapPartial at h2 ⊢
    rw [hev.mfderiv_eq]
    exact h2
  unfold diskConformalFactor diskMapConformalCoefficient
  rw [hGz]
  simp only [SmoothRiemannianMetric.restrictOpen_inner]
  rw [hd, hpt]

theorem planarStability_comp_val_of_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [T2Space X]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) X)
    {U : TopologicalSpace.Opens X} (G : SmoothRiemannianMetric 𝓘(ℝ, E) U)
    {q : C(closedDisk, U)} {Q : ℂ → U} (hQ : SmoothDiskExtension (E := E) q Q)
    (hloc : ∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z), G.inner y = (g.restrictOpen U).inner y)
    (VJ : ℂ → ℝ)
    (h : ∀ Ω : Set ℂ, Ω ⊆ Metric.ball (0 : ℂ) 1 →
      ∀ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
        0 ≤ ∫ x in Ω, (‖fderiv ℝ ψ x‖ ^ 2 + diskMapConformalCoefficient G Q x * VJ x * ψ x ^ 2)) :
    ∀ Ω : Set ℂ, Ω ⊆ Metric.ball (0 : ℂ) 1 →
      ∀ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
        0 ≤ ∫ x in Ω, (‖fderiv ℝ ψ x‖ ^ 2 + diskConformalFactor g
          ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) x * VJ x * ψ x ^ 2) := by
  intro Ω hΩ ψ hψ hc hs
  refine (h Ω hΩ ψ hψ hc hs).trans_eq (integral_congr_ae ?_)
  have hball : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℂ) 1)),
      ‖fderiv ℝ ψ x‖ ^ 2 + diskMapConformalCoefficient G Q x * VJ x * ψ x ^ 2 =
        ‖fderiv ℝ ψ x‖ ^ 2 + diskConformalFactor g
          ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) x * VJ x * ψ x ^ 2 :=
    ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun x hx => by
      rw [diskMapConformalCoefficient_eq_diskConformalFactor_comp_val g G hQ hloc hx]
  exact (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hΩ le_rfl)).ae_le hball


theorem radius_bound_of_normStability_and_scalar_lower_bound_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
    [CompleteSpace E]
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

end DifferentialGeometry.Geometry.MinimalSurface
