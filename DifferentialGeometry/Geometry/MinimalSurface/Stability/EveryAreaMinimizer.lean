module

public import DifferentialGeometry.Analysis.Calculus.SecondDerivative.Minimum
public import DifferentialGeometry.Geometry.MinimalSurface.FixedBoundary.ExteriorCompetitors
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import DifferentialGeometry.Geometry.MinimalSurface.PlanarStabilityForm
public import DifferentialGeometry.Geometry.MinimalSurface.DiskConformal
public import DifferentialGeometry.Geometry.Curvature.ScalarPullback
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDisk
public import DifferentialGeometry.Geometry.Curvature.ConformalScalarPlane
public import DifferentialGeometry.Geometry.Curvature.StabilityConformal
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.ContractedBianchi
public import DifferentialGeometry.Analysis.Elliptic.Planar.Dirichlet
public import DifferentialGeometry.Topology.Manifold.Orientation

@[expose] public section

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology Filter Set
open MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.MinimalSurface
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.MinimalSurface

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

theorem isLocalMin_area_of_attains_leastExteriorDiskArea
    (g : SmoothRiemannianMetric (𝓡 3) M) {W : Set M} {γ : freeLoop M}
    {v : ℝ → C(closedDisk, M)} {t₀ : ℝ}
    (harea : riemannianDiskArea g (v t₀) = leastExteriorDiskArea g W γ)
    (hv : ∀ᶠ t in 𝓝 t₀, isExteriorSpanningDisk W γ (v t)) :
    IsLocalMin (fun t => riemannianDiskArea g (v t)) t₀ := by
  filter_upwards [hv] with t ht
  rw [harea]
  exact leastExteriorDiskArea_le g W γ (v t) ht

theorem area_derivative_tests_of_attains_leastExteriorDiskArea
    (g : SmoothRiemannianMetric (𝓡 3) M) {W : Set M} {γ : freeLoop M}
    {v : ℝ → C(closedDisk, M)} {t₀ a b : ℝ}
    (harea : riemannianDiskArea g (v t₀) = leastExteriorDiskArea g W γ)
    (hv : ∀ᶠ t in 𝓝 t₀, isExteriorSpanningDisk W γ (v t))
    (hfirst : HasDerivAt (fun t => riemannianDiskArea g (v t)) a t₀)
    (hsecond : HasDerivAt (deriv (fun t => riemannianDiskArea g (v t))) b t₀) :
    a = 0 ∧ 0 ≤ b := by
  have hmin := isLocalMin_area_of_attains_leastExteriorDiskArea g harea hv
  refine ⟨hmin.hasDerivAt_eq_zero hfirst, ?_⟩
  rw [← hsecond.deriv]
  exact Analysis.second_deriv_nonneg_of_isLocalMin hmin hfirst.continuousAt

theorem isLocalMin_area_comp_diffeomorph_of_attains_leastExteriorDiskArea
    (g : SmoothRiemannianMetric (𝓡 3) M) {W : Set M} {γ : freeLoop M}
    {u : C(closedDisk, M)} (hu : isExteriorSpanningDisk W γ u)
    (harea : riemannianDiskArea g u = leastExteriorDiskArea g W γ)
    (Φ : ℝ → Diffeomorph (𝓡 3) (𝓡 3) M M ∞) {t₀ : ℝ}
    (hcenter : ∀ z : closedDisk, Φ t₀ (u z) = u z)
    (hsupport : ∀ᶠ t in 𝓝 t₀, EqOn (Φ t) id (interior W)ᶜ) :
    IsLocalMin
      (fun t => riemannianDiskArea g ((⟨Φ t, (Φ t).continuous⟩ : C(M, M)).comp u)) t₀ := by
  apply isLocalMin_area_of_attains_leastExteriorDiskArea g
  · have heq : ((⟨Φ t₀, (Φ t₀).continuous⟩ : C(M, M)).comp u) = u := by
      ext z
      exact hcenter z
    simpa only [heq] using harea
  · filter_upwards [hsupport] with t ht
    exact hu.comp_diffeomorph_of_eqOn_compl_interior (Φ t) ht

end DifferentialGeometry.Geometry.MinimalSurface
namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T3Space X]

theorem IsMorreyDisk.stability_inequality_conformal_ambient
    (hdim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric 𝓘(ℝ, E) X)
    {U : TopologicalSpace.Opens X} (G : SmoothRiemannianMetric 𝓘(ℝ, E) U) {γ : freeLoop U}
    (hγ : IsSmoothEmbeddedLoop (E := E) γ) {q : C(closedDisk, U)} (hu : IsMorreyDisk G γ q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := E) q Q) (W : Set U) (hW : Set.range q ⊆ W)
    (o : DifferentialGeometry.ManifoldOrientation 𝓘(ℝ, E) X 3)
    (hinj : ∀ z ∈ Metric.ball (0 : ℂ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) Q z))
    (hint : ∀ z ∈ Metric.ball (0 : ℂ) 1, Q z ∈ interior W)
    (hloc : ∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z), G.inner y = (g.restrictOpen U).inner y) :
    let lam := diskConformalFactor g
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q)
    ContDiffOn ℝ ∞ lam (Metric.ball (0 : ℂ) 1) ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < lam z) ∧
    ∃ VJ : ℂ → ℝ, ContDiffOn ℝ ∞ VJ (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, VJ z ≤ -Laplacian.laplacian (fun p => Real.log (lam p)) z /
          (2 * lam z) - metricScalarAt g (diskExtension
            ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) z) / 2) ∧
      ∀ Ω : Set ℂ, Ω ⊆ Metric.ball (0 : ℂ) 1 → ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ →
        HasCompactSupport ψ → tsupport ψ ⊆ Ω →
        0 ≤ ∫ x in Ω, (‖fderiv ℝ ψ x‖ ^ 2 + lam x * VJ x * ψ x ^ 2) := by
  intro lam
  let D : TopologicalSpace.Opens ℂ := ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩
  have hQs := hQ.contMDiff_unitBall
  have hQi := injective_mfderiv_unitBall hinj
  have hconf : ∀ z ∈ D, DiskMapConformalAt G Q z :=
    fun z hz => hu.conformal_of_extension hQ z hz
  obtain ⟨hlamC, hlamP⟩ := conformalFactor_data G D hQs hQi hconf
  obtain ⟨VJ, hC, hb, hs⟩ := hu.stability_inequality_conformal_planar hdim hγ hQ W hW
    (o.restrictOpen U) D subset_rfl hQs hQi hint
  have hcoef : ∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapConformalCoefficient G Q z = lam z :=
    fun z hz => diskMapConformalCoefficient_eq_diskConformalFactor_comp_val g G hQ hloc hz
  refine ⟨hlamC.congr (fun z hz => (hcoef z hz).symm),
    fun z hz => (hcoef z hz) ▸ hlamP z hz, VJ, hC, fun z hz => ?_, ?_⟩
  · have h1 := hb z hz
    have hz' : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hz
    have hev : diskExtension ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) =ᶠ[𝓝 z]
        (Subtype.val ∘ Q) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      have hw' : w ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hw
      have h := diskExtension_coe ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q)
        ⟨w, hw'⟩
      rw [h]
      exact (congrArg Subtype.val (hQ.1 ⟨w, hw'⟩)).symm
    have hpt : diskExtension ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) z =
        ((Q z : U) : X) := hev.eq_of_nhds
    have hQz : Q z = q ⟨z, hz'⟩ := hQ.1 ⟨z, hz'⟩
    have hscal : metricScalarAt G (Q z) = metricScalarAt g ((Q z : U) : X) := by
      apply metricScalarAt_eq_of_eventuallyEq g G
      have h := hloc ⟨z, hz'⟩
      rwa [← hQz] at h
    have hlog : (fun p => Real.log (diskMapConformalCoefficient G Q p)) =ᶠ[𝓝 z]
        (fun p => Real.log (lam p)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with p hp
      rw [hcoef p hp]
    rw [(InnerProductSpace.laplacian_congr_nhds hlog).eq_of_nhds, hcoef z hz,
      ← metricScalar_eq_scal G, hscal] at h1
    rwa [hpt]
  · intro Ω hΩ ψ hψ hψc hψΩ
    refine planarStability_comp_val_of_open g G hQ hloc VJ ?_ Ω hΩ ψ hψ hψc hψΩ
    intro Ω' hΩ' ψ' hψ' hψc' hψΩ'
    have h := (hs ψ' hψ' hψc' (hψΩ'.trans hΩ')).2
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω')] at h
    · exact h
    · intro x hx
      have hx' : x ∉ tsupport ψ' := fun hh => hx (hψΩ' hh)
      obtain ⟨h1, h2⟩ := fderiv_eq_zero_of_notMem_tsupport hx'
      simp [h1, h2]

theorem IsMorreyDisk.stability_components_ambient
    (hdim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric 𝓘(ℝ, E) X)
    {U : TopologicalSpace.Opens X} (G : SmoothRiemannianMetric 𝓘(ℝ, E) U) {γ : freeLoop U}
    (hγ : IsSmoothEmbeddedLoop (E := E) γ) {q : C(closedDisk, U)} (hu : IsMorreyDisk G γ q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := E) q Q) (W : Set U) (hW : Set.range q ⊆ W)
    (o : DifferentialGeometry.ManifoldOrientation 𝓘(ℝ, E) X 3)
    (hinj : ∀ z ∈ Metric.ball (0 : ℂ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) Q z))
    (hint : ∀ z ∈ Metric.ball (0 : ℂ) 1, Q z ∈ interior W)
    (hloc : ∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z), G.inner y = (g.restrictOpen U).inner y) :
    let lam := diskConformalFactor g
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q)
    ∃ VJ : ℂ → ℝ, ContDiffOn ℝ ∞ VJ (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, VJ z ≤ -Laplacian.laplacian (fun p => Real.log (lam p)) z /
          (2 * lam z) - metricScalarAt g (diskExtension
            ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).comp q) z) / 2) ∧
      ∀ Ω : Set ℂ, Ω ⊆ Metric.ball (0 : ℂ) 1 → ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ →
        HasCompactSupport ψ → tsupport ψ ⊆ Ω →
        0 ≤ (∫ x in Ω, ((fderiv ℝ ψ x 1) ^ 2 + (fderiv ℝ ψ x Complex.I) ^ 2)) +
          ∫ x in Ω, lam x * VJ x * ψ x ^ 2 := by
  intro lam
  obtain ⟨hlamC, -, VJ, hC, hb, hs⟩ :=
    hu.stability_inequality_conformal_ambient hdim g G hγ hQ W hW o hinj hint hloc
  refine ⟨VJ, hC, hb, fun Ω hΩ ψ hψ hc hts => ?_⟩
  exact DifferentialGeometry.Analysis.planar_components_of_single
    (N := ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩) hΩ
    ((hlamC.mul hC).continuousOn) hψ hc hts (hs Ω hΩ ψ hψ hc hts)

end DifferentialGeometry.Geometry
