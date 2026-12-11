module

public import DifferentialGeometry.Geometry.Curvature.ConformalScalarPlane
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PersistentHyperbolicCores
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskMetricLocality
public import DifferentialGeometry.Geometry.MinimalSurface.DiskConformal
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDisk
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskMetricCoefficient
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.OpenTargetDifferential
public import DifferentialGeometry.Geometry.MinimalSurface.PlanarStabilityForm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.MeridianTop

public section

set_option autoImplicit false
noncomputable section

open Set Filter Manifold MeasureTheory TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

theorem metricScalarAt_eq_of_locality (t : ℝ)
    {U : Opens (postStage F.observation t).Carrier} (G : SmoothRiemannianMetric (𝓡 3) U)
    {y : U} (hloc : ∀ᶠ y' : U in 𝓝 y,
      G.inner y' = ((postMetric F.observation t).restrictOpen U).inner y') :
    metricScalarAt G y = metricScalarAt ((postMetric F.observation t).restrictOpen U) y := by
  set S : Set U := {y' | G.inner y' = ((postMetric F.observation t).restrictOpen U).inner y'}
    with hS
  let V : Opens U := ⟨interior S, isOpen_interior⟩
  have hyV : y ∈ (V : Set U) := mem_interior_iff_mem_nhds.mpr hloc
  have : SecondCountableTopology (postStage F.observation t).Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) _
  have : LocallyCompactSpace (postStage F.observation t).Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) _
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  have : LocallyCompactSpace V := V.isOpen.locallyCompactSpace
  refine metricScalarAt_eq_of_eqOn_closure G _ V (fun y' hy' v w => ?_) y (subset_closure hyV)
  have h : y' ∈ S := interior_subset hy'
  exact congrArg (fun A => A v w) h

theorem radius_bound_of_scalar_lower_bound_on_closedDisk (t : ℝ)
    (U : Opens (postStage F.observation t).Carrier) (G : SmoothRiemannianMetric (𝓡 3) U)
    (γU : freeLoop U) (q : C(closedDisk, U)) (W : Set (postStage F.observation t).Carrier)
    (hsm : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU)
    (hMor : IsMorreyDisk G γU q)
    (hloc : ∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z),
      G.inner y = ((postMetric F.observation t).restrictOpen U).inner y)
    (hW : range ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(U, (postStage F.observation t).Carrier)).comp q) ⊆ W)
    (hint : ∀ z : closedDisk, ‖(z : ℂ)‖ < 1 →
      ((⟨Subtype.val, continuous_subtype_val⟩ :
        C(U, (postStage F.observation t).Carrier)).comp q) z ∈ interior W)
    (himm : ∀ Q : ℂ → U, SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Q z))
    {σ : ℝ} (hσ : 0 < σ) :
    ∀ (z₀ : ℂ) (r : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < r →
      IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧ diskEDist (postMetric F.observation t)
        ((⟨Subtype.val, continuous_subtype_val⟩ :
          C(U, (postStage F.observation t).Carrier)).comp q) z₀ z ≤ ENNReal.ofReal r} →
      (∃ z ∈ Metric.ball (0 : ℂ) 1, diskEDist (postMetric F.observation t)
        ((⟨Subtype.val, continuous_subtype_val⟩ :
          C(U, (postStage F.observation t).Carrier)).comp q) z₀ z = ENNReal.ofReal r) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, diskEDist (postMetric F.observation t)
        ((⟨Subtype.val, continuous_subtype_val⟩ :
          C(U, (postStage F.observation t).Carrier)).comp q) z₀ z ≤ ENNReal.ofReal r →
        ∀ᶠ w in 𝓝 z, σ ≤ metricScalarAt (postMetric F.observation t) (diskExtension
          ((⟨Subtype.val, continuous_subtype_val⟩ :
            C(U, (postStage F.observation t).Carrier)).comp q) w)) →
      r ≤ 2 * Real.pi * Real.sqrt (2 / (3 * σ)) := by
  have hd3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨Q, hQ⟩ := hMor.exists_smooth_extension G hd3 hsm
  have hQs := hQ.contMDiff_unitBall
  have hQi := injective_mfderiv_unitBall (himm Q hQ)
  set ι : C(U, (postStage F.observation t).Carrier) := ⟨Subtype.val, continuous_subtype_val⟩
    with hιdef
  have hW' : Set.range q ⊆ Subtype.val ⁻¹' W := by
    rintro _ ⟨z, rfl⟩
    exact hW ⟨z, rfl⟩
  have hint' : ∀ p ∈ Metric.ball (0 : ℂ) 1, Q p ∈ interior (Subtype.val ⁻¹' W) := by
    intro p hp
    have hpc : p ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hp
    have hn := hint ⟨p, hpc⟩ (by simpa only [Metric.mem_ball, dist_zero_right] using hp)
    have hQp : Q p = q ⟨p, hpc⟩ := hQ.1 ⟨p, hpc⟩
    rw [mem_interior]
    refine ⟨Subtype.val ⁻¹' interior W, preimage_mono interior_subset,
      isOpen_interior.preimage continuous_subtype_val, ?_⟩
    rw [hQp]
    exact hn
  let o3 : DifferentialGeometry.ManifoldOrientation (𝓡 3) U 3 :=
    { dimension_eq := by simp
      orientation := ((postStage F.observation t).orientation.restrictOpen U).orientation
      locally_constant :=
        ((postStage F.observation t).orientation.restrictOpen U).locally_constant }
  obtain ⟨VJ, hC, hb, hs⟩ := hMor.stability_inequality_conformal_planar hd3 hsm hQ _ hW' o3
    ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩ subset_rfl hQs hQi hint'
  have hlamEq : ∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapConformalCoefficient G Q z =
      diskConformalFactor (postMetric F.observation t) (ι.comp q) z :=
    fun z hz => diskMapConformalCoefficient_eq_diskConformalFactor_comp_val _ G hQ hloc hz
  have hVJle : ∀ z ∈ Metric.ball (0 : ℂ) 1, VJ z ≤
      -Laplacian.laplacian (fun p => Real.log (diskConformalFactor
        (postMetric F.observation t) (ι.comp q) p)) z /
        (2 * diskConformalFactor (postMetric F.observation t) (ι.comp q) z) -
        metricScalarAt (postMetric F.observation t) (diskExtension (ι.comp q) z) / 2 := by
    intro z hz
    have h1 := hb z hz
    have hev : (fun p => Real.log (diskMapConformalCoefficient G Q p)) =ᶠ[𝓝 z]
        (fun p => Real.log (diskConformalFactor (postMetric F.observation t)
          (ι.comp q) p)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with p hp
      rw [hlamEq p hp]
    have hz' : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hz
    have hQz : Q z = q ⟨z, hz'⟩ := hQ.1 ⟨z, hz'⟩
    have hR : scalarCurv G (Q z) =
        metricScalarAt (postMetric F.observation t) (diskExtension (ι.comp q) z) := by
      rw [← metricScalar_eq_scal, metricScalarAt_eq_of_locality t G
        (by rw [hQz]; exact hloc ⟨z, hz'⟩),
        DifferentialGeometry.Geometry.Curvature.RicciRestriction.metricScalarAt_restrictOpen]
      congr 1
      have hd := diskExtension_coe (ι.comp q) ⟨z, hz'⟩
      change diskExtension (ι.comp q) z = (q ⟨z, hz'⟩ : (postStage F.observation t).Carrier)
        at hd
      rw [hd, hQz]
    rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds, hlamEq z hz, hR] at h1
    exact h1
  have hstabG : ∀ Ω : Set ℂ, Ω ⊆ Metric.ball (0 : ℂ) 1 →
      ∀ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
        0 ≤ ∫ x in Ω,
          (‖fderiv ℝ ψ x‖ ^ 2 + diskMapConformalCoefficient G Q x * VJ x * ψ x ^ 2) := by
    intro Ω hΩ ψ hψ hψc hψΩ
    have h := (hs ψ hψ hψc (hψΩ.trans hΩ)).2
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)] at h
    · exact h
    · intro x hx
      have hx' : x ∉ tsupport ψ := fun hh => hx (hψΩ hh)
      obtain ⟨h1, h2⟩ := fderiv_eq_zero_of_notMem_tsupport hx'
      simp [h1, h2]
  exact radius_bound_of_normStability_and_scalar_lower_bound_open (postMetric F.observation t) G hMor hloc hQ
    (himm Q hQ) VJ hC hVJle (planarStability_comp_val_of_open _ G hQ hloc VJ hstabG) hσ

variable {K : ℕ} {cores : PersistentHyperbolicCores F K}

theorem exists_uniform_radius_bound_in_exterior_of_prescribedCuspMeridianTop (M : PrescribedCuspMeridianTop cores) :
    ∃ T₁ : ℝ, ∀ (s : ℝ) (hs : M.exterior.start ≤ s), T₁ ≤ s →
    ∀ (U : TopologicalSpace.Opens (postStage F.observation s).Carrier)
      (G : SmoothRiemannianMetric (𝓡 3) U) (γU : freeLoop U) (q : C(closedDisk, U)),
      IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU →
      IsMorreyDisk G γU q →
      (∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z),
        G.inner y = ((postMetric F.observation s).restrictOpen U).inner y) →
      DiskWeakJordanTrace (M.transported s hs)
        ((⟨Subtype.val, continuous_subtype_val⟩ :
          C(U, (postStage F.observation s).Carrier)).comp q) →
      range ((⟨Subtype.val, continuous_subtype_val⟩ :
        C(U, (postStage F.observation s).Carrier)).comp q) ⊆ M.exterior.region s →
      (∀ z : closedDisk, ‖(z : ℂ)‖ < 1 →
        ((⟨Subtype.val, continuous_subtype_val⟩ :
          C(U, (postStage F.observation s).Carrier)).comp q) z ∈
          interior (M.exterior.region s)) →
      (∀ Q : ℂ → U, SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q →
        ∀ z ∈ Metric.ball (0 : ℂ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Q z)) →
      ∀ σ : ℝ, 0 < σ → ∀ (z₀ : ℂ) (r : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 → 0 < r →
        IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧ diskEDist (postMetric F.observation s)
          ((⟨Subtype.val, continuous_subtype_val⟩ :
          C(U, (postStage F.observation s).Carrier)).comp q) z₀ z ≤ ENNReal.ofReal r} →
        (∃ z ∈ Metric.ball (0 : ℂ) 1, diskEDist (postMetric F.observation s)
          ((⟨Subtype.val, continuous_subtype_val⟩ :
          C(U, (postStage F.observation s).Carrier)).comp q) z₀ z = ENNReal.ofReal r) →
        (∀ z ∈ Metric.ball (0 : ℂ) 1, diskEDist (postMetric F.observation s)
          ((⟨Subtype.val, continuous_subtype_val⟩ :
          C(U, (postStage F.observation s).Carrier)).comp q) z₀ z ≤ ENNReal.ofReal r →
          ∀ᶠ w in 𝓝 z, σ ≤ metricScalarAt (postMetric F.observation s) (diskExtension
            ((⟨Subtype.val, continuous_subtype_val⟩ :
          C(U, (postStage F.observation s).Carrier)).comp q) w)) →
        r ≤ 2 * Real.pi * Real.sqrt (2 / (3 * σ)) :=
  ⟨M.exterior.start, fun s _ _ U G γU q hsm hMor hloc _ hW hint himm _ hσ =>
    radius_bound_of_scalar_lower_bound_on_closedDisk s U G γU q (M.exterior.region s) hsm hMor hloc hW hint
      himm hσ⟩

end DifferentialGeometry.RicciFlow.LongTime
