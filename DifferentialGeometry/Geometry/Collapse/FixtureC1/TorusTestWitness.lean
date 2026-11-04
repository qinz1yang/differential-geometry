module

public import DifferentialGeometry.Geometry.Collapse.FixtureC1.LatticeTorusPlaneChart
public import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusGeodesic
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamily

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] torusMetricSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

def torusFirstAxisUnitVector : E3 := EuclideanSpace.single 0 1

theorem norm_torusFirstAxisUnitVector : ‖torusFirstAxisUnitVector‖ = 1 := by
  simp [torusFirstAxisUnitVector]

theorem norm_planeL_torusFirstAxisUnitVector : ‖planeL torusFirstAxisUnitVector‖ = 1 := by
  have h : planeL torusFirstAxisUnitVector = EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp [torusFirstAxisUnitVector]
  rw [h]
  simp

section Witness

variable (Λ : TorusPeriods) {R : ℝ} (hR : 0 < R)

include hR in
theorem torPi_line_dist (xt : E3) {D : ℝ} (hD : 0 ≤ D)
    (hDL : D * R ≤ planePeriod Λ / 2) :
    dist (torPi Λ xt) (torPi Λ (xt + D • (R • torusFirstAxisUnitVector))) = D * R := by
  have hDR : 0 ≤ D * R := mul_nonneg hD hR.le
  have hn : ‖xt - (xt + D • (R • torusFirstAxisUnitVector))‖ = D * R := by
    rw [sub_add_cancel_left, norm_neg, norm_smul, norm_smul, norm_torusFirstAxisUnitVector, Real.norm_of_nonneg hD,
      Real.norm_of_nonneg hR.le, mul_one]
  have hp : ‖planeL (xt - (xt + D • (R • torusFirstAxisUnitVector)))‖ = D * R := by
    rw [sub_add_cancel_left, map_neg, norm_neg, map_smul, map_smul, norm_smul, norm_smul,
      norm_planeL_torusFirstAxisUnitVector, Real.norm_of_nonneg hD, Real.norm_of_nonneg hR.le, mul_one]
  refine le_antisymm ?_ ?_
  · refine dist_le_of_edist_le Λ _ _ _ hDR ?_
    rw [← hn]
    exact edist_torPi_le Λ _ _
  · rw [← hp]
    exact norm_planeL_le_dist_torPi Λ _ _ (by rw [hp]; exact hDL)

include hR in
theorem torIntrinsic_line (xt v : E3) :
    let hMc : CompleteSpace (Tor Λ) := complete_of_compact
    letI := (torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)
    letI := radialScaledBundle (torMetric Λ) R⁻¹ (inv_pos.mpr hR)
    letI : IsContinuousRiemannianBundle E3 (fun x : Tor Λ => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) (torMetric Λ)).toContinuousRiemannianMetric)
    letI : IsRiemannianManifold 𝓘(ℝ, E3) (Tor Λ) :=
      radialScaledManifold (m := torusMetricSpace Λ) (torMetric Λ) (torusMetricSpace_riemannianEDist_eq_dist Λ) R⁻¹
        (inv_pos.mpr hR)
    letI : CompleteSpace (Tor Λ) :=
      ((torusMetricSpace Λ).rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
    let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) (Tor Λ) :=
      scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) (torMetric Λ)
    have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := Tor Λ) gR :=
      isMetricNorm_of_riemannianBundle gR
    (fun t : ℝ => torPi Λ (xt + t • v)) =
      intrinsicGeodesic gR hnR (torPi Λ xt)
        (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (torPi Λ) xt v) := by
  intro hMc gR hnR
  let _ := (torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)
  let _ := radialScaledBundle (torMetric Λ) R⁻¹ (inv_pos.mpr hR)
  let _ : IsContinuousRiemannianBundle E3 (fun x : Tor Λ => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) (torMetric Λ)).toContinuousRiemannianMetric)
  let _ : IsRiemannianManifold 𝓘(ℝ, E3) (Tor Λ) :=
    radialScaledManifold (m := torusMetricSpace Λ) (torMetric Λ) (torusMetricSpace_riemannianEDist_eq_dist Λ) R⁻¹
      (inv_pos.mpr hR)
  let _ : CompleteSpace (Tor Λ) :=
    ((torusMetricSpace Λ).rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
  have hΓ : IsGeodesic (I := 𝓘(ℝ, E3)) (scaleMetric 1 one_pos gR)
      (fun t : ℝ => torPi Λ (xt + t • v)) :=
    (isGeodesic_scaleMetric_iff 1 one_pos).mpr
      (isGeodesic_torPi_line Λ (c := R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) xt v)
  have hcont : Continuous (fun t : ℝ => torPi Λ (xt + t • v)) :=
    (contMDiff_torPi Λ).continuous.comp (by fun_prop)
  have h0 : torPi Λ (xt + (0 : ℝ) • v) = torPi Λ xt := by simp
  have hder : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) (fun t : ℝ => torPi Λ (xt + t • v)) 0 (1 : ℝ) :
      E3) = (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (torPi Λ) xt v : E3) := by
    let γ' : ℝ → E3 := fun t => xt + t • v
    have hγd : HasDerivAt γ' v 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add xt
      rwa [one_smul] at h
    have hγm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) γ' 0 :=
      hγd.differentiableAt.mdifferentiableAt
    have hγ0 : γ' 0 = xt := by simp [γ']
    have hpm : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (torPi Λ) xt :=
      ((contMDiff_torPi Λ) xt).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp_of_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E3)) (I'' := 𝓘(ℝ, E3))
      hpm hγm hγ0
    have hγder : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) γ' 0 (1 : ℝ) : E3) = v := by
      rw [mfderiv_eq_fderiv]
      change (fderiv ℝ γ' 0) 1 = v
      rw [hγd.hasFDerivAt.fderiv]
      simp
    have hpt : ∀ p q : E3, p = q → ∀ u : E3,
        (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (torPi Λ) p u : E3) =
          (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (torPi Λ) q u : E3) := by
      intro p q h u
      subst h
      rfl
    have h2 := DFunLike.congr_fun hcomp (1 : ℝ)
    have h3 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) (torPi Λ ∘ γ') 0 (1 : ℝ) : E3) =
        (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (torPi Λ) (γ' 0)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) γ' 0 (1 : ℝ)) : E3) :=
      congrArg (fun a : TangentSpace 𝓘(ℝ, E3) (torPi Λ (γ' 0)) => (a : E3)) h2
    have h4 := hpt (γ' 0) xt hγ0 (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) γ' 0 (1 : ℝ))
    change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) (torPi Λ ∘ γ') 0 (1 : ℝ) : E3) = _
    rw [h3, h4, hγder]
  exact eq_intrinsicGeodesic_of_isGeodesic_scaleMetric gR hnR one_pos hΓ hcont h0 hder

include hR in
theorem torTest_witness (j : Tor Λ) (hLp : 404 * R ≤ planePeriod Λ) :
    let hMc : CompleteSpace (Tor Λ) := complete_of_compact
    letI := (torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)
    letI := radialScaledBundle (torMetric Λ) R⁻¹ (inv_pos.mpr hR)
    letI : IsContinuousRiemannianBundle E3 (fun x : Tor Λ => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) (torMetric Λ)).toContinuousRiemannianMetric)
    letI : IsRiemannianManifold 𝓘(ℝ, E3) (Tor Λ) :=
      radialScaledManifold (m := torusMetricSpace Λ) (torMetric Λ) (torusMetricSpace_riemannianEDist_eq_dist Λ) R⁻¹
        (inv_pos.mpr hR)
    letI : CompleteSpace (Tor Λ) :=
      ((torusMetricSpace Λ).rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
    let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) (Tor Λ) :=
      scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) (torMetric Λ)
    have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := Tor Λ) gR :=
      isMetricNorm_of_riemannianBundle gR
    ∃ x ∈ ball j 200, ∃ z ∈ ball j (201 * 10000), 201 < dist x z ∧
      ∃ w : TangentSpace 𝓘(ℝ, E3) x, gR.inner x w w = 1 ∧
        intrinsicGeodesic gR hnR x w (dist x z) = z := by
  intro hMc gR hnR
  obtain ⟨xt, hxj⟩ := torPi_surjective Λ j
  have hgeo := torIntrinsic_line Λ hR xt (R • torusFirstAxisUnitVector)
  have hd := torPi_line_dist Λ hR xt (D := 202) (by norm_num) (by linarith only [hLp])
  have hv : ‖R • torusFirstAxisUnitVector‖ = R := by
    rw [norm_smul, norm_torusFirstAxisUnitVector, Real.norm_of_nonneg hR.le, mul_one]
  have hinner : gR.inner (torPi Λ xt)
      (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (torPi Λ) xt (R • torusFirstAxisUnitVector))
      (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (torPi Λ) xt (R • torusFirstAxisUnitVector)) = 1 := by
    have h1 := localPullMetric_inner (torMetric Λ) (torPi Λ)
      (torPi_isLocalDiffeomorph Λ) xt (R • torusFirstAxisUnitVector) (R • torusFirstAxisUnitVector)
    rw [torMetric_localPull] at h1
    have h2 : gR.inner (torPi Λ xt)
        (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (torPi Λ) xt (R • torusFirstAxisUnitVector))
        (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (torPi Λ) xt (R • torusFirstAxisUnitVector)) =
        (R⁻¹ ^ 2) * (torMetric Λ).inner (torPi Λ xt)
          (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (torPi Λ) xt (R • torusFirstAxisUnitVector))
          (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (torPi Λ) xt (R • torusFirstAxisUnitVector)) :=
      scaleMetric_inner _ _ _ _ _ _
    have h1' : inner ℝ (R • torusFirstAxisUnitVector) (R • torusFirstAxisUnitVector) =
        (torMetric Λ).inner (torPi Λ xt)
          (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (torPi Λ) xt (R • torusFirstAxisUnitVector))
          (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (torPi Λ) xt (R • torusFirstAxisUnitVector)) := h1
    rw [h2, ← h1', real_inner_self_eq_norm_sq, hv]
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hR.ne')]
  let _ := (torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)
  let _ := radialScaledBundle (torMetric Λ) R⁻¹ (inv_pos.mpr hR)
  let _ : IsContinuousRiemannianBundle E3 (fun x : Tor Λ => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) (torMetric Λ)).toContinuousRiemannianMetric)
  let _ : IsRiemannianManifold 𝓘(ℝ, E3) (Tor Λ) :=
    radialScaledManifold (m := torusMetricSpace Λ) (torMetric Λ) (torusMetricSpace_riemannianEDist_eq_dist Λ) R⁻¹
      (inv_pos.mpr hR)
  let _ : CompleteSpace (Tor Λ) :=
    ((torusMetricSpace Λ).rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
  have hdR : @dist _ ((torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)).toDist
      (torPi Λ xt) (torPi Λ (xt + (202 : ℝ) • (R • torusFirstAxisUnitVector))) = 202 := by
    change R⁻¹ * @dist _ (torusMetricSpace Λ).toDist _ _ = 202
    rw [hd, mul_left_comm, inv_mul_cancel₀ hR.ne', mul_one]
  have hgeo2 : (fun t : ℝ => torPi Λ (xt + t • (R • torusFirstAxisUnitVector))) =
      intrinsicGeodesic gR hnR (torPi Λ xt)
        (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (torPi Λ) xt (R • torusFirstAxisUnitVector)) := hgeo
  refine ⟨torPi Λ xt, ?_, torPi Λ (xt + (202 : ℝ) • (R • torusFirstAxisUnitVector)), ?_, ?_,
    mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (torPi Λ) xt (R • torusFirstAxisUnitVector), hinner, ?_⟩
  · change R⁻¹ * @dist _ (torusMetricSpace Λ).toDist (torPi Λ xt) j < 200
    rw [hxj, @dist_self _ (torusMetricSpace Λ).toPseudoMetricSpace, mul_zero]
    norm_num
  · change R⁻¹ * @dist _ (torusMetricSpace Λ).toDist
      (torPi Λ (xt + (202 : ℝ) • (R • torusFirstAxisUnitVector))) j < 201 * 10000
    rw [← hxj, @dist_comm _ (torusMetricSpace Λ).toPseudoMetricSpace, hd, mul_left_comm,
      inv_mul_cancel₀ hR.ne', mul_one]
    norm_num
  · rw [hdR]
    norm_num
  · rw [hdR, ← hgeo2]

end Witness

end DifferentialGeometry.Geometry.Collapse
