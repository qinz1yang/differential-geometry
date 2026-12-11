module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Collapse.SublevelCore.ScaledMinimizingDirections
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.Euclidean
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Geodesic.Naturality.LocalIsometry.Geodesic
public import DifferentialGeometry.Geometry.Metric.FlatTorus.Geodesic
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamily
public import DifferentialGeometry.Geometry.Thurston.Descent

public import DifferentialGeometry.Geometry.Geodesic.Rescaling

public section

set_option autoImplicit false

noncomputable section

open Set Function _root_.Metric Bundle
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Geodesic.Equation
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace


theorem norm_planeL_torusFirstAxisUnitVector : ‖FlatTorus.planeL DifferentialGeometry.Geometry.kleinAxis‖ = 1 := by
  have h : FlatTorus.planeL DifferentialGeometry.Geometry.kleinAxis = EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp [DifferentialGeometry.Geometry.kleinAxis]
  rw [h]
  simp

section Witness

variable (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {R : ℝ} (hR : 0 < R)

include hR in
theorem torPi_line_dist (xt : E3) {D : ℝ} (hD : 0 ≤ D)
    (hDL : D * R ≤ FlatTorus.planePeriod Λ / 2) :
    dist (DifferentialGeometry.FlatTorus.torPi Λ xt) (DifferentialGeometry.FlatTorus.torPi Λ (xt + D • (R • DifferentialGeometry.Geometry.kleinAxis))) = D * R := by
  have hDR : 0 ≤ D * R := mul_nonneg hD hR.le
  have hn : ‖xt - (xt + D • (R • DifferentialGeometry.Geometry.kleinAxis))‖ = D * R := by
    rw [sub_add_cancel_left, norm_neg, norm_smul, norm_smul, DifferentialGeometry.Geometry.norm_kleinAxis, Real.norm_of_nonneg hD,
      Real.norm_of_nonneg hR.le, mul_one]
  have hp : ‖FlatTorus.planeL (xt - (xt + D • (R • DifferentialGeometry.Geometry.kleinAxis)))‖ = D * R := by
    rw [sub_add_cancel_left, map_neg, norm_neg, map_smul, map_smul, norm_smul, norm_smul,
      norm_planeL_torusFirstAxisUnitVector, Real.norm_of_nonneg hD, Real.norm_of_nonneg hR.le, mul_one]
  refine le_antisymm ?_ ?_
  · refine DifferentialGeometry.FlatTorus.dist_le_of_edist_le Λ _ _ _ hDR ?_
    rw [← hn]
    exact DifferentialGeometry.FlatTorus.edist_torPi_le Λ _ _
  · rw [← hp]
    exact FlatTorus.norm_planeL_le_dist_torPi Λ _ _ (by rw [hp]; exact hDL)

include hR in
theorem torIntrinsic_line (xt v : E3) :
    let hMc : CompleteSpace (DifferentialGeometry.FlatTorus.Tor Λ) := complete_of_compact
    letI := (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)
    letI := radialScaledBundle (DifferentialGeometry.FlatTorus.torMetric Λ) R⁻¹ (inv_pos.mpr hR)
    letI : IsContinuousRiemannianBundle E3 (fun x : DifferentialGeometry.FlatTorus.Tor Λ => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) (DifferentialGeometry.FlatTorus.torMetric Λ)).toContinuousRiemannianMetric)
    letI : IsRiemannianManifold 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor Λ) :=
      radialScaledManifold (m := DifferentialGeometry.FlatTorus.torusMetricSpace Λ) (DifferentialGeometry.FlatTorus.torMetric Λ) (DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist Λ) R⁻¹
        (inv_pos.mpr hR)
    letI : CompleteSpace (DifferentialGeometry.FlatTorus.Tor Λ) :=
      ((DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
    let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor Λ) :=
      scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) (DifferentialGeometry.FlatTorus.torMetric Λ)
    have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := DifferentialGeometry.FlatTorus.Tor Λ) gR :=
      isMetricNorm_of_riemannianBundle gR
    (fun t : ℝ => DifferentialGeometry.FlatTorus.torPi Λ (xt + t • v)) =
      intrinsicGeodesic gR hnR (DifferentialGeometry.FlatTorus.torPi Λ xt)
        (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) xt v) := by
  intro hMc gR hnR
  let _ := (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)
  let _ := radialScaledBundle (DifferentialGeometry.FlatTorus.torMetric Λ) R⁻¹ (inv_pos.mpr hR)
  let _ : IsContinuousRiemannianBundle E3 (fun x : DifferentialGeometry.FlatTorus.Tor Λ => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) (DifferentialGeometry.FlatTorus.torMetric Λ)).toContinuousRiemannianMetric)
  let _ : IsRiemannianManifold 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor Λ) :=
    radialScaledManifold (m := DifferentialGeometry.FlatTorus.torusMetricSpace Λ) (DifferentialGeometry.FlatTorus.torMetric Λ) (DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist Λ) R⁻¹
      (inv_pos.mpr hR)
  let _ : CompleteSpace (DifferentialGeometry.FlatTorus.Tor Λ) :=
    ((DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
  have hΓ : IsGeodesic (I := 𝓘(ℝ, E3)) (scaleMetric 1 one_pos gR)
      (fun t : ℝ => DifferentialGeometry.FlatTorus.torPi Λ (xt + t • v)) :=
    (DifferentialGeometry.Geometry.isGeodesic_scaleMetric_iff 1 one_pos).mpr
      (DifferentialGeometry.FlatTorus.isGeodesic_torPi_line Λ (c := R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) xt v)
  have hcont : Continuous (fun t : ℝ => DifferentialGeometry.FlatTorus.torPi Λ (xt + t • v)) :=
    (DifferentialGeometry.FlatTorus.contMDiff_torPi Λ).continuous.comp (by fun_prop)
  have h0 : DifferentialGeometry.FlatTorus.torPi Λ (xt + (0 : ℝ) • v) = DifferentialGeometry.FlatTorus.torPi Λ xt := by simp
  have hder : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) (fun t : ℝ => DifferentialGeometry.FlatTorus.torPi Λ (xt + t • v)) 0 (1 : ℝ) :
      E3) = (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) xt v : E3) := by
    let γ' : ℝ → E3 := fun t => xt + t • v
    have hγd : HasDerivAt γ' v 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add xt
      rwa [one_smul] at h
    have hγm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) γ' 0 :=
      hγd.differentiableAt.mdifferentiableAt
    have hγ0 : γ' 0 = xt := by simp [γ']
    have hpm : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) xt :=
      ((DifferentialGeometry.FlatTorus.contMDiff_torPi Λ) xt).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp_of_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E3)) (I'' := 𝓘(ℝ, E3))
      hpm hγm hγ0
    have hγder : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) γ' 0 (1 : ℝ) : E3) = v := by
      rw [mfderiv_eq_fderiv]
      change (fderiv ℝ γ' 0) 1 = v
      rw [hγd.hasFDerivAt.fderiv]
      simp
    have hpt : ∀ p q : E3, p = q → ∀ u : E3,
        (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) p u : E3) =
          (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) q u : E3) := by
      intro p q h u
      subst h
      rfl
    have h2 := DFunLike.congr_fun hcomp (1 : ℝ)
    have h3 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ ∘ γ') 0 (1 : ℝ) : E3) =
        (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) (γ' 0)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) γ' 0 (1 : ℝ)) : E3) :=
      congrArg (fun a : TangentSpace 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ (γ' 0)) => (a : E3)) h2
    have h4 := hpt (γ' 0) xt hγ0 (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) γ' 0 (1 : ℝ))
    change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ ∘ γ') 0 (1 : ℝ) : E3) = _
    rw [h3, h4, hγder]
  exact DifferentialGeometry.Geometry.eq_intrinsicGeodesic_of_isGeodesic_scaleMetric gR hnR one_pos hΓ hcont h0 hder

include hR in
theorem torTest_witness (j : DifferentialGeometry.FlatTorus.Tor Λ) (hLp : 404 * R ≤ FlatTorus.planePeriod Λ) :
    let hMc : CompleteSpace (DifferentialGeometry.FlatTorus.Tor Λ) := complete_of_compact
    letI := (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)
    letI := radialScaledBundle (DifferentialGeometry.FlatTorus.torMetric Λ) R⁻¹ (inv_pos.mpr hR)
    letI : IsContinuousRiemannianBundle E3 (fun x : DifferentialGeometry.FlatTorus.Tor Λ => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) (DifferentialGeometry.FlatTorus.torMetric Λ)).toContinuousRiemannianMetric)
    letI : IsRiemannianManifold 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor Λ) :=
      radialScaledManifold (m := DifferentialGeometry.FlatTorus.torusMetricSpace Λ) (DifferentialGeometry.FlatTorus.torMetric Λ) (DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist Λ) R⁻¹
        (inv_pos.mpr hR)
    letI : CompleteSpace (DifferentialGeometry.FlatTorus.Tor Λ) :=
      ((DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
    let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor Λ) :=
      scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) (DifferentialGeometry.FlatTorus.torMetric Λ)
    have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := DifferentialGeometry.FlatTorus.Tor Λ) gR :=
      isMetricNorm_of_riemannianBundle gR
    ∃ x ∈ ball j 200, ∃ z ∈ ball j (201 * 10000), 201 < dist x z ∧
      ∃ w : TangentSpace 𝓘(ℝ, E3) x, gR.inner x w w = 1 ∧
        intrinsicGeodesic gR hnR x w (dist x z) = z := by
  intro hMc gR hnR
  obtain ⟨xt, hxj⟩ := DifferentialGeometry.FlatTorus.torPi_surjective Λ j
  have hgeo := torIntrinsic_line Λ hR xt (R • DifferentialGeometry.Geometry.kleinAxis)
  have hd := torPi_line_dist Λ hR xt (D := 202) (by norm_num) (by linarith only [hLp])
  have hv : ‖R • DifferentialGeometry.Geometry.kleinAxis‖ = R := by
    rw [norm_smul, DifferentialGeometry.Geometry.norm_kleinAxis, Real.norm_of_nonneg hR.le, mul_one]
  have hinner : gR.inner (DifferentialGeometry.FlatTorus.torPi Λ xt)
      (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) xt (R • DifferentialGeometry.Geometry.kleinAxis))
      (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) xt (R • DifferentialGeometry.Geometry.kleinAxis)) = 1 := by
    have h1 := localPullMetric_inner (DifferentialGeometry.FlatTorus.torMetric Λ) (DifferentialGeometry.FlatTorus.torPi Λ)
      (DifferentialGeometry.FlatTorus.torPi_isLocalDiffeomorph Λ) xt (R • DifferentialGeometry.Geometry.kleinAxis) (R • DifferentialGeometry.Geometry.kleinAxis)
    rw [DifferentialGeometry.FlatTorus.torMetric_localPull] at h1
    have h2 : gR.inner (DifferentialGeometry.FlatTorus.torPi Λ xt)
        (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) xt (R • DifferentialGeometry.Geometry.kleinAxis))
        (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) xt (R • DifferentialGeometry.Geometry.kleinAxis)) =
        (R⁻¹ ^ 2) * (DifferentialGeometry.FlatTorus.torMetric Λ).inner (DifferentialGeometry.FlatTorus.torPi Λ xt)
          (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) xt (R • DifferentialGeometry.Geometry.kleinAxis))
          (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) xt (R • DifferentialGeometry.Geometry.kleinAxis)) :=
      scaleMetric_inner _ _ _ _ _ _
    have h1' : inner ℝ (R • DifferentialGeometry.Geometry.kleinAxis) (R • DifferentialGeometry.Geometry.kleinAxis) =
        (DifferentialGeometry.FlatTorus.torMetric Λ).inner (DifferentialGeometry.FlatTorus.torPi Λ xt)
          (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) xt (R • DifferentialGeometry.Geometry.kleinAxis))
          (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) xt (R • DifferentialGeometry.Geometry.kleinAxis)) := h1
    rw [h2, ← h1', real_inner_self_eq_norm_sq, hv]
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hR.ne')]
  let _ := (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)
  let _ := radialScaledBundle (DifferentialGeometry.FlatTorus.torMetric Λ) R⁻¹ (inv_pos.mpr hR)
  let _ : IsContinuousRiemannianBundle E3 (fun x : DifferentialGeometry.FlatTorus.Tor Λ => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) (DifferentialGeometry.FlatTorus.torMetric Λ)).toContinuousRiemannianMetric)
  let _ : IsRiemannianManifold 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor Λ) :=
    radialScaledManifold (m := DifferentialGeometry.FlatTorus.torusMetricSpace Λ) (DifferentialGeometry.FlatTorus.torMetric Λ) (DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist Λ) R⁻¹
      (inv_pos.mpr hR)
  let _ : CompleteSpace (DifferentialGeometry.FlatTorus.Tor Λ) :=
    ((DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
  have hdR : @dist _ ((DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)).toDist
      (DifferentialGeometry.FlatTorus.torPi Λ xt) (DifferentialGeometry.FlatTorus.torPi Λ (xt + (202 : ℝ) • (R • DifferentialGeometry.Geometry.kleinAxis))) = 202 := by
    change R⁻¹ * @dist _ (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).toDist _ _ = 202
    rw [hd, mul_left_comm, inv_mul_cancel₀ hR.ne', mul_one]
  have hgeo2 : (fun t : ℝ => DifferentialGeometry.FlatTorus.torPi Λ (xt + t • (R • DifferentialGeometry.Geometry.kleinAxis))) =
      intrinsicGeodesic gR hnR (DifferentialGeometry.FlatTorus.torPi Λ xt)
        (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) xt (R • DifferentialGeometry.Geometry.kleinAxis)) := hgeo
  refine ⟨DifferentialGeometry.FlatTorus.torPi Λ xt, ?_, DifferentialGeometry.FlatTorus.torPi Λ (xt + (202 : ℝ) • (R • DifferentialGeometry.Geometry.kleinAxis)), ?_, ?_,
    mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) xt (R • DifferentialGeometry.Geometry.kleinAxis), hinner, ?_⟩
  · change R⁻¹ * @dist _ (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).toDist (DifferentialGeometry.FlatTorus.torPi Λ xt) j < 200
    rw [hxj, @dist_self _ (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).toPseudoMetricSpace, mul_zero]
    norm_num
  · change R⁻¹ * @dist _ (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).toDist
      (DifferentialGeometry.FlatTorus.torPi Λ (xt + (202 : ℝ) • (R • DifferentialGeometry.Geometry.kleinAxis))) j < 201 * 10000
    rw [← hxj, @dist_comm _ (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).toPseudoMetricSpace, hd, mul_left_comm,
      inv_mul_cancel₀ hR.ne', mul_one]
    norm_num
  · rw [hdR]
    norm_num
  · rw [hdR, ← hgeo2]

end Witness

end DifferentialGeometry.Geometry.Collapse
