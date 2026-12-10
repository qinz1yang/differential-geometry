module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusAdaptedLines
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

public import DifferentialGeometry.Geometry.Geodesic.Rescaling

public section

set_option autoImplicit false

noncomputable section

open Set Function _root_.Metric Bundle
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Geodesic.Equation
open scoped Manifold ContDiff Topology ENNReal

open DifferentialGeometry.FlatTorus

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace

section Test

variable (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {R : ℝ} (hR : 0 < R)

include hR in
theorem torWrap_lift {x j : DifferentialGeometry.FlatTorus.Tor Λ}
    (h : @dist _ ((DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)).toDist x j < 200) :
    ∃ xt : E3, DifferentialGeometry.FlatTorus.torPi Λ xt = x ∧ ‖xt - torLift Λ j‖ < 200 * R := by
  have h1 := torRescaledBall Λ hR h
  obtain ⟨xt, hxt, hxt'⟩ := exists_lift_of_dist_lt Λ (torLift Λ j) x (r := 200 * R)
    (by rw [torPi_torLift, dist_comm]; exact h1)
  exact ⟨xt, hxt, by rwa [norm_sub_rev] at hxt'⟩

variable {β : ℕ → ℝ} (hβ2 : 0 < β 2) (hβ2s : β 2 ≤ 1 / 10 ^ 7)
  (hLp : 8 * R / β 2 ≤ FlatTorus.planePeriod Λ)

include hR hβ2 hβ2s hLp in
theorem torTest (j : DifferentialGeometry.FlatTorus.Tor Λ) {γ : ℝ} (hγ : 0 < γ) :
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
    ∀ x ∈ ball j 200, ∀ z ∈ ball j (201 * 10000), 201 < dist x z →
      ∀ w : TangentSpace 𝓘(ℝ, E3) x, gR.inner x w w = 1 →
      intrinsicGeodesic gR hnR x w (dist x z) = z →
      ‖mvfderiv (I := 𝓘(ℝ, E3)) (torEta Λ R j) x w -
        (dist x z)⁻¹ • (torEta Λ R j z - torEta Λ R j x)‖ < γ := by
  intro hMc gR hnR x hx z hz hxz w hw hgeo
  let _ := (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)
  let _ := radialScaledBundle (DifferentialGeometry.FlatTorus.torMetric Λ) R⁻¹ (inv_pos.mpr hR)
  let _ : IsContinuousRiemannianBundle E3 (fun x : DifferentialGeometry.FlatTorus.Tor Λ => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) (DifferentialGeometry.FlatTorus.torMetric Λ)).toContinuousRiemannianMetric)
  let _ : IsRiemannianManifold 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor Λ) :=
    radialScaledManifold (m := DifferentialGeometry.FlatTorus.torusMetricSpace Λ) (DifferentialGeometry.FlatTorus.torMetric Λ) (DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist Λ) R⁻¹
      (inv_pos.mpr hR)
  let _ : CompleteSpace (DifferentialGeometry.FlatTorus.Tor Λ) :=
    ((DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
  obtain ⟨xt, rfl, hxt⟩ := torWrap_lift Λ hR (mem_ball.mp hx)
  have hloc := DifferentialGeometry.FlatTorus.torPi_isLocalDiffeomorph Λ
  let hD := hloc.mfderivToContinuousLinearEquiv (n := ∞) (by decide : (∞ : WithTop ℕ∞) ≠ 0) xt
  have hcoe : (hD : TangentSpace 𝓘(ℝ, E3) xt →L[ℝ] TangentSpace 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ xt)) =
      mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) xt :=
    hloc.mfderivToContinuousLinearEquiv_coe (n := ∞) (by decide : (∞ : WithTop ℕ∞) ≠ 0) xt
  let v : E3 := hD.symm w
  have hwv : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) xt v = w := by
    rw [← hcoe]
    exact hD.apply_symm_apply w
  have hnorm : ‖v‖ = R := by
    have h1 := localPullMetric_inner (DifferentialGeometry.FlatTorus.torMetric Λ) (DifferentialGeometry.FlatTorus.torPi Λ) hloc xt v v
    rw [DifferentialGeometry.FlatTorus.torMetric_localPull, hwv, euclideanMetric_inner] at h1
    have h2 : gR.inner (DifferentialGeometry.FlatTorus.torPi Λ xt) w w = (R⁻¹ ^ 2) *
        (DifferentialGeometry.FlatTorus.torMetric Λ).inner (DifferentialGeometry.FlatTorus.torPi Λ xt) w w := scaleMetric_inner _ _ _ _ _ _
    have h1' : inner ℝ v v = (DifferentialGeometry.FlatTorus.torMetric Λ).inner (DifferentialGeometry.FlatTorus.torPi Λ xt) w w := h1
    rw [h2, ← h1', real_inner_self_eq_norm_sq] at hw
    have hw' : R⁻¹ ^ 2 * ‖v‖ ^ 2 = 1 := hw
    have h3 : ‖v‖ ^ 2 = R ^ 2 := by
      calc
        ‖v‖ ^ 2 = (R * R⁻¹) ^ 2 * ‖v‖ ^ 2 := by
          rw [mul_inv_cancel₀ (ne_of_gt hR), one_pow, one_mul]
        _ = R ^ 2 * (R⁻¹ ^ 2 * ‖v‖ ^ 2) := by rw [mul_pow, mul_assoc]
        _ = R ^ 2 := by rw [hw', mul_one]
    exact (sq_eq_sq₀ (norm_nonneg _) hR.le).mp h3
  have hΓ : IsGeodesic (I := 𝓘(ℝ, E3)) (scaleMetric 1 one_pos gR)
      (fun t : ℝ => DifferentialGeometry.FlatTorus.torPi Λ (xt + t • v)) :=
    (DifferentialGeometry.Geometry.isGeodesic_scaleMetric_iff 1 one_pos).mpr
      (DifferentialGeometry.FlatTorus.isGeodesic_torPi_line Λ (c := R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) xt v)
  have hcont : Continuous (fun t : ℝ => DifferentialGeometry.FlatTorus.torPi Λ (xt + t • v)) :=
    (DifferentialGeometry.FlatTorus.contMDiff_torPi Λ).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have h0 : DifferentialGeometry.FlatTorus.torPi Λ (xt + (0 : ℝ) • v) = DifferentialGeometry.FlatTorus.torPi Λ xt := by
    rw [zero_smul, add_zero]
  have hder : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) (fun t : ℝ => DifferentialGeometry.FlatTorus.torPi Λ (xt + t • v)) 0 (1 : ℝ) :
      E3) = (w : E3) := by
    let γ' : ℝ → E3 := fun t => xt + t • v
    have hγd : HasDerivAt γ' v 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add xt
      rwa [one_smul] at h
    have hγm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) γ' 0 :=
      hγd.differentiableAt.mdifferentiableAt
    have hγ0 : γ' 0 = xt := by
      change xt + (0 : ℝ) • v = xt
      rw [zero_smul, add_zero]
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
    have h5 : (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ) xt v : E3) = (w : E3) :=
      congrArg (fun a : TangentSpace 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ xt) => (a : E3)) hwv
    change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.torPi Λ ∘ γ') 0 (1 : ℝ) : E3) = _
    rw [h3, h4, hγder, h5]
  have hGeo := DifferentialGeometry.Geometry.eq_intrinsicGeodesic_of_isGeodesic_scaleMetric gR hnR one_pos hΓ hcont h0 hder
  have hgeo' : DifferentialGeometry.FlatTorus.torPi Λ (xt + (dist (DifferentialGeometry.FlatTorus.torPi Λ xt) z) • v) = z :=
    (congr_fun hGeo (dist (DifferentialGeometry.FlatTorus.torPi Λ xt) z)).trans hgeo
  have hDnn : 0 ≤ dist (DifferentialGeometry.FlatTorus.torPi Λ xt) z := dist_nonneg
  have hDlt : dist (DifferentialGeometry.FlatTorus.torPi Λ xt) z < 2010200 := by
    have h1 : dist (DifferentialGeometry.FlatTorus.torPi Λ xt) j < 200 := mem_ball.mp hx
    have h2 : dist z j < 201 * 10000 := mem_ball.mp hz
    calc
      dist (DifferentialGeometry.FlatTorus.torPi Λ xt) z ≤ dist (DifferentialGeometry.FlatTorus.torPi Λ xt) j + dist z j :=
        dist_triangle_right (DifferentialGeometry.FlatTorus.torPi Λ xt) z j
      _ < 200 + (201 * 10000) := add_lt_add h1 h2
      _ = 2010200 := by norm_num
  obtain ⟨D, hdD⟩ : ∃ D, D = dist (DifferentialGeometry.FlatTorus.torPi Λ xt) z := ⟨_, rfl⟩
  rw [← hdD] at hDnn hDlt hxz hgeo' ⊢
  have key := torEta_line Λ hR hβ2 hβ2s hLp j xt v hDnn hxt hnorm hDlt
  have hmf := mfderiv_torEta Λ hR hβ2 hβ2s hLp j xt hxt v
  rw [hwv] at hmf
  rw [← hgeo', key]
  have hmv : mvfderiv (I := 𝓘(ℝ, E3)) (torEta Λ R j) (DifferentialGeometry.FlatTorus.torPi Λ xt) w =
      R⁻¹ • FlatTorus.planeL v := hmf
  rw [hmv, smul_smul,
    inv_mul_cancel₀ (ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 201) hxz)),
    one_smul, sub_self, norm_zero]
  exact hγ

end Test

end DifferentialGeometry.Geometry.Collapse
