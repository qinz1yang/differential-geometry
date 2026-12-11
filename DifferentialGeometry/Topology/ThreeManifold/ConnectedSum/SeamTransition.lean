module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.Defs
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.SeamOrientation

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold Topology TopologicalSpace Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology
namespace ConnectedSumQuotient

variable {M : Type*} [TopologicalSpace M] [ChartedSpace csModel M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace csModel N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]
variable (c : BallChart 3 (𝓡 3) M) (d : BallChart 3 (𝓡 3) N) (a : csSphere ≃ₜ csSphere)

def puncturedOfCoord (y : csModel) (hy : y ∈ SeamShell) (h1 : 1 ≤ ‖y‖) : c.Punctured :=
  ⟨c.chart y, by
    rintro ⟨z, hz, heq⟩
    have hzsrc : z ∈ c.chart.source := c.ball_subset_source hz
    have hysrc : y ∈ c.chart.source := by
      apply c.closedBall_subset_source
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [hy.2]
    have hzy : z = y := c.chart.toPartialEquiv.injOn hzsrc hysrc heq
    have hzn : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [hzy] at hzn
    linarith⟩

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] [T2Space N] in
theorem puncturedOfCoord_val (y : csModel) (hy : y ∈ SeamShell) (h1 : 1 ≤ ‖y‖) :
    (puncturedOfCoord c y hy h1 : M) = c.chart y := rfl

def radialPuncturedOfCoord (y : csModel) (hy : y ∈ SeamShell) (h1 : 1 ≤ ‖y‖) : c.Punctured :=
  c.radialMap (seamDir ⟨y, hy⟩) ‖y‖ ⟨h1, by linarith [hy.2]⟩

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] [T2Space N] in
theorem radialPuncturedOfCoord_val (y : csModel) (hy : y ∈ SeamShell) (h1 : 1 ≤ ‖y‖) :
    (radialPuncturedOfCoord c y hy h1 : M) = c.chart y := by
  have h := radialMap_seamDir_coe c ⟨y, hy⟩ h1
  simpa only [radialPuncturedOfCoord] using h

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] [T2Space N] in
theorem puncturedOfCoord_eq_radialPuncturedOfCoord (y : csModel) (hy : y ∈ SeamShell)
    (h1 : 1 ≤ ‖y‖) :
    puncturedOfCoord c y hy h1 = radialPuncturedOfCoord c y hy h1 := by
  apply Subtype.ext
  rw [puncturedOfCoord_val, radialPuncturedOfCoord_val]

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] [T2Space N] in
theorem seamMap_eq_inl_puncturedOfCoord (y : csModel) (hy : y ∈ SeamShell) (h1 : 1 ≤ ‖y‖) :
    seamMap c d a ⟨y, hy⟩ = inl c d a (puncturedOfCoord c y hy h1) := by
  have h := seamLeft_eq_of_one_le c d a ⟨y, hy⟩ h1
  rw [seamMap_of_one_le c d a ⟨y, hy⟩ h1, h, puncturedOfCoord_eq_radialPuncturedOfCoord c y hy h1]
  congr 1

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] [T2Space N] in
theorem seamChartX_inl_puncturedOfCoord (y : csModel) (hy : y ∈ SeamShell) (h1 : 1 ≤ ‖y‖) :
    seamChartX c d a (inl c d a (puncturedOfCoord c y hy h1)) = y := by
  rw [← seamMap_eq_inl_puncturedOfCoord c d a y hy h1]
  exact seamChartX_apply_seamMap c d a ⟨y, hy⟩

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] [T2Space N] in
theorem reflectMap_mem_SeamShell (y : csModel) (hy : y ∈ SeamShell) :
    reflectMap a y ∈ SeamShell := by
  have hnorm : ‖reflectMap a y‖ = 2 - ‖y‖ := norm_reflectMap (by linarith [hy.2])
  rw [SeamShell]
  exact ⟨by rw [hnorm]; linarith [hy.2], by rw [hnorm]; linarith [hy.1]⟩

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] [T2Space N] in
theorem reflectMapInv_mem_SeamShell (y : csModel) (hy : y ∈ SeamShell) :
    reflectMapInv a y ∈ SeamShell := by
  have hnorm : ‖reflectMapInv a y‖ = 2 - ‖y‖ := norm_reflectMapInv (by linarith [hy.2])
  rw [SeamShell]
  exact ⟨by rw [hnorm]; linarith [hy.2], by rw [hnorm]; linarith [hy.1]⟩

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] [T2Space N] in
theorem one_le_norm_reflectMap (y : csModel) (hlt : ‖y‖ < 1) :
    1 ≤ ‖reflectMap a y‖ := by
  rw [norm_reflectMap (by linarith)]
  linarith

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] [T2Space N] in
theorem lt_one_norm_reflectMapInv (y : csModel) (hy : y ∈ SeamShell) (h1 : 1 < ‖y‖) :
    ‖reflectMapInv a y‖ < 1 := by
  rw [norm_reflectMapInv (by linarith [hy.2])]
  linarith

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] [T2Space N] in
theorem seamMap_eq_inr_puncturedOfCoord (y : csModel) (hy : y ∈ SeamShell) (hlt : ‖y‖ < 1) :
    seamMap c d a ⟨y, hy⟩ = inr c d a (puncturedOfCoord d (reflectMap a y)
      (reflectMap_mem_SeamShell a y hy) (one_le_norm_reflectMap a y hlt)) := by
  have h := seamRight_eq_of_lt_one c d a ⟨y, hy⟩ hlt
  rw [seamMap_of_lt_one c d a ⟨y, hy⟩ (by simpa using not_le.mpr hlt), h]
  congr 1
  apply Subtype.ext
  rw [puncturedOfCoord_val]
  exact radialMap_a_seamDir_coe d a ⟨y, hy⟩ hlt

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] [T2Space N] in
theorem seamMap_reflectMapInv_eq_inr (y : csModel) (hy : y ∈ SeamShell) (h1 : 1 < ‖y‖) :
    seamMap c d a ⟨reflectMapInv a y, reflectMapInv_mem_SeamShell a y hy⟩ =
      inr c d a (puncturedOfCoord d y hy (le_of_lt h1)) := by
  have hlt : ‖reflectMapInv a y‖ < 1 := lt_one_norm_reflectMapInv a y hy h1
  rw [seamMap_eq_inr_puncturedOfCoord c d a (reflectMapInv a y)
    (reflectMapInv_mem_SeamShell a y hy) hlt]
  congr 1
  apply Subtype.ext
  rw [puncturedOfCoord_val, puncturedOfCoord_val, reflectMap_reflectMapInv a ⟨y, hy⟩]

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] [T2Space N] in
theorem seamChartX_inr_puncturedOfCoord (y : csModel) (hy : y ∈ SeamShell) (h1 : 1 < ‖y‖) :
    seamChartX c d a (inr c d a (puncturedOfCoord d y hy (le_of_lt h1))) = reflectMapInv a y := by
  rw [← seamMap_reflectMapInv_eq_inr c d a y hy h1]
  exact seamChartX_apply_seamMap c d a ⟨reflectMapInv a y, reflectMapInv_mem_SeamShell a y hy⟩

def leftSeamTransition (y : csModel) : csModel :=
  if h : y ∈ SeamShell ∧ 1 ≤ ‖y‖ then
    seamChartX c d a (inl c d a (puncturedOfCoord c y h.1 h.2))
  else y

def rightSeamTransition (y : csModel) : csModel :=
  if h : y ∈ SeamShell ∧ 1 ≤ ‖y‖ then
    seamChartX c d a (inr c d a (puncturedOfCoord d y h.1 h.2))
  else y

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] [T2Space N] in
theorem leftSeamTransition_eventuallyEq (x : csModel) (hx : x ∈ SeamShell) (h1 : 1 < ‖x‖) :
    leftSeamTransition c d a =ᶠ[𝓝 x] id := by
  have hU : {y : csModel | y ∈ SeamShell ∧ 1 < ‖y‖} ∈ 𝓝 x :=
    (isOpen_seamShell.inter (isOpen_lt continuous_const continuous_norm)).mem_nhds ⟨hx, h1⟩
  refine Filter.eventuallyEq_of_mem hU fun y hy => ?_
  rw [leftSeamTransition, dite_eq_left ⟨hy.1, le_of_lt hy.2⟩]
  exact seamChartX_inl_puncturedOfCoord c d a y hy.1 (le_of_lt hy.2)

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] [T2Space N] in
theorem rightSeamTransition_eventuallyEq (x : csModel) (hx : x ∈ SeamShell) (h1 : 1 < ‖x‖) :
    rightSeamTransition c d a =ᶠ[𝓝 x] reflectMapInv a := by
  have hU : {y : csModel | y ∈ SeamShell ∧ 1 < ‖y‖} ∈ 𝓝 x :=
    (isOpen_seamShell.inter (isOpen_lt continuous_const continuous_norm)).mem_nhds ⟨hx, h1⟩
  refine Filter.eventuallyEq_of_mem hU fun y hy => ?_
  rw [rightSeamTransition, dite_eq_left ⟨hy.1, le_of_lt hy.2⟩]
  exact seamChartX_inr_puncturedOfCoord c d a y hy.1 hy.2

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] [T2Space N] in
theorem fderiv_leftSeamTransition (x : csModel) (hx : x ∈ SeamShell) (h1 : 1 < ‖x‖) :
    fderiv ℝ (leftSeamTransition c d a) x = 1 := by
  rw [(leftSeamTransition_eventuallyEq c d a x hx h1).fderiv_eq, fderiv_id]
  rfl

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] [T2Space N] in
theorem fderiv_rightSeamTransition (x : csModel) (hx : x ∈ SeamShell) (h1 : 1 < ‖x‖) :
    fderiv ℝ (rightSeamTransition c d a) x = fderiv ℝ (reflectMapInv a) x := by
  rw [(rightSeamTransition_eventuallyEq c d a x hx h1).fderiv_eq]

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] [T2Space N] in
theorem det_fderiv_leftSeamTransition (x : csModel) (hx : x ∈ SeamShell) (h1 : 1 < ‖x‖) :
    LinearMap.det (fderiv ℝ (leftSeamTransition c d a) x : csModel →ₗ[ℝ] csModel) = 1 := by
  rw [fderiv_leftSeamTransition c d a x hx h1]
  exact LinearMap.det_id

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space M] [T2Space N] in
theorem det_fderiv_rightSeamTransition_pos (aD : csSphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ csSphere)
    (ha : aD.preservesOrientation (sphereOrientation 2 (by decide))
      (sphereOrientation 2 (by decide)).opposite)
    (x : csModel) (hx : x ∈ SeamShell) (h1 : 1 < ‖x‖) :
    0 < LinearMap.det
      (fderiv ℝ (rightSeamTransition c d aD.toHomeomorph) x : csModel →ₗ[ℝ] csModel) := by
  rw [fderiv_rightSeamTransition c d aD.toHomeomorph x hx h1]
  refine det_fderiv_reflectMapInv_pos aD ha (norm_pos_iff.mpr ?_) (by linarith [hx.2])
  intro h
  rw [h, norm_zero] at h1
  linarith

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] [T2Space N] in
theorem exists_interiorLeft_eq_seamMap (aD : csSphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ csSphere)
    (x : csModel) (hx : x ∈ SeamShell) (h1 : 1 < ‖x‖) :
    ∃ u : c.interior, interiorLeft c d aD u = seamMap c d aD.toHomeomorph ⟨x, hx⟩ := by
  refine ⟨⟨(radialPuncturedOfCoord c x hx (le_of_lt h1) : M),
    radialMap_mem_interior c (z := seamDir ⟨x, hx⟩) ⟨le_of_lt h1, by linarith [hx.2]⟩ h1⟩, ?_⟩
  have key : c.interiorToPunctured ⟨(radialPuncturedOfCoord c x hx (le_of_lt h1) : M),
      radialMap_mem_interior c (z := seamDir ⟨x, hx⟩) ⟨le_of_lt h1, by linarith [hx.2]⟩ h1⟩
      = puncturedOfCoord c x hx (le_of_lt h1) := by
    apply Subtype.ext
    rw [BallChart.interiorToPunctured_val, puncturedOfCoord_val, radialPuncturedOfCoord_val]
  change inl c d aD.toHomeomorph (c.interiorToPunctured _) = seamMap c d aD.toHomeomorph ⟨x, hx⟩
  rw [key, ← seamMap_eq_inl_puncturedOfCoord c d aD.toHomeomorph x hx (le_of_lt h1)]

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [IsManifold (𝓡 3) ∞ N] in
theorem exists_interiorRight_eq_seamMap (aD : csSphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ csSphere)
    (x : csModel) (hx : x ∈ SeamShell) (hlt : ‖x‖ < 1) :
    ∃ v : d.interior, interiorRight c d aD v = seamMap c d aD.toHomeomorph ⟨x, hx⟩ := by
  refine ⟨⟨(d.radialMap (aD.toHomeomorph (seamDir ⟨x, hx⟩)) (2 - ‖x‖)
      ⟨by linarith, by linarith [hx.1]⟩ : N),
    radialMap_mem_interior d (z := aD.toHomeomorph (seamDir ⟨x, hx⟩))
      ⟨by linarith, by linarith [hx.1]⟩ (by linarith)⟩, ?_⟩
  have key : d.interiorToPunctured ⟨(d.radialMap (aD.toHomeomorph (seamDir ⟨x, hx⟩)) (2 - ‖x‖)
      ⟨by linarith, by linarith [hx.1]⟩ : N),
      radialMap_mem_interior d (z := aD.toHomeomorph (seamDir ⟨x, hx⟩))
        ⟨by linarith, by linarith [hx.1]⟩ (by linarith)⟩
      = puncturedOfCoord d (reflectMap aD.toHomeomorph x)
        (reflectMap_mem_SeamShell aD.toHomeomorph x hx)
        (one_le_norm_reflectMap aD.toHomeomorph x hlt) := by
    apply Subtype.ext
    rw [BallChart.interiorToPunctured_val, puncturedOfCoord_val,
      radialMap_a_seamDir_coe d aD.toHomeomorph ⟨x, hx⟩ hlt]
  change inr c d aD.toHomeomorph (d.interiorToPunctured _) = seamMap c d aD.toHomeomorph ⟨x, hx⟩
  rw [key, ← seamMap_eq_inr_puncturedOfCoord c d aD.toHomeomorph x hx hlt]

end ConnectedSumQuotient

namespace ThreeManifold.ConnectedSum

open ConnectedSumQuotient

universe u

variable {M : ClosedOrientedManifold.{u} 3}

def chartTangentEquiv (c : OrientedBallChart M) {x : csModel} (hx : x ∈ c.chart.source) :
    TangentSpace 𝓘(ℝ, csModel) x ≃L[ℝ] TangentSpace (𝓡 3) (c.chart x) :=
  IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
    (PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ c.chart hx) (by simp)

theorem orientation_map_chartTangentEquiv_symm (c : OrientedBallChart M) {x : csModel}
    (hx : x ∈ c.chart.source) :
    Orientation.map (Fin 3) (chartTangentEquiv c hx).toLinearEquiv.symm
        (M.orientation.orientation (c.chart x)) =
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
        (NormedSpace.fromTangentSpace x).symm.toLinearEquiv).orientation := by
  rw [← c.preserves_orientation x hx]
  exact orientation_map_symm_map _ _

end ThreeManifold.ConnectedSum
end DifferentialGeometry.Topology

section BoundaryAttachmentIsotopy

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

abbrev BoundaryAttachmentSphere :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

def BoundaryAttachmentIsotopic (a a' : BoundaryAttachment) : Prop :=
  ∃ H : ℝ → Diffeomorph (𝓡 2) (𝓡 2)
      BoundaryAttachmentSphere BoundaryAttachmentSphere ∞,
    ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun q : ℝ × BoundaryAttachmentSphere => H q.1 q.2) ∧
    ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun q : ℝ × BoundaryAttachmentSphere => (H q.1).symm q.2) ∧
    H 0 = a.1 ∧ H 1 = a'.1

def SphereDiffeomorphIsotopicToIdentity
    (f : Diffeomorph (𝓡 2) (𝓡 2)
      BoundaryAttachmentSphere BoundaryAttachmentSphere ∞) : Prop :=
  ∃ J : ℝ → Diffeomorph (𝓡 2) (𝓡 2)
      BoundaryAttachmentSphere BoundaryAttachmentSphere ∞,
    ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun q : ℝ × BoundaryAttachmentSphere => J q.1 q.2) ∧
    ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun q : ℝ × BoundaryAttachmentSphere => (J q.1).symm q.2) ∧
    J 0 = f ∧ J 1 = Diffeomorph.refl (𝓡 2) BoundaryAttachmentSphere ∞

theorem sphereDiffeomorphIsotopicToIdentity_refl :
    SphereDiffeomorphIsotopicToIdentity
      (Diffeomorph.refl (𝓡 2) BoundaryAttachmentSphere ∞) := by
  refine ⟨fun _ => Diffeomorph.refl (𝓡 2) BoundaryAttachmentSphere ∞,
    contMDiff_snd, contMDiff_snd, rfl, rfl⟩

theorem boundaryAttachmentIsotopic_refl (a : BoundaryAttachment) :
    BoundaryAttachmentIsotopic a a := by
  refine ⟨fun _ => a.1, ?_, ?_, rfl, rfl⟩
  · exact a.1.contMDiff.comp contMDiff_snd
  exact a.1.symm.contMDiff.comp contMDiff_snd

theorem boundaryAttachmentIsotopic_of_sphereDiffeomorphIsotopicToIdentity
    (a a' : BoundaryAttachment)
    (h : SphereDiffeomorphIsotopicToIdentity (a'.1.trans a.1.symm)) :
    BoundaryAttachmentIsotopic a a' := by
  obtain ⟨J, hJ, hJi, hJ0, hJ1⟩ := h
  let H : ℝ → Diffeomorph (𝓡 2) (𝓡 2)
      BoundaryAttachmentSphere BoundaryAttachmentSphere ∞ :=
    fun t => (J (1 - t)).trans a.1
  have htime : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) ∞
      (fun q : ℝ × BoundaryAttachmentSphere => (1 - q.1, q.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hH : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun q : ℝ × BoundaryAttachmentSphere => H q.1 q.2) := by
    dsimp only [H]
    change ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun q : ℝ × BoundaryAttachmentSphere => a.1 (J (1 - q.1) q.2))
    exact a.1.contMDiff.comp (hJ.comp htime)
  have hHi : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun q : ℝ × BoundaryAttachmentSphere => (H q.1).symm q.2) := by
    dsimp only [H]
    change ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun q : ℝ × BoundaryAttachmentSphere => (J (1 - q.1)).symm (a.1.symm q.2))
    exact hJi.comp ((contMDiff_const.sub contMDiff_fst).prodMk
      (a.1.symm.contMDiff.comp contMDiff_snd))
  refine ⟨H, hH, hHi, ?_, ?_⟩
  · apply Diffeomorph.ext
    intro x
    simp only [H, Diffeomorph.coe_trans, Function.comp_apply, sub_zero, hJ1]
    rfl
  · apply Diffeomorph.ext
    intro x
    simp only [H, Diffeomorph.coe_trans, Function.comp_apply, sub_self, hJ0]
    exact Diffeomorph.apply_symm_apply a.1 (a'.1 x)

def SmaleMunkresSphereIsotopy : Prop :=
  ∀ f : Diffeomorph (𝓡 2) (𝓡 2)
      BoundaryAttachmentSphere BoundaryAttachmentSphere ∞,
    f.preservesOrientation (sphereOrientation 2 (by decide))
      (sphereOrientation 2 (by decide)) →
    SphereDiffeomorphIsotopicToIdentity f

theorem boundaryAttachmentIsotopic_of_smaleMunkres
    (h : SmaleMunkresSphereIsotopy) (a a' : BoundaryAttachment) :
    BoundaryAttachmentIsotopic a a' :=
  boundaryAttachmentIsotopic_of_sphereDiffeomorphIsotopicToIdentity a a'
    (h (a'.1.trans a.1.symm)
      (Diffeomorph.preservesOrientation_trans a'.2
        (Diffeomorph.preservesOrientation_symm a.2)))

end DifferentialGeometry.Topology

end

end BoundaryAttachmentIsotopy
