module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.SphereCapProfileSmooth

public section

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Function
namespace DifferentialGeometry.Topology.ThreeManifold.ConnectedSum

lemma hasFDerivAt_norm {x : SphereUnitFilling.E3} (hx : x ≠ 0) :
    HasFDerivAt (fun v : SphereUnitFilling.E3 => ‖v‖) ((‖x‖)⁻¹ • innerSL ℝ x) x :=
  DifferentialGeometry.Analysis.hasFDerivAt_norm hx

lemma hasFDerivAt_smul_norm {h : ℝ → ℝ} {h' : ℝ} {x : SphereUnitFilling.E3} (hx : x ≠ 0)
    (hh : HasDerivAt h h' ‖x‖) :
    HasFDerivAt (fun v : SphereUnitFilling.E3 => h ‖v‖ • v)
      (h ‖x‖ • (1 : SphereUnitFilling.E3 →L[ℝ] SphereUnitFilling.E3)
        + (h' * (‖x‖)⁻¹) • ((innerSL ℝ x).smulRight x)) x :=
  DifferentialGeometry.Analysis.hasFDerivAt_smul_norm hx hh

lemma capRadialScaleFun_ne_zero {s : ℝ} (hs : 0 < s) : capRadialScaleFun s ≠ 0 := by
  have h1 : capRadius (2 / s) ≠ 0 := ne_of_gt (capRadius_pos _)
  have h2 : s ≠ 0 := ne_of_gt hs
  exact neg_ne_zero.mpr (div_ne_zero h1 h2)

lemma hasDerivAt_two_div {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun t : ℝ => 2 / t) (-2 / s ^ 2) s := by
  have h := (hasDerivAt_const (x := s) (c := (2 : ℝ))).div (hasDerivAt_id s) hs
  simp only [id_eq] at h
  have hder : (0 * s - 2 * 1) / s ^ 2 = -2 / s ^ 2 := by ring
  rw [hder] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  rfl

lemma hasDerivAt_capRadius_two_div {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => capRadius (2 / t))
      (deriv capRadius (2 / s) * (-2 / s ^ 2)) s := by
  have h2s : (0 : ℝ) < 2 / s := by positivity
  have h := (hasDerivAt_capRadius h2s).comp s (hasDerivAt_two_div (ne_of_gt hs))
  have hfix : -(capDensity (2 / s) * capRadius (2 / s)) = deriv capRadius (2 / s) :=
    (deriv_capRadius h2s).symm
  rw [hfix] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  rfl

lemma hasDerivAt_capRadialScaleFun {s : ℝ} (hs : 0 < s) :
    HasDerivAt capRadialScaleFun (deriv capRadialScaleFun s) s := by
  have h2 : HasDerivAt (fun t : ℝ => capRadius (2 / t))
      (deriv capRadius (2 / s) * (-2 / s ^ 2)) s := hasDerivAt_capRadius_two_div hs
  have h3 : HasDerivAt (fun t : ℝ => -(capRadius (2 / t) / t))
      (-((deriv capRadius (2 / s) * (-2 / s ^ 2)) * s - capRadius (2 / s) * 1) / s ^ 2) s := by
    have h := h2.neg.div (hasDerivAt_id s) (ne_of_gt hs)
    simp only [id_eq, Pi.neg_apply] at h
    have hder : ((-(deriv capRadius (2 / s) * (-2 / s ^ 2)) * s - -capRadius (2 / s) * 1) / s ^ 2)
        = -((deriv capRadius (2 / s) * (-2 / s ^ 2)) * s - capRadius (2 / s) * 1) / s ^ 2 := by
      ring
    rw [hder] at h
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.div_apply, id_eq, Pi.neg_apply, neg_div]
  have hfun : capRadialScaleFun = fun t : ℝ => -(capRadius (2 / t) / t) := rfl
  rw [hfun]
  exact h3.congr_deriv h3.deriv.symm

lemma mul_deriv_capRadialScaleFun_add {s : ℝ} (hs : 0 < s) :
    capRadialScaleFun s + s * deriv capRadialScaleFun s
      = -deriv (fun t : ℝ => capRadius (2 / t)) s := by
  have h1 : HasDerivAt (fun t : ℝ => capRadius (2 / t))
      (deriv capRadius (2 / s) * (-2 / s ^ 2)) s := hasDerivAt_capRadius_two_div hs
  have hprod : deriv (fun t : ℝ => t * capRadialScaleFun t) s
      = 1 * capRadialScaleFun s + s * deriv capRadialScaleFun s := by
    have h := deriv_mul (differentiableAt_id) (hasDerivAt_capRadialScaleFun hs).differentiableAt
    have hfun : (id * capRadialScaleFun) = fun t : ℝ => t * capRadialScaleFun t := rfl
    rw [hfun, deriv_id, id_eq] at h
    exact h
  have hev : (fun t : ℝ => t * capRadialScaleFun t) =ᶠ[𝓝 s]
      fun t : ℝ => -capRadius (2 / t) := by
    filter_upwards [isOpen_ne.mem_nhds (ne_of_gt hs)] with t ht
    rw [capRadialScaleFun, mul_neg, mul_div_cancel₀ _ ht]
  have hnegderiv : deriv (fun t : ℝ => -capRadius (2 / t)) s
      = -(deriv capRadius (2 / s) * (-2 / s ^ 2)) := by
    have h := h1.neg
    have hfun : (fun t : ℝ => -capRadius (2 / t)) = -(fun t : ℝ => capRadius (2 / t)) := rfl
    rw [hfun]
    exact h.deriv
  rw [hev.deriv_eq, hnegderiv] at hprod
  rw [one_mul] at hprod
  rw [← hprod, h1.deriv]

lemma mul_deriv_capRadialScaleFun_add_ne_zero {s : ℝ} (hs : 0 < s) :
    capRadialScaleFun s + s * deriv capRadialScaleFun s ≠ 0 := by
  have h2s : (0 : ℝ) < 2 / s := by positivity
  have hneg : deriv capRadius (2 / s) < 0 := deriv_capRadius_neg h2s
  have h := mul_deriv_capRadialScaleFun_add (s := s) hs
  rw [h]
  rw [(hasDerivAt_capRadius_two_div hs).deriv]
  refine neg_ne_zero.mpr (mul_ne_zero (ne_of_lt hneg) ?_)
  exact div_ne_zero (by norm_num) (ne_of_gt (pow_pos hs 2))

lemma hasFDerivAt_capRadialMap {x : SphereUnitFilling.E3} (hx : x ≠ 0) :
    HasFDerivAt capRadialMap
      (capRadialScaleFun ‖x‖ • (1 : SphereUnitFilling.E3 →L[ℝ] SphereUnitFilling.E3)
        + (deriv capRadialScaleFun ‖x‖ * (‖x‖)⁻¹) • ((innerSL ℝ x).smulRight x)) x := by
  have hxs : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
  have h := hasFDerivAt_smul_norm hx (hasDerivAt_capRadialScaleFun hxs)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
  exact capRadialMap_eq_smul v

theorem isLocalDiffeomorph_capRadialMap :
    IsLocalDiffeomorph 𝓘(ℝ, SphereUnitFilling.E3) 𝓘(ℝ, SphereUnitFilling.E3) ∞ capRadialMap := by
  have h := DifferentialGeometry.Analysis.isLocalDiffeomorph_radialMap (E := SphereUnitFilling.E3)
    (h := capRadialScaleFun) (c := -capRadius 2)
    contDiffOn_capRadialScaleFun eventually_capRadialScaleFun_eq
    (neg_ne_zero.mpr (ne_of_gt (capRadius_pos 2)))
    (fun s hs => capRadialScaleFun_ne_zero (s := s) hs)
    (fun s hs => mul_deriv_capRadialScaleFun_add_ne_zero (s := s) hs)
  have hfun : (fun v : SphereUnitFilling.E3 => capRadialScaleFun ‖v‖ • v) = capRadialMap := by
    funext v
    exact (capRadialMap_eq_smul v).symm
  rwa [hfun] at h

end DifferentialGeometry.Topology.ThreeManifold.ConnectedSum
