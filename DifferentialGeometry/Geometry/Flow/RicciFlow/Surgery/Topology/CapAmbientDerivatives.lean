import Mathlib.Analysis.InnerProductSpace.Calculus
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ThreeBallChartDictionary
import DifferentialGeometry.Geometry.Coordinates.StereographicDerivatives

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

open private standardNeckCapDenAmbient_eq standardNeckCapDenNe standardNeckCapAmbientS
  standardNeckCapAmbientT from
  DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ThreeBallChartDictionary

private theorem toSpanSingleton_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ℝ) (L : F →L[ℝ] ℝ) :
    (ContinuousLinearMap.toSpanSingleton ℝ a) ∘SL L = a • L := by
  ext h
  simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm]

theorem hasFDerivAt_capNormSq (v : E3) :
    HasFDerivAt (fun w : E3 => ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ v) v := by
  simpa only [two_nsmul, two_smul ℝ] using (hasStrictFDerivAt_norm_sq v).hasFDerivAt

theorem hasFDerivAt_capDen (v : E3) :
    HasFDerivAt (fun w : E3 => 1 + standardNeckCapAmbientRadius ^ 2 * ‖w‖ ^ 2)
      ((2 * standardNeckCapAmbientRadius ^ 2) • innerSL ℝ v) v := by
  have h1 := (hasFDerivAt_capNormSq v).const_mul (standardNeckCapAmbientRadius ^ 2)
  have h2 := h1.const_add (1 : ℝ)
  simpa [smul_smul, mul_comm, mul_left_comm, mul_assoc] using h2

theorem hasFDerivAt_capDenInv (v : E3) :
    HasFDerivAt ((fun x : ℝ => x⁻¹) ∘ standardNeckCapDenAmbient)
      (ContinuousLinearMap.toSpanSingleton ℝ (-(standardNeckCapDenAmbient v ^ 2)⁻¹) ∘SL
        ((2 * standardNeckCapAmbientRadius ^ 2) • innerSL ℝ v)) v := by
  have h := DifferentialGeometry.Geometry.hasFDerivAt_inv_one_add_mul_norm_sq
    (E := E3) standardNeckCapAmbientRadius standardNeckCapRadius_pos v
  have hfun : ((fun x : ℝ => x⁻¹) ∘ standardNeckCapDenAmbient) =
      fun w : E3 => (1 + standardNeckCapAmbientRadius ^ 2 * ‖w‖ ^ 2)⁻¹ := by
    funext w
    rw [Function.comp_apply, standardNeckCapDenAmbient_eq]
  rw [hfun]
  convert h using 1
  ext w
  simp [ContinuousLinearMap.toSpanSingleton_apply, standardNeckCapDenAmbient_eq,
    div_eq_mul_inv]
  ring

theorem hasFDerivAt_capNumT (v : E3) :
    HasFDerivAt (fun w : E3 => 1 - standardNeckCapAmbientRadius ^ 2 * ‖w‖ ^ 2)
      ((-(2 * standardNeckCapAmbientRadius ^ 2)) • innerSL ℝ v) v := by
  have h := (hasFDerivAt_capNormSq v).const_mul (standardNeckCapAmbientRadius ^ 2)
  have h2 := h.const_sub (1 : ℝ)
  simpa [neg_smul, smul_smul, mul_comm, mul_left_comm, mul_assoc] using h2

theorem hasFDerivAt_capSRaw (v : E3) :
    HasFDerivAt (fun w : E3 => (2 * standardNeckCapAmbientRadius) *
        ((fun x : ℝ => x⁻¹) ∘ standardNeckCapDenAmbient) w)
      ((2 * standardNeckCapAmbientRadius) •
        (ContinuousLinearMap.toSpanSingleton ℝ (-(standardNeckCapDenAmbient v ^ 2)⁻¹) ∘SL
          ((2 * standardNeckCapAmbientRadius ^ 2) • innerSL ℝ v))) v :=
  (hasFDerivAt_capDenInv v).const_mul (2 * standardNeckCapAmbientRadius)

theorem hasFDerivAt_capTRaw (v : E3) :
    HasFDerivAt ((fun w : E3 => 1 - standardNeckCapAmbientRadius ^ 2 * ‖w‖ ^ 2) *
        ((fun x : ℝ => x⁻¹) ∘ standardNeckCapDenAmbient))
      ((1 - standardNeckCapAmbientRadius ^ 2 * ‖v‖ ^ 2) •
          ContinuousLinearMap.toSpanSingleton ℝ (-(standardNeckCapDenAmbient v ^ 2)⁻¹) ∘SL
            ((2 * standardNeckCapAmbientRadius ^ 2) • (innerSL ℝ) v) +
        ((fun x : ℝ => x⁻¹) ∘ standardNeckCapDenAmbient) v • -(2 * standardNeckCapAmbientRadius ^ 2) • (innerSL ℝ) v)
      v :=
  (hasFDerivAt_capNumT v).mul (hasFDerivAt_capDenInv v)

theorem hasFDerivAt_capURaw (v : E3) :
    HasFDerivAt ((fun w : E3 => 2 * standardNeckCapAmbientRadius *
        ((fun x : ℝ => x⁻¹) ∘ standardNeckCapDenAmbient) w) • id)
      ((2 * standardNeckCapAmbientRadius *
            ((fun x : ℝ => x⁻¹) ∘ standardNeckCapDenAmbient) v) • ContinuousLinearMap.id ℝ E3 +
          ((2 * standardNeckCapAmbientRadius) •
                ContinuousLinearMap.toSpanSingleton ℝ (-(standardNeckCapDenAmbient v ^ 2)⁻¹) ∘SL
                  ((2 * standardNeckCapAmbientRadius ^ 2) • (innerSL ℝ) v)).smulRight
            (id v))
      v :=
  (hasFDerivAt_capSRaw v).smul (hasFDerivAt_id v)

end DifferentialGeometry.RicciFlow.Surgery.Topology
