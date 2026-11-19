/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.FirstVariation

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Varifold

omit [MeasurableSpace E] [BorelSpace E] in
theorem tangentialDivergence_eq_trace (X : E → E) (x : E) (S : Grassmannian n E) :
    tangentialDivergence X x S = LinearMap.trace ℝ E
      ((fderiv ℝ X x).toLinearMap.comp S.starProjection.toLinearMap) := rfl

def radialVectorField (ξ : E) (γ : ℝ → ℝ) (y : E) : E :=
  γ ‖y - ξ‖ • (y - ξ)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem hasFDerivAt_radius (ξ y : E) (hy : y ≠ ξ) :
    HasFDerivAt (fun z ↦ ‖z - ξ‖) (‖y - ξ‖⁻¹ • innerSL ℝ (y - ξ)) y := by
  have hd := (hasFDerivAt_sub_const (x := y) ξ).norm_sq
  have hn : ‖y - ξ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)
  have hh := hd.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _), ContinuousLinearMap.comp_id] at hh
  convert hh using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [smul_apply, smul_eq_mul, two_smul, add_apply]
  field_simp
  ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem hasFDerivAt_radialVectorField (ξ y : E) (hy : y ≠ ξ)
    {γ : ℝ → ℝ} {γ' : ℝ} (hγ : HasDerivAt γ γ' ‖y - ξ‖) :
    HasFDerivAt (radialVectorField ξ γ)
      (γ ‖y - ξ‖ • ContinuousLinearMap.id ℝ E +
        (γ' / ‖y - ξ‖) • (innerSL ℝ (y - ξ)).smulRight (y - ξ)) y := by
  have hh := (hγ.comp_hasFDerivAt y (hasFDerivAt_radius ξ y hy)).smul
    (hasFDerivAt_sub_const (x := y) ξ)
  convert hh using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    simp [div_eq_mul_inv, mul_smul]

omit [MeasurableSpace E] [BorelSpace E] in
theorem tangentialDivergence_radialVectorField (ξ y : E)
    (S : Grassmannian n E) (hy : y ≠ ξ) {γ : ℝ → ℝ} {γ' : ℝ}
    (hγ : HasDerivAt γ γ' ‖y - ξ‖) :
    tangentialDivergence (radialVectorField ξ γ) y S =
      n * γ ‖y - ξ‖ + (γ' / ‖y - ξ‖) * ‖S.starProjection (y - ξ)‖ ^ 2 := by
  rw [tangentialDivergence_eq_trace, (hasFDerivAt_radialVectorField ξ y hy hγ).fderiv]
  simp only [Grassmannian.starProjection]
  rw [trace_radialEndomorphism, S.finrank_eq, innerSL_apply_apply]
  have hinner : inner ℝ (y - ξ) (S.toSubmodule.starProjection (y - ξ)) =
      ‖S.toSubmodule.starProjection (y - ξ)‖ ^ 2 := by
    rw [real_inner_comm]
    simpa using (Submodule.re_inner_starProjection_eq_normSq (K := S.toSubmodule) (y - ξ))
  rw [hinner]
  ring

namespace Grassmannian

def normalizedRadialNormalSq (S : Grassmannian n E) (ξ y : E) (_hy : y ≠ ξ) : ℝ :=
  ‖S.normalProjection (‖y - ξ‖⁻¹ • (y - ξ))‖ ^ 2

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_projection_sq_eq_sub (S : Grassmannian n E) (ξ y : E) :
    ‖S.starProjection (y - ξ)‖ ^ 2 =
      ‖y - ξ‖ ^ 2 - ‖S.normalProjection (y - ξ)‖ ^ 2 := by
  have h := S.toSubmodule.norm_sq_eq_add_norm_sq_starProjection (y - ξ)
  change ‖y - ξ‖ ^ 2 = ‖S.starProjection (y - ξ)‖ ^ 2 +
    ‖S.normalProjection (y - ξ)‖ ^ 2 at h
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
theorem norm_normalProjection_radial_sq (S : Grassmannian n E) (ξ y : E) (hy : y ≠ ξ) :
    ‖S.normalProjection (y - ξ)‖ ^ 2 = ‖y - ξ‖ ^ 2 * S.normalizedRadialNormalSq ξ y hy := by
  rw [normalizedRadialNormalSq, Grassmannian.normalProjection, map_smul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  have h : ‖y - ξ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)
  field_simp [h]

omit [MeasurableSpace E] [BorelSpace E] in
theorem norm_project_radial_sq (S : Grassmannian n E) (ξ y : E) (hy : y ≠ ξ) :
    ‖S.starProjection (y - ξ)‖ ^ 2 =
      ‖y - ξ‖ ^ 2 * (1 - S.normalizedRadialNormalSq ξ y hy) := by
  rw [norm_projection_sq_eq_sub, S.norm_normalProjection_radial_sq ξ y hy]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem normalizedRadialNormalSq_eq_ratio (S : Grassmannian n E) (ξ y : E) (hy : y ≠ ξ) :
    S.normalizedRadialNormalSq ξ y hy = ‖S.normalProjection (y - ξ)‖ ^ 2 / ‖y - ξ‖ ^ 2 := by
  rw [normalizedRadialNormalSq, Grassmannian.normalProjection, map_smul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  have h : ‖y - ξ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)
  field_simp [h]

end Grassmannian

omit [MeasurableSpace E] [BorelSpace E] in
theorem tangentialDivergence_radialVectorField_normal (ξ y : E)
    (S : Grassmannian n E) (hy : y ≠ ξ) {γ : ℝ → ℝ} {γ' : ℝ}
    (hγ : HasDerivAt γ γ' ‖y - ξ‖) :
    tangentialDivergence (radialVectorField ξ γ) y S =
      n * γ ‖y - ξ‖ + ‖y - ξ‖ * γ' * (1 - S.normalizedRadialNormalSq ξ y hy) := by
  rw [tangentialDivergence_radialVectorField ξ y S hy hγ, S.norm_project_radial_sq ξ y hy]
  field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)]

omit [MeasurableSpace E] [BorelSpace E] in
theorem tangentialDivergence_smul (h : E → ℝ) (X : E → E)
    (y : E) (S : Grassmannian n E)
    (hh : DifferentiableAt ℝ h y) (hX : DifferentiableAt ℝ X y) :
    tangentialDivergence (fun z ↦ h z • X z) y S =
      h y * tangentialDivergence X y S + (fderiv ℝ h y) (S.starProjection (X y)) := by
  change tangentialDivergence (h • X) y S = _
  rw [tangentialDivergence_eq_trace, tangentialDivergence_eq_trace, fderiv_smul hh hX]
  change LinearMap.trace ℝ E
    (((h y • (fderiv ℝ X y).toLinearMap) +
      (fderiv ℝ h y).toLinearMap.smulRight (X y)).comp S.starProjection.toLinearMap) = _
  rw [LinearMap.add_comp, LinearMap.smul_comp, map_add, map_smul]
  have heq : ((fderiv ℝ h y).toLinearMap.smulRight (X y)).comp
      S.starProjection.toLinearMap =
      ((fderiv ℝ h y).toLinearMap.comp S.starProjection.toLinearMap).smulRight (X y) := by
    rfl
  rw [heq, LinearMap.trace_smulRight]
  rfl

end Varifold

end

end DifferentialGeometry.Analysis.GeometricMeasure
