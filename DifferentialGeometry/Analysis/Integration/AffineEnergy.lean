module

public import DifferentialGeometry.Analysis.Integration.Measure.Affine
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integral_sq_mul_comp_add_smul (f : E → ℝ) (b : E) {a : ℝ} (ha : a ≠ 0) (s : Set E) :
    (∫ x in (fun y => b + a • y) ⁻¹' s, a ^ 2 * f (b + a • x)) =
      |a| ^ (2 - (Module.finrank ℝ E : ℝ)) * ∫ x in s, f x := by
  let e : E ≃ᵐ E := (MeasurableEquiv.smul₀ a ha).trans (MeasurableEquiv.addLeft b)
  have hmap : (volume.restrict (e ⁻¹' s)).map e =
      ENNReal.ofReal |(a ^ Module.finrank ℝ E)⁻¹| • volume.restrict s := by
    have he : (e : E → E) = fun x => b + a • x := rfl
    rw [he]
    exact Measure.map_add_smul_restrict_addHaar volume b ha s
  change (∫ x in e ⁻¹' s, a ^ 2 * f (e x)) =
    |a| ^ (2 - (Module.finrank ℝ E : ℝ)) * ∫ x in s, f x
  rw [integral_const_mul, ← integral_map_equiv e, hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  have hpow : |a| ^ (2 - (Module.finrank ℝ E : ℝ)) =
      a ^ 2 * |(a ^ Module.finrank ℝ E)⁻¹| := by
    rw [Real.rpow_sub (abs_pos.mpr ha), Real.rpow_two, Real.rpow_natCast,
      abs_inv, abs_pow, sq_abs, div_eq_mul_inv]
  rw [hpow]
  ring

variable {F : Type*} [AddCommMonoid F] [Module ℝ F]

theorem integral_dirichletEnergy_comp_add_smul
    (A : E → F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (G : E → F) (b : E) {a : ℝ} (ha : a ≠ 0) (s : Set E) :
    (∫ x in (fun y => b + a • y) ⁻¹' s,
      A (b + a • x) (a • G (b + a • x)) (a • G (b + a • x))) =
      |a| ^ (2 - (Module.finrank ℝ E : ℝ)) * ∫ x in s, A x (G x) (G x) := by
  have h := integral_sq_mul_comp_add_smul (fun x => A x (G x) (G x)) b ha s
  rw [← h]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

end DifferentialGeometry.Analysis

end
