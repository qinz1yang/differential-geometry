module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiff_smul_comp_inv_smul {Φ : ℝ → F} {n : WithTop ℕ∞}
    (hΦ : ContDiff ℝ n Φ) (ρ : ℝ) :
    ContDiff ℝ n (fun u : ℝ => ρ • Φ (ρ⁻¹ • u)) :=
  (hΦ.comp (contDiff_const_smul ρ⁻¹)).const_smul ρ

theorem fderiv_smul_comp_inv_smul {Φ : ℝ → F} {ρ a : ℝ} (hρ : ρ ≠ 0)
    (hΦ : DifferentiableAt ℝ Φ a) :
    fderiv ℝ (fun u : ℝ => ρ • Φ (ρ⁻¹ • u)) (ρ * a) = fderiv ℝ Φ a := by
  have ha : ρ⁻¹ • (ρ * a) = a := by
    rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hρ, one_mul]
  have hin : HasFDerivAt (fun u : ℝ => ρ⁻¹ • u) (ρ⁻¹ • ContinuousLinearMap.id ℝ ℝ) (ρ * a) :=
    (hasFDerivAt_id (ρ * a)).const_smul ρ⁻¹
  have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ a) (ρ⁻¹ • (ρ * a)) := by
    rw [ha]
    exact hΦ.hasFDerivAt
  have hcomp := (hΦ'.comp (ρ * a) hin).const_smul ρ
  refine (HasFDerivAt.fderiv (f := fun u : ℝ => ρ • Φ (ρ⁻¹ • u)) hcomp).trans ?_
  ext
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_id', id_eq, map_smul, smul_smul, mul_inv_cancel₀ hρ, one_smul]

theorem norm_iteratedFDeriv_smul_comp_inv_smul {Φ : ℝ → F} {ρ : ℝ} (hρ : 0 < ρ)
    (hΦ : ContDiff ℝ 2 Φ) (u : ℝ) :
    ‖iteratedFDeriv ℝ 2 (fun u : ℝ => ρ • Φ (ρ⁻¹ • u)) u‖ =
      ρ⁻¹ * ‖iteratedFDeriv ℝ 2 Φ (ρ⁻¹ • u)‖ := by
  have hin : ContDiff ℝ 2 (fun u : ℝ => Φ (ρ⁻¹ • u)) := hΦ.comp (contDiff_const_smul ρ⁻¹)
  rw [iteratedFDeriv_const_smul_apply' hin.contDiffAt, iteratedFDeriv_comp_const_smul ρ⁻¹ hΦ]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hρ, abs_pow, abs_inv]
  field_simp

end DifferentialGeometry.Analysis
