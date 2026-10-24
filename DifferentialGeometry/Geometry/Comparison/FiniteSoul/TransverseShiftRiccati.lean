import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed
import DifferentialGeometry.Analysis.ODE.MatrixJacobiComparison

set_option autoImplicit false

noncomputable section

open Set
open scoped InnerProductSpace

namespace DifferentialGeometry.Geometry.FiniteSoul

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
theorem norm_sub_one_le_of_jacobi_operator {Y Y' R : ℝ → F →L[ℝ] F} {Λ ρ : ℝ} (hρ : 0 ≤ ρ)
    (hΛ : 0 ≤ Λ) (hΛρ : Λ * ρ ^ 2 ≤ 1 / 4)
    (hY : ∀ t ∈ Icc 0 ρ, HasDerivWithinAt Y (Y' t) (Icc 0 ρ) t)
    (hY' : ∀ t ∈ Icc 0 ρ, HasDerivWithinAt Y' (-((R t).comp (Y t))) (Icc 0 ρ) t)
    (hY0 : Y 0 = 1) (hY'0 : Y' 0 = 0) (hRbd : ∀ t ∈ Icc 0 ρ, ‖R t‖ ≤ Λ) :
    ∀ t ∈ Icc 0 ρ, ‖Y t - 1‖ ≤ 1 / 3 :=
  DifferentialGeometry.Analysis.norm_sub_one_le_of_matrix_jacobi_equation
    hρ hΛ hΛρ hY hY' hY0 hY'0 hRbd

omit [FiniteDimensional ℝ F] in
theorem hasDerivWithinAt_clm_apply_const {Y : ℝ → F →L[ℝ] F} {Y₁ : F →L[ℝ] F} {s : Set ℝ} {t : ℝ}
    (hY : HasDerivWithinAt Y Y₁ s t) (a : F) :
    HasDerivWithinAt (fun τ => Y τ a) (Y₁ a) s t :=
  (ContinuousLinearMap.apply ℝ F a).hasFDerivAt.comp_hasDerivWithinAt t hY

theorem inner_deriv_apply_eq_of_jacobi_operator {Y Y' R : ℝ → F →L[ℝ] F} {ρ : ℝ}
    (hY : ∀ t ∈ Icc 0 ρ, HasDerivWithinAt Y (Y' t) (Icc 0 ρ) t)
    (hY' : ∀ t ∈ Icc 0 ρ, HasDerivWithinAt Y' (-((R t).comp (Y t))) (Icc 0 ρ) t)
    (hY'0 : Y' 0 = 0) (hRsa : ∀ t ∈ Icc 0 ρ, IsSelfAdjoint (R t)) (a b : F) :
    ∀ t ∈ Icc 0 ρ, ⟪Y' t a, Y t b⟫_ℝ = ⟪Y t a, Y' t b⟫_ℝ :=
  DifferentialGeometry.Analysis.inner_deriv_apply_eq_of_matrix_jacobi_equation
    hY hY' hY'0 hRsa a b

theorem inner_riccati_apply_self_nonpos {Y Y' R : ℝ → F →L[ℝ] F} {ρ : ℝ}
    (hY : ∀ t ∈ Icc 0 ρ, HasDerivWithinAt Y (Y' t) (Icc 0 ρ) t)
    (hY' : ∀ t ∈ Icc 0 ρ, HasDerivWithinAt Y' (-((R t).comp (Y t))) (Icc 0 ρ) t)
    (hY'0 : Y' 0 = 0) (hRsa : ∀ t ∈ Icc 0 ρ, IsSelfAdjoint (R t))
    (hRpos : ∀ t ∈ Icc 0 ρ, ∀ a : F, 0 ≤ ⟪R t a, a⟫_ℝ) (hunit : ∀ t ∈ Icc 0 ρ, IsUnit (Y t)) :
    ∀ t ∈ Icc 0 ρ, ∀ v : F, ⟪(Y' t * Ring.inverse (Y t)) v, v⟫_ℝ ≤ 0 :=
  DifferentialGeometry.Analysis.inner_riccati_apply_self_nonpos
    hY hY' hY'0 hRsa hRpos hunit

theorem norm_apply_le_of_jacobi_operator {Y Y' R : ℝ → F →L[ℝ] F} {Λ ρ : ℝ} (hρ : 0 < ρ)
    (hΛ : 0 ≤ Λ) (hΛρ : Λ * ρ ^ 2 ≤ 1 / 4)
    (hY : ∀ t ∈ Icc 0 ρ, HasDerivWithinAt Y (Y' t) (Icc 0 ρ) t)
    (hY' : ∀ t ∈ Icc 0 ρ, HasDerivWithinAt Y' (-((R t).comp (Y t))) (Icc 0 ρ) t)
    (hY0 : Y 0 = 1) (hY'0 : Y' 0 = 0)
    (hRsa : ∀ t ∈ Icc 0 ρ, IsSelfAdjoint (R t)) (hRpos : ∀ t ∈ Icc 0 ρ, ∀ a : F, 0 ≤ ⟪R t a, a⟫_ℝ)
    (hRbd : ∀ t ∈ Icc 0 ρ, ‖R t‖ ≤ Λ) :
    ∀ t ∈ Icc 0 ρ, IsUnit (Y t) ∧ ∀ a : F, ‖Y t a‖ ≤ ‖a‖ :=
  DifferentialGeometry.Analysis.norm_apply_le_of_matrix_jacobi_equation
    hρ hΛ hΛρ hY hY' hY0 hY'0 hRsa hRpos hRbd

end DifferentialGeometry.Geometry.FiniteSoul
