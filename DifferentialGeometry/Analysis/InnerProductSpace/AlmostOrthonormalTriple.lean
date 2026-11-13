module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import DifferentialGeometry.Analysis.InnerProductSpace.AlmostOrthonormal

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace DifferentialGeometry.Analysis.InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem norm_sq_combo_bounds (u : Fin 3 → F) (hu : ∀ j, ‖u j‖ = 1) {η : ℝ}
    (hoff : ∀ j k, j ≠ k → |(⟪u j, u k⟫_ℝ)| ≤ η) (β : Fin 3 → ℝ) :
    (1 - 2 * η) * ∑ j, β j ^ 2 ≤ ‖∑ j, β j • u j‖ ^ 2 ∧
      ‖∑ j, β j • u j‖ ^ 2 ≤ (1 + 2 * η) * ∑ j, β j ^ 2 := by
  have h := (DifferentialGeometry.Analysis.norm_sq_sum_smul_bounds_of_abs_inner_le
    (n := 3) (by norm_num) u hu hoff).1 β
  norm_num at h ⊢
  exact h

theorem sum_inner_sq_le (u : Fin 3 → F) (hu : ∀ j, ‖u j‖ = 1) {η : ℝ}
    (hoff : ∀ j k, j ≠ k → |(⟪u j, u k⟫_ℝ)| ≤ η) (v : F) :
    ∑ j, ⟪u j, v⟫_ℝ ^ 2 ≤ (1 + 2 * η) * ‖v‖ ^ 2 := by
  have h := (DifferentialGeometry.Analysis.norm_sq_sum_smul_bounds_of_abs_inner_le
    (n := 3) (by norm_num) u hu hoff).2 v
  norm_num at h ⊢
  exact h

variable [FiniteDimensional ℝ F]

theorem exists_combo_eq (u : Fin 3 → F) (hu : ∀ j, ‖u j‖ = 1) {η : ℝ}
    (hη : η < 1 / 2) (hoff : ∀ j k, j ≠ k → |(⟪u j, u k⟫_ℝ)| ≤ η)
    (hdim : Module.finrank ℝ F = 3) (v : F) : ∃ β : Fin 3 → ℝ, ∑ j, β j • u j = v := by
  have hη' : ((3 : ℝ) - 1) * η < 1 := by nlinarith
  exact (DifferentialGeometry.Analysis.norm_sq_sum_smul_le_of_abs_inner_le (n := 3)
    (by norm_num) hdim u hu hη' hoff).2.2.2.1 v

theorem le_sum_inner_sq (u : Fin 3 → F) (hu : ∀ j, ‖u j‖ = 1) {η : ℝ}
    (hη : η < 1 / 2) (hoff : ∀ j k, j ≠ k → |(⟪u j, u k⟫_ℝ)| ≤ η)
    (hdim : Module.finrank ℝ F = 3) (v : F) :
    (1 - 2 * η) * ‖v‖ ^ 2 ≤ ∑ j, ⟪u j, v⟫_ℝ ^ 2 := by
  have hη' : ((3 : ℝ) - 1) * η < 1 := by nlinarith
  have h := (DifferentialGeometry.Analysis.norm_sq_sum_smul_le_of_abs_inner_le
    (n := 3) (by norm_num) hdim u hu hη' hoff).2.2.1 v
  norm_num at h ⊢
  exact h

theorem exists_inner_eq (u : Fin 3 → F) (hu : ∀ j, ‖u j‖ = 1) {η : ℝ}
    (hη : η < 1 / 2) (hoff : ∀ j k, j ≠ k → |(⟪u j, u k⟫_ℝ)| ≤ η)
    (hdim : Module.finrank ℝ F = 3) (R : Fin 3 → ℝ) :
    ∃ v : F, (∀ j, ⟪u j, v⟫_ℝ = R j) ∧ (1 - 2 * η) * ‖v‖ ^ 2 ≤ ∑ j, R j ^ 2 := by
  have hη' : ((3 : ℝ) - 1) * η < 1 := by nlinarith
  have h := (DifferentialGeometry.Analysis.norm_sq_sum_smul_le_of_abs_inner_le
    (n := 3) (by norm_num) hdim u hu hη' hoff).2.2.2.2 R
  norm_num at h ⊢
  exact h

end DifferentialGeometry.Analysis.InnerProductSpace
