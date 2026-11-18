module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.OfNorm

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

open scoped InnerProductSpace RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem inner_le_norm_sub_smul_of_inner_eq_zero_and_norm_eq_one
    (W T ν : V) (a : ℝ) (hνT : ⟪ν, T⟫_ℝ = 0) (hν : ‖ν‖ = 1) :
    ⟪W, ν⟫_ℝ ≤ ‖W - a • T‖ := by
  have hsub : ⟪W - a • T, ν⟫_ℝ = ⟪W, ν⟫_ℝ := by
    rw [inner_sub_left, inner_smul_left, real_inner_comm ν T, hνT, mul_zero, sub_zero]
  calc
    ⟪W, ν⟫_ℝ = ⟪W - a • T, ν⟫_ℝ := hsub.symm
    _ ≤ ‖W - a • T‖ * ‖ν‖ := real_inner_le_norm _ _
    _ = ‖W - a • T‖ := by rw [hν, mul_one]

theorem single_sub_smul (t u v ℓ : ℝ) :
    EuclideanSpace.single (0 : Fin 1) t -
        ℓ⁻¹ • (EuclideanSpace.single (0 : Fin 1) u - EuclideanSpace.single (0 : Fin 1) v) =
      EuclideanSpace.single (0 : Fin 1) (t - (u - v) / ℓ) := by
  ext i
  fin_cases i
  simp [div_eq_inv_mul]

theorem innerProductSpaceable_iff_nonempty_innerProductSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    InnerProductSpaceable E ↔ Nonempty (InnerProductSpace ℝ E) :=
  ⟨fun _ => nonempty_innerProductSpace ℝ E,
    fun ⟨inst⟩ => inst.toInnerProductSpaceable⟩

theorem not_innerProductSpaceable_prod : ¬ InnerProductSpaceable (ℝ × ℝ) := by
  intro h
  have hp := h.parallelogram_identity ((1, 0) : ℝ × ℝ) ((0, 1) : ℝ × ℝ)
  norm_num [Prod.norm_def] at hp

end DifferentialGeometry.Analysis
