module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Submodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem starProjection_ker_orthogonal_eq_zero_iff [FiniteDimensional ℝ H] {v : H →L[ℝ] ℝ} {w : H} :
    (LinearMap.ker (v : H →ₗ[ℝ] ℝ))ᗮ.starProjection w = 0 ↔ v w = 0 := by
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal,
    LinearMap.mem_ker]
  rfl

theorem norm_le_norm_add_orthogonal (L : Submodule ℝ H) {t n : H} (ht : t ∈ L)
    (hn : n ∈ Lᗮ) : ‖t‖ ≤ ‖t + n‖ := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_real (Submodule.inner_right_of_mem_orthogonal ht hn)
  have h0 : ‖t‖ * ‖t‖ ≤ ‖t + n‖ * ‖t + n‖ := by nlinarith [mul_self_nonneg ‖n‖]
  exact (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).mpr h0

theorem norm_sub_self_le_of_affine [FiniteDimensional ℝ H] (W : Submodule ℝ H) {Pz x z : H} {B : ℝ}
    (h : ‖Pz - (x + W.starProjection (z - x))‖ ≤ B) : ‖Pz - z‖ ≤ B + ‖z - x‖ := by
  have hperp : ‖(x + W.starProjection (z - x)) - z‖ ≤ ‖z - x‖ := by
    have heq : (x + W.starProjection (z - x)) - z = -(Wᗮ.starProjection (z - x)) := by
      rw [Submodule.starProjection_orthogonal_val]
      abel
    rw [heq, norm_neg]
    exact Wᗮ.norm_starProjection_apply_le _
  calc ‖Pz - z‖ = ‖(Pz - (x + W.starProjection (z - x))) +
        ((x + W.starProjection (z - x)) - z)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖Pz - (x + W.starProjection (z - x))‖ + ‖(x + W.starProjection (z - x)) - z‖ :=
        norm_add_le _ _
    _ ≤ B + ‖z - x‖ := add_le_add h hperp

end Submodule
