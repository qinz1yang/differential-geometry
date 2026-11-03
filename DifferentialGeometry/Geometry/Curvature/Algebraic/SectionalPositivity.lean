module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Curvature.Algebraic.Form

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped InnerProductSpace

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : E → E → E → E → ℝ}

private theorem smul_two (hA : IsAlgCurvForm A) (c : ℝ) (u v w z : E) :
    A u (c • v) w z = c * A u v w z := by
  rw [hA.anti_first u, hA.smul_left, hA.anti_first v]
  ring

private theorem smul_three (hA : IsAlgCurvForm A) (c : ℝ) (u v w z : E) :
    A u v (c • w) z = c * A u v w z := by
  rw [hA.pair_swap u v, hA.smul_left, hA.pair_swap w z]

private theorem smul_four (hA : IsAlgCurvForm A) (c : ℝ) (u v w z : E) :
    A u v w (c • z) = c * A u v w z := by
  rw [hA.anti_last u v, smul_three hA, hA.anti_last u v z]
  ring

private theorem sectional_sub_smul (hA : IsAlgCurvForm A) (u v : E) (c : ℝ) :
    A u (v - c • u) (v - c • u) u = A u v v u := by
  have hz₁ (w z : E) : A u u w z = 0 := by
    have h := hA.anti_first u u w z
    linarith
  have hz₂ (w z : E) : A w z u u = 0 := by
    have h := hA.anti_last w z u u
    linarith
  simp only [sub_eq_add_neg, ← neg_smul, hA.add_two, hA.add_three,
    smul_two hA, smul_three hA, hz₁, hz₂, mul_zero, add_zero]

theorem sectionalCurvature_pos_of_pos_on_orthonormal
    (A : E → E → E → E → ℝ) (hA : IsAlgCurvForm A)
    (h : ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫_ℝ = 0 → 0 < A u v v u)
    {u v : E} (hplane : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2) :
    0 < A u v v u := by
  have hu : u ≠ 0 := by
    intro hu
    simp [hu] at hplane
  let c : ℝ := ⟪u, v⟫_ℝ / ‖u‖ ^ 2
  let w : E := v - c • u
  have horth : ⟪u, w⟫_ℝ = 0 := by
    dsimp [w, c]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    ring
  have hw : w ≠ 0 := by
    intro hw
    have hv : v = c • u := sub_eq_zero.mp hw
    have he : ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 = 0 := by
      rw [hv, norm_smul, real_inner_smul_right, real_inner_self_eq_norm_sq,
        Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [he] at hplane
    exact (lt_irrefl 0) hplane
  have hnorth : ⟪NormedSpace.normalize u, NormedSpace.normalize w⟫_ℝ = 0 := by
    simp only [NormedSpace.normalize, real_inner_smul_left, real_inner_smul_right, horth, mul_zero]
  have hp := h (NormedSpace.normalize u) (NormedSpace.normalize w)
    (NormedSpace.norm_normalize hu) (NormedSpace.norm_normalize hw) hnorth
  have he : A u w w u = ‖u‖ ^ 2 * ‖w‖ ^ 2 *
      A (NormedSpace.normalize u) (NormedSpace.normalize w)
        (NormedSpace.normalize w) (NormedSpace.normalize u) := by
    calc
      A u w w u = A (‖u‖ • NormedSpace.normalize u) (‖w‖ • NormedSpace.normalize w)
          (‖w‖ • NormedSpace.normalize w) (‖u‖ • NormedSpace.normalize u) := by
        rw [NormedSpace.norm_smul_normalize, NormedSpace.norm_smul_normalize]
      _ = _ := by rw [hA.smul_left, smul_two hA, smul_three hA, smul_four hA]; ring
  have hscaled : 0 < A u w w u := by
    rw [he]
    exact mul_pos (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hu))
      (sq_pos_of_pos (norm_pos_iff.mpr hw))) hp
  exact (sectional_sub_smul hA u v c) ▸ hscaled

end DifferentialGeometry.Geometry.Curvature
