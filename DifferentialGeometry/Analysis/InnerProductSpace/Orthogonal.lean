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

theorem normal_error_of_unit {T : Type*} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T] (W : Submodule ℝ H)
    [W.HasOrthogonalProjection] (D : T →L[ℝ] H) (B : T →L[ℝ] T →L[ℝ] ℝ)
    (hB : ∀ v, v ≠ 0 → 0 < B v v) {c : ℝ} (hc : 0 < c) {eg : ℝ}
    (h : ∀ w, c ^ 2 * B w w = 1 → ‖c • D w - W.starProjection (c • D w)‖ < eg) (v : T) :
    ‖(ContinuousLinearMap.id ℝ H - W.starProjection) (D v)‖ ≤ eg * Real.sqrt (B v v) := by
  by_cases hv : v = 0
  · subst hv
    simp
  have hBv := hB v hv
  have hs : 0 < Real.sqrt (B v v) := Real.sqrt_pos.mpr hBv
  have hss : Real.sqrt (B v v) ^ 2 = B v v := Real.sq_sqrt hBv.le
  set s := Real.sqrt (B v v) with hsdef
  have hw : c ^ 2 * B ((c * s)⁻¹ • v) ((c * s)⁻¹ • v) = 1 := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← hss]
    field_simp
  have hlt := h _ hw
  have heq : c • D ((c * s)⁻¹ • v) - W.starProjection (c • D ((c * s)⁻¹ • v)) =
      s⁻¹ • (ContinuousLinearMap.id ℝ H - W.starProjection) (D v) := by
    have hcs : c * (c * s)⁻¹ = s⁻¹ := by field_simp
    rw [map_smul, smul_smul, hcs, map_smul, sub_apply, ContinuousLinearMap.id_apply, smul_sub]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)] at hlt
  have h2 : ‖(ContinuousLinearMap.id ℝ H - W.starProjection) (D v)‖ < eg * s := by
    rw [inv_mul_lt_iff₀ hs] at hlt
    linarith
  exact h2.le

end Submodule
