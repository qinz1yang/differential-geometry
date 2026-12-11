module

public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

noncomputable section

open Set Function
open scoped InnerProductSpace

namespace DifferentialGeometry.Analysis.InnerProductSpace.Orthogonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def symmetricOrthogonalSum (A : E ≃ₗᵢ[ℝ] E) : E →ₗ[ℝ] E :=
  A.toLinearEquiv.toLinearMap + A.symm.toLinearEquiv.toLinearMap

private theorem symmetricOrthogonalSum_symmetric (A : E ≃ₗᵢ[ℝ] E) :
    (symmetricOrthogonalSum A).IsSymmetric := by
  intro x y
  change inner ℝ (A x + A.symm x) y = inner ℝ x (A y + A.symm y)
  rw [inner_add_left, inner_add_right, A.inner_map_eq_flip, A.symm.inner_map_eq_flip]
  simp only [LinearIsometryEquiv.symm_symm]
  ring

theorem exists_unit_orthogonal_recurrence [FiniteDimensional ℝ E] [Nontrivial E]
    (A : E ≃ₗᵢ[ℝ] E) : ∃ v : E, ∃ c : ℝ,
    ‖v‖ = 1 ∧ A (A v) = (2 * c) • A v - v := by
  let h := symmetricOrthogonalSum_symmetric A
  let b := h.eigenvectorBasis rfl
  let i : Fin (Module.finrank ℝ E) := ⟨0, Module.finrank_pos⟩
  let μ := h.eigenvalues rfl i
  refine ⟨b i, μ / 2, b.norm_eq_one i, ?_⟩
  have hv : A (b i) + A.symm (b i) = μ • b i := h.apply_eigenvectorBasis rfl i
  have ha := congrArg A hv
  rw [map_add, A.apply_symm_apply, map_smul] at ha
  rw [show 2 * (μ / 2) = μ by ring]
  exact eq_sub_of_add_eq ha

end DifferentialGeometry.Analysis.InnerProductSpace.Orthogonal

namespace LinearIsometryEquiv


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exists_rotation_plane [FiniteDimensional ℝ E] [Nontrivial E]
    (A : E ≃ₗᵢ[ℝ] E) (hfix : ∀ x, A x = x → x = 0)
    (hfix2 : ∀ x, A (A x) = x → x = 0) : ∃ v w : E,
    Orthonormal ℝ ![v, w] ∧ ∃ c s : ℝ, 0 < s ∧ c ^ 2 + s ^ 2 = 1 ∧
      A v = c • v + s • w ∧ A w = (-s) • v + c • w := by
  obtain ⟨v, c, hv, hrec⟩ := DifferentialGeometry.Analysis.InnerProductSpace.Orthogonal.exists_unit_orthogonal_recurrence A
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have hp : A v ≠ v := by
    intro h
    exact hv0 (hfix v h)
  have hm : A v ≠ -v := by
    intro h
    apply hv0
    apply hfix2 v
    rw [h, map_neg, h, neg_neg]
  have hi : inner ℝ (A v) v = c := by
    have ha := congrArg A.symm hrec
    rw [A.symm_apply_apply, map_sub, map_smul, A.symm_apply_apply] at ha
    have hh := congrArg (fun x => inner ℝ x v) ha
    rw [inner_sub_left, inner_smul_left, A.symm.inner_map_eq_flip,
      LinearIsometryEquiv.symm_symm, real_inner_comm v, real_inner_self_eq_norm_sq, hv] at hh
    norm_num at hh
    nlinarith [real_inner_comm (A v) v]
  have hi' : inner ℝ v (A v) = c := (real_inner_comm (A v) v).trans hi
  have hn : ‖A v‖ = 1 := (A.norm_map v).trans hv
  have : c < 1 := by
    have hs := norm_sub_sq_real (A v) v
    have hp0 : 0 < ‖A v - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
    rw [hn, hv, hi] at hs
    nlinarith [sq_pos_of_pos hp0]
  have : -1 < c := by
    have hs := norm_add_sq_real (A v) v
    have hm0 : A v + v ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
    have hp0 : 0 < ‖A v + v‖ := norm_pos_iff.mpr hm0
    rw [hn, hv, hi] at hs
    nlinarith [sq_pos_of_pos hp0]
  have hc : 0 < 1 - c ^ 2 := by nlinarith
  let s := Real.sqrt (1 - c ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr hc
  have hss : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt hc.le
  let w := s⁻¹ • (A v - c • v)
  have hvw : inner ℝ v w = 0 := by
    dsimp [w]
    rw [inner_smul_right, inner_sub_right, inner_smul_right,
      hi', real_inner_self_eq_norm_sq, hv]
    ring
  have hw : ‖w‖ = 1 := by
    have hnorm := norm_sub_sq_real (A v) (c • v)
    rw [hn, norm_smul, hv, Real.norm_eq_abs, inner_smul_right, hi] at hnorm
    have : ‖A v - c • v‖ ^ 2 = s ^ 2 := by
      nlinarith [sq_abs c]
    have hroot : ‖A v - c • v‖ = s := by
      nlinarith [norm_nonneg (A v - c • v)]
    dsimp [w]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), hroot,
      inv_mul_cancel₀ hs.ne']
  have hav : A v = c • v + s • w := by
    dsimp [w]
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    module
  have haw : A w = (-s) • v + c • w := by
    have hh : s • A w = c • A v - v := by
      dsimp [w]
      rw [map_smul, map_sub, map_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, hrec]
      module
    apply (smul_right_injective (M := E) hs.ne')
    change s • A w = s • ((-s) • v + c • w)
    rw [hh, hav]
    have hcoef : c * c - 1 = -(s * s) := by nlinarith [hss]
    calc
      c • (c • v + s • w) - v = (c * c - 1) • v + (c * s) • w := by module
      _ = s • ((-s) • v + c • w) := by rw [hcoef]; module
  refine ⟨v, w, ?_, c, s, hs, by nlinarith [hss], hav, haw⟩
  simp [orthonormal_vecCons_iff, hv, hw, hvw]

end LinearIsometryEquiv
