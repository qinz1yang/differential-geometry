module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.GroupTheory.Archimedean
public import DifferentialGeometry.Analysis.InnerProductSpace.CylinderDeckAlgebra

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.SphericalProduct


local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1

theorem exists_fixed_of_det_eq_one (A : E3 ≃ₗᵢ[ℝ] E3)
    (hA : LinearMap.det (A.toLinearEquiv : E3 →ₗ[ℝ] E3) = 1) :
    ∃ y : S2, A (y : E3) = (y : E3) := by
  set f : E3 →ₗ[ℝ] E3 := (A.toLinearEquiv : E3 →ₗ[ℝ] E3) with hf
  set g : E3 →ₗ[ℝ] E3 := (A.symm.toLinearEquiv : E3 →ₗ[ℝ] E3) with hg
  have hfg : f ∘ₗ g = LinearMap.id := by
    ext v
    simp [f, g]
  have hcomp : f ∘ₗ (LinearMap.id - g) = f - LinearMap.id := by
    rw [LinearMap.comp_sub, hfg, LinearMap.comp_id]
  have hadjg : LinearMap.adjoint g = f := by
    rw [hg, LinearIsometryEquiv.adjoint_toLinearMap_eq_symm, LinearIsometryEquiv.symm_symm]
  have hadj : LinearMap.adjoint (LinearMap.id - g) = (-1 : ℝ) • (f - LinearMap.id) := by
    rw [map_sub, LinearMap.adjoint_id, hadjg, neg_one_smul, neg_sub]
  have h1 : LinearMap.det (f - LinearMap.id) = LinearMap.det (LinearMap.id - g) := by
    rw [← hcomp, LinearMap.det_comp, hA, one_mul]
  have hdet_adjoint (F : E3 →ₗ[ℝ] E3) :
      LinearMap.det (LinearMap.adjoint F) = LinearMap.det F := by
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis F,
      LinearMap.toMatrix_adjoint b b F, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.det_transpose]
  have h2 : LinearMap.det (LinearMap.id - g) = -LinearMap.det (f - LinearMap.id) := by
    rw [← hdet_adjoint, hadj, LinearMap.det_smul, finrank_euclideanSpace_fin]
    norm_num
  have h0 : LinearMap.det (f - LinearMap.id) = 0 := by linarith
  obtain ⟨v, hvker, hv⟩ :=
    (LinearMap.ker (f - LinearMap.id)).ne_bot_iff.mp (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h0)
  have hAv : A v = v := by
    have h := LinearMap.mem_ker.mp hvker
    simp only [LinearMap.sub_apply, LinearMap.id_apply, f] at h
    exact sub_eq_zero.mp h
  have hnorm : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := norm_smul_inv_norm hv
  refine ⟨⟨(‖v‖⁻¹ : ℝ) • v, by simpa only [Metric.mem_sphere, dist_zero_right] using hnorm⟩, ?_⟩
  change A ((‖v‖⁻¹ : ℝ) • v) = (‖v‖⁻¹ : ℝ) • v
  rw [map_smul, hAv]

section Classification

end Classification

end DifferentialGeometry.Geometry.SphericalProduct
