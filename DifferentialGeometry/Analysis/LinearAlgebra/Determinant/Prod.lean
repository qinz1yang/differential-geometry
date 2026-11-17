module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LinearMap

theorem det_prod_smul (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (a c : ℝ) :
    LinearMap.det (((a • ((A.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ]
          EuclideanSpace ℝ (Fin 2)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ))).prod
        (c • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) :
          (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ)) :
          (EuclideanSpace ℝ (Fin 2) × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ)) =
      a ^ 2 * LinearMap.det A.toLinearMap * c := by
  have h : (((a • ((A.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ]
          EuclideanSpace ℝ (Fin 2)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ))).prod
        (c • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) :
          (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ)) :
          (EuclideanSpace ℝ (Fin 2) × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ)) =
      LinearMap.prodMap (a • A.toLinearMap) (c • LinearMap.id) := by
    apply LinearMap.ext
    intro v
    rfl
  rw [h, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul, LinearMap.det_id,
    finrank_euclideanSpace_fin, Module.finrank_self]
  ring

end LinearMap
