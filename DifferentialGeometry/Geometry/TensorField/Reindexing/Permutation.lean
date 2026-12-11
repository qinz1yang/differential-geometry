module

public import DifferentialGeometry.Geometry.TensorField.Defs

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.TensorField.Tensor0SSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

noncomputable def reindexContinuousLinearMap (d : ℕ) (σ : Equiv.Perm (Fin d)) (x : M) :
    TensorField.Tensor0SSpace d I x →L[𝕜] TensorField.Tensor0SSpace d I x :=
  (TensorField.tensor0SSpaceContinuousLinearEquiv (I := I) d x).symm.toContinuousLinearMap.comp
    (((ContinuousMultilinearMap.domDomCongrₗᵢ 𝕜 E 𝕜
          σ).toContinuousLinearEquiv.toContinuousLinearMap).comp
      (TensorField.tensor0SSpaceContinuousLinearEquiv (I := I) d x).toContinuousLinearMap)

theorem reindexContinuousLinearMap_apply (d : ℕ) (σ : Equiv.Perm (Fin d)) (x : M)
    (D : TensorField.Tensor0SSpace d I x) :
    reindexContinuousLinearMap (I := I) d σ x D =
      TensorField.Tensor0SSpace.ofModel (𝕜 := 𝕜) (I := I) (x := x)
        (ContinuousMultilinearMap.domDomCongr σ
          (TensorField.Tensor0SSpace.toModel D)) := by
  rw [reindexContinuousLinearMap]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rfl

end DifferentialGeometry.Geometry.TensorField.Tensor0SSpace
