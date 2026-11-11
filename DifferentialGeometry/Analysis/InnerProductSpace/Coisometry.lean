module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

protected theorem norm_le_one_of_comp_adjoint (A : V →L[ℝ] W)
    (hA : A.comp A.adjoint = ContinuousLinearMap.id ℝ W) : ‖A‖ ≤ 1 := by
  have hs := ContinuousLinearMap.norm_adjoint_comp_self A.adjoint
  rw [ContinuousLinearMap.adjoint_adjoint, hA, LinearIsometryEquiv.norm_map] at hs
  have hb : ‖A‖ * ‖A‖ ≤ 1 := by rw [← hs]; exact ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg A]

end ContinuousLinearMap
