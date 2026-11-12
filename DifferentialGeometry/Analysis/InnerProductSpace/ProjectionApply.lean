module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

theorem apply_starProjection_eq_self {H F : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : Submodule ℝ H) [Q.HasOrthogonalProjection] (J : H →L[ℝ] F)
    (hJ : ∀ v ∈ Qᗮ, J v = 0) (v : H) : J (Q.starProjection v) = J v := by
  have horth : v - Q.starProjection v ∈ Qᗮ := Q.sub_starProjection_mem_orthogonal v
  have hzero : J (v - Q.starProjection v) = 0 := hJ _ horth
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero.symm

end ContinuousLinearMap
