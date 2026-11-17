module

public import DifferentialGeometry.Geometry.Euclidean.EuclideanTriangleGroup

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Euclidean.EuclidShape

variable (σ : EuclidShape)

theorem vertexOne_ne_zero : σ.vertexOne ≠ 0 := by
  intro h
  have := congrArg norm h
  rw [σ.norm_vertexOne, norm_zero] at this
  exact σ.sin_θ₂_pos.ne' this

theorem vertexTwo_ne_zero : σ.vertexTwo ≠ 0 := by
  intro h
  have := congrArg norm h
  rw [σ.norm_vertexTwo, norm_zero] at this
  exact σ.sin_θ₁_pos.ne' this

end DifferentialGeometry.Geometry.Euclidean.EuclidShape
