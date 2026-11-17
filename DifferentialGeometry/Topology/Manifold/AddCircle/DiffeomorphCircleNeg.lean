module

public import DifferentialGeometry.Topology.Manifold.AddCircle.CircleDiffeomorphism

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold

namespace AddCircle

theorem diffeomorphCircle_neg (w : AddCircle (1 : ℝ)) :
    diffeomorphCircle (-w) = (diffeomorphCircle w)⁻¹ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective w
  rw [← QuotientAddGroup.mk_neg]
  change diffeomorphCircle ((-x : ℝ) : AddCircle (1 : ℝ)) =
    (diffeomorphCircle (x : AddCircle (1 : ℝ)))⁻¹
  rw [diffeomorphCircle_apply_coe, diffeomorphCircle_apply_coe, mul_neg, Circle.exp_neg]

end AddCircle
