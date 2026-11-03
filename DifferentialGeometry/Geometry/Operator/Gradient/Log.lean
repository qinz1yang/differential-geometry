module

public import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem sq_mul_normSq_gradient_log_sq
    (g : SmoothRiemannianMetric I M) {v : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v) (hpos : ∀ x : M, 0 < v x) (x : M) :
    v x ^ 2 * g.inner x
        (gradientFun (I := I) g (fun y : M => Real.log (v y ^ 2)) x)
        (gradientFun (I := I) g (fun y : M => Real.log (v y ^ 2)) x) =
      4 * g.inner x (gradientFun (I := I) g v x) (gradientFun (I := I) g v x) := by
  have hvdiff : MDifferentiableAt I 𝓘(ℝ, ℝ) v x := hv.mdifferentiable (by simp) x
  have hfun : (fun y : M => Real.log (v y ^ 2)) =
      (fun y : M => Real.log (v y * v y)) := by
    funext y
    ring_nf
  rw [hfun]
  rw [gradientFun_log (I := I) g (f := fun y : M => v y * v y)
    (hvdiff.mul hvdiff) (mul_pos (hpos x) (hpos x))]
  rw [gradientFun_mul_self (I := I) g (f := v) hvdiff]
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp [(hpos x).ne']
  ring

end DifferentialGeometry.Geometry.Operator
