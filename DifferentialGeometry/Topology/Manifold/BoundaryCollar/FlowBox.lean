import DifferentialGeometry.Topology.Manifold.InverseFunction
import DifferentialGeometry.Analysis.ODE.Flow.Box

open Set Function Manifold Filter
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section

open private DifferentialGeometry.Analysis.ODE.flowBoxLinear
  DifferentialGeometry.Analysis.ODE.flowBoxLinear_apply
  DifferentialGeometry.Analysis.ODE.flowBoxLinear_symm_apply
  DifferentialGeometry.Analysis.ODE.hasFDerivAt_flowBox from
  DifferentialGeometry.Analysis.ODE.Flow.Box

namespace DifferentialGeometry.Manifold.BoundaryCollar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def flowBoxLinear (v : ℝ × E) (hv : v.1 ≠ 0) : (ℝ × E) ≃L[ℝ] (ℝ × E) where
  toFun p := (p.1 * v.1, p.1 • v.2 + p.2)
  invFun q := (q.1 / v.1, q.2 - (q.1 / v.1) • v.2)
  left_inv p := by simp [hv]
  right_inv p := by simp [hv]
  map_add' p q := by
    apply Prod.ext
    · exact add_mul _ _ _
    · simp only [Prod.snd_add, Prod.fst_add, add_smul]
      abel
  map_smul' a p := by
    apply Prod.ext
    · change (a * p.1) * v.1 = a * (p.1 * v.1)
      ring
    · change (a * p.1) • v.2 + a • p.2 = a • (p.1 • v.2 + p.2)
      rw [smul_add, mul_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem flowBoxLinear_eq_general (v : ℝ × E) (hv : v.1 ≠ 0) :
    flowBoxLinear v hv = DifferentialGeometry.Analysis.ODE.flowBoxLinear v hv := rfl

@[simp]
theorem flowBoxLinear_apply (v : ℝ × E) (hv : v.1 ≠ 0) (p : ℝ × E) :
    flowBoxLinear v hv p = (p.1 * v.1, p.1 • v.2 + p.2) :=
  DifferentialGeometry.Analysis.ODE.flowBoxLinear_apply v hv p

@[simp]
theorem flowBoxLinear_symm_apply (v : ℝ × E) (hv : v.1 ≠ 0) (p : ℝ × E) :
    (flowBoxLinear v hv).symm p = (p.1 / v.1, p.2 - (p.1 / v.1) • v.2) :=
  DifferentialGeometry.Analysis.ODE.flowBoxLinear_symm_apply v hv p

theorem hasFDerivAt_flowBox {Φ : (ℝ × E) × ℝ → ℝ × E}
    (hΦ : ContDiff ℝ ∞ Φ) (hzero : ∀ y, Φ (y, 0) = y)
    {g : ℝ × E → ℝ × E} {z : E}
    (hder : HasDerivAt (fun t => Φ ((0, z), t)) (g (0, z)) 0)
    (hg : (g (0, z)).1 ≠ 0) :
    HasFDerivAt (fun p : ℝ × E => Φ ((0, p.2), p.1))
      (flowBoxLinear (g (0, z)) hg).toContinuousLinearMap (0, z) :=
  DifferentialGeometry.Analysis.ODE.hasFDerivAt_flowBox hΦ hzero hder hg

end DifferentialGeometry.Manifold.BoundaryCollar
