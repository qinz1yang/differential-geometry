module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section

open scoped Manifold

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]

theorem norm_mvfderiv_norm_sq_apply_le
    (s : (x : M) → V x) (x : M)
    (Ds : TangentSpace I x → V x)
    (hderiv : ∀ v : TangentSpace I x,
      mvfderiv I (fun y : M => ‖s y‖ ^ 2) x v =
        2 * inner ℝ (Ds v) (s x))
    (v : TangentSpace I x) :
    ‖mvfderiv I (fun y : M => ‖s y‖ ^ 2) x v‖ ≤
      2 * ‖s x‖ * ‖Ds v‖ := by
  rw [hderiv v]
  have hinner : |inner ℝ (Ds v) (s x)| ≤ ‖Ds v‖ * ‖s x‖ :=
    abs_real_inner_le_norm _ _
  calc
    ‖2 * inner ℝ (Ds v) (s x)‖ = 2 * |inner ℝ (Ds v) (s x)| := by
      rw [Real.norm_eq_abs, abs_mul]
      norm_num
    _ ≤ 2 * (‖Ds v‖ * ‖s x‖) :=
      mul_le_mul_of_nonneg_left hinner (by norm_num)
    _ = 2 * ‖s x‖ * ‖Ds v‖ := by ring

end Connection
end Geometry
end DifferentialGeometry
