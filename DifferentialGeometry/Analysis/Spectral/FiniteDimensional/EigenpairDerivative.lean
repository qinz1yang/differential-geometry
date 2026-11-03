module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import DifferentialGeometry.Analysis.Spectral.FiniteDimensional.BilinearEigenpairDerivative

@[expose] public section

noncomputable section
open scoped InnerProductSpace

namespace DifferentialGeometry.Analysis

theorem bijective_fderiv_normalized_eigenpair
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E) (hA : IsSelfAdjoint A) (μ : ℝ) (w : E)
    (hw : ‖w‖ = 1) (heigen : A w = μ • w)
    (hsimple : Module.End.eigenspace A.toLinearMap μ = Submodule.span ℝ {w}) :
    Function.Bijective (fderiv ℝ
      (fun q : ℝ × E ↦ ((‖q.2‖ ^ 2 - 1) / 2, A q.2 - q.1 • q.2)) (μ, w)) := by
  have hfun : (fun q : ℝ × E => ((‖q.2‖ ^ 2 - 1) / 2, A q.2 - q.1 • q.2)) =
      (fun q : ℝ × E => ((((innerSL ℝ) q.2) q.2 - 1) / 2, A q.2 - q.1 • q.2)) := by
    funext q
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  rw [hfun]
  exact bijective_fderiv_bilinear_normalized_eigenpair A (innerSL ℝ)
    (fun u v => by rw [innerSL_apply_apply, innerSL_apply_apply]; exact (real_inner_comm u v).symm)
    (fun u v => by rw [innerSL_apply_apply, innerSL_apply_apply]; exact hA.isSymmetric u v) μ w
    (by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hw]; norm_num) heigen hsimple

end DifferentialGeometry.Analysis
