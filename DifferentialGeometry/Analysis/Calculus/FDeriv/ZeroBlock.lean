module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.FunLike.Basic

@[expose] public section

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem clm_apply_fderiv_eq_zero {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x)
    (h : ∀ᶠ y in 𝓝 x, L (f y) = 0) (w : E) : L (fderiv ℝ f x w) = 0 := by
  have h1 : HasFDerivAt (fun y => L (f y)) (L.comp (fderiv ℝ f x)) x :=
    L.hasFDerivAt.comp x hf.hasFDerivAt
  have h2 : HasFDerivAt (fun y => L (f y)) (0 : E →L[ℝ] G) x :=
    (hasFDerivAt_const (0 : G) x).congr_of_eventuallyEq h
  exact DFunLike.congr_fun (h1.unique h2) w

end DifferentialGeometry.Analysis
