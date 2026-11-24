module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Tactic.NormNum

@[expose] public section

theorem ContDiff.fderiv_fderiv_prodMk_right_apply
    {𝕜 T E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup T] [NormedSpace 𝕜 T]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {φ : T × E → F} (hφ : ContDiff 𝕜 2 φ) (t : T) (x v : E) :
    fderiv 𝕜 (fun y => fderiv 𝕜 (fun z => φ (t, z)) y v) x v =
      fderiv 𝕜 (fun p => fderiv 𝕜 φ p (0, v)) (t, x) (0, v) := by
  have hfirst : ∀ y, fderiv 𝕜 (fun z => φ (t, z)) y v =
      fderiv 𝕜 φ (t, y) (0, v) := fun y => by
    have heq := ((hφ.differentiable (by norm_num) (t, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)).fderiv
    exact congrArg (fun L => L v) heq
  simp only [hfirst]
  have hD : ContDiff 𝕜 1 (fun p => fderiv 𝕜 φ p (0, v)) :=
    (hφ.fderiv_right (by norm_num)).clm_apply contDiff_const
  have heq := ((hD.differentiable one_ne_zero (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv
  exact congrArg (fun L => L v) heq
