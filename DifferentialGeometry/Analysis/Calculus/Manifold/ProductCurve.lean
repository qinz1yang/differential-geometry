module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology

namespace Topology.Manifold

theorem mfderiv_prod_eq_zero_of_eventuallyEq
    {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N]
    (e : ℝ → N × ℝ) (p : N) (f : ℝ → ℝ) (c : ℝ)
    (he : e =ᶠ[𝓝 0] fun t => (p, f t)) (hf : HasDerivAt f c 0) :
    mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) e 0 (1 : ℝ) = (0, c) := by
  rw [he.mfderiv_eq]
  change mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun t => (p, f t)) 0 (1 : ℝ) = (0, c)
  rw [mfderiv_prodMk mdifferentiableAt_const hf.differentiableAt.mdifferentiableAt]
  change (mfderiv 𝓘(ℝ, ℝ) I (fun _ : ℝ => p) 0 (1 : ℝ),
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f 0 (1 : ℝ)) = (0, c)
  apply Prod.ext
  · change mfderiv 𝓘(ℝ, ℝ) I (fun _ : ℝ => p) 0 (1 : ℝ) = 0
    rw [mfderiv_const]
    rfl
  · change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f 0 (1 : ℝ) = c
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ f 0 (1 : ℝ) = c
    rw [fderiv_apply_one_eq_deriv, hf.deriv]

end Topology.Manifold
