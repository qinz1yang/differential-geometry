module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis

theorem contMDiffAt_complex_mul {F G X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace X] [ChartedSpace G X]
    {f g : X → ℂ} {x : X} (hf : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ f x)
    (hg : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ g x) : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (fun y => f y * g y) x := by
  have hm : ContDiff ℝ ∞ (fun q : ℂ × ℂ => q.1 * q.2) := contDiff_fst.mul contDiff_snd
  exact hm.contMDiff.contMDiffAt.comp x (hf.prodMk_space hg)

end DifferentialGeometry.Analysis
