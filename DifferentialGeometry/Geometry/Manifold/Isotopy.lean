module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Manifold

theorem contMDiff_isotopyFlatten {E H X F G Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] {I' : ModelWithCorners ℝ F G}
    [TopologicalSpace Y] [ChartedSpace G Y] {G₀ : X × ℝ → Y}
    (hG : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I' ∞ G₀) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) I' ∞
      (fun p : X × ℝ => G₀ (p.1, Real.smoothTransition (3 * p.2 - 1))) := by
  have hτ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : X × ℝ => Real.smoothTransition (3 * p.2 - 1)) :=
    (Real.smoothTransition.contDiff (n := ⊤)).contMDiff.comp
      ((contMDiff_const.mul contMDiff_snd).sub contMDiff_const)
  exact hG.comp (contMDiff_fst.prodMk hτ)

end DifferentialGeometry.Geometry.Manifold
