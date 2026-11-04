module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

@[expose] public section

set_option autoImplicit false
noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E E' E'' H H' H'' M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace P] [ChartedSpace H'' P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {K : ModelWithCorners ℝ E'' H''}

theorem mfderiv_injective_of_comp_eq_of_injective {f : M → N} {g : N → P} {h : M → P} {x : M}
    (hf : MDifferentiableAt I J f x) (hg : MDifferentiableAt J K g (f x))
    (hgh : g ∘ f =ᶠ[𝓝 x] h)
    (hhi : Function.Injective (mfderiv I K h x)) :
    Function.Injective (mfderiv I J f x) := by
  have hcomp_inj : Function.Injective (mfderiv I K (g ∘ f) x) := by
    rw [hgh.mfderiv_eq]
    exact (tangentSpaceCast K (h x) ((g ∘ f) x)).injective.comp hhi
  intro v w hvw
  apply hcomp_inj
  rw [mfderiv_comp x hg hf]
  exact congrArg (fun z => mfderiv J K g (f x) z) hvw

theorem mfderiv_injective_of_leftInverse {f : M → N} {g : N → M} {x : M}
    (hf : MDifferentiableAt I J f x) (hg : MDifferentiableAt J I g (f x))
    (hgf : g ∘ f =ᶠ[𝓝 x] id) :
    Function.Injective (mfderiv I J f x) := by
  intro v w h
  have h1 := mfderiv_comp x hg hf
  rw [hgf.mfderiv_eq, mfderiv_id] at h1
  have hv := DFunLike.congr_fun h1 v
  have hw := DFunLike.congr_fun h1 w
  change v = mfderiv J I g (f x) (mfderiv I J f x v) at hv
  change w = mfderiv J I g (f x) (mfderiv I J f x w) at hw
  rw [hv, hw, h]

end DifferentialGeometry.Topology.Manifold
