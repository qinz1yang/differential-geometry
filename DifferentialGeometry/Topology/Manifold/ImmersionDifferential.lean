module

public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

open scoped ContDiff Manifold Topology

namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞ω} {f : M → N} {x : M}

end Manifold

namespace DifferentialGeometry.Topology.Manifold

open Function
variable {E F H H' M N : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [TopologicalSpace H] [TopologicalSpace H']
variable (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H')
variable [TopologicalSpace M] [ChartedSpace H M]
variable [TopologicalSpace N] [ChartedSpace H' N]

theorem injective_mfderiv_of_isImmersionAt (f : M → N) (x : M)
    (hf : Manifold.IsImmersionAt I J ∞ f x) : Injective (mfderiv I J f x) :=
  hf.mfderiv_injective (by simp)

theorem bijective_mfderiv_of_isImmersionAt [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (f : M → N) (x : M) (hf : Manifold.IsImmersionAt I J ∞ f x)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) : Bijective (mfderiv I J f x) := by
  let D : E →L[ℝ] F := mfderiv I J f x
  exact D.toLinearMap.linearEquivOfInjective (injective_mfderiv_of_isImmersionAt I J f x hf) hdim |>.bijective
end DifferentialGeometry.Topology.Manifold
