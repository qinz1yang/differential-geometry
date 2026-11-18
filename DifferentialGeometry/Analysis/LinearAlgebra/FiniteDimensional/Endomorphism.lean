module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

set_option autoImplicit false

noncomputable section

open Function

namespace DifferentialGeometry.Analysis

namespace ContinuousLinearMap

theorem bijective_of_injective
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : V →L[ℝ] V} (hf : Injective f) : Bijective f := by
  have h : Injective f.toLinearMap := hf
  exact ⟨hf, LinearMap.injective_iff_surjective.mp h⟩

end ContinuousLinearMap

end DifferentialGeometry.Analysis
