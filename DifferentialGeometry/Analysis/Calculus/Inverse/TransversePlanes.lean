module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import DifferentialGeometry.Analysis.LinearAlgebra.CoprodRange

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

theorem range_le_of_not_surjective_coprod
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (L K : V →L[ℝ] E)
    (hV : Module.finrank ℝ V = 2) (hE : Module.finrank ℝ E = 3)
    (hL : Function.Injective L)
    (h : ¬ Function.Surjective (L.coprod (-K))) :
    LinearMap.range K.toLinearMap ≤ LinearMap.range L.toLinearMap := by
  have hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1 := by
    rw [hV, hE]
  exact LinearMap.range_le_of_not_surjective_coprod hdim hL h

end DifferentialGeometry.Analysis
