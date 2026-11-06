module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

namespace FiniteDimensional

scoped instance instFiniteDimensionalOfFactFinrank
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2 + 1)] : FiniteDimensional ℝ E :=
  FiniteDimensional.of_fact_finrank_eq_succ 2

end FiniteDimensional
