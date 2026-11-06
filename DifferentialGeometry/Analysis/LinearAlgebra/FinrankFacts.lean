module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace Real

instance instNeZeroFinrankSelf : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

instance instNeZeroFinrankEuclideanTwoProd :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)) :=
  ⟨by rw [Module.finrank_prod]; simp⟩

instance fact_finrank_euclideanTwoProd :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3) :=
  ⟨by simp [Module.finrank_prod]⟩

end Real

namespace EuclideanSpace

instance instNeZeroFinrank (n : ℕ) [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := by
  rw [finrank_euclideanSpace_fin]
  infer_instance

end EuclideanSpace

namespace Complex

instance fact_finrank_real_complex : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨by simp [Complex.finrank_real_complex]⟩

end Complex
