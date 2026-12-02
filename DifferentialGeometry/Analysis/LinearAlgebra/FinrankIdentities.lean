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

instance instFactFinrankTwo : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
  ⟨by norm_num [finrank_euclideanSpace_fin]⟩

instance instFactFinrankThree : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by norm_num [finrank_euclideanSpace_fin]⟩

instance instFactFinrankFour : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨by norm_num [finrank_euclideanSpace_fin]⟩

instance fact_finrank_euclideanThree :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) := ⟨by simp⟩

theorem one_lt_rank_euclideanThree : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

theorem finrank_complex_prod_euclideanOne_eq_euclideanThree :
    Module.finrank ℝ (ℂ × EuclideanSpace ℝ (Fin 1)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
  rw [Module.finrank_prod, Complex.finrank_real_complex, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin]

theorem finrank_complex_prod_euclideanOne :
    Module.finrank ℝ (ℂ × EuclideanSpace ℝ (Fin 1)) = 2 + 1 := by
  rw [Module.finrank_prod, Complex.finrank_real_complex, finrank_euclideanSpace_fin]

theorem finrank_euclideanOne_prod_euclideanOne_prod_real :
    Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) = 2 + 1 := by
  rw [Module.finrank_prod, Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]

end EuclideanSpace

namespace Complex

instance fact_finrank_real_complex : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨by simp [Complex.finrank_real_complex]⟩

end Complex

namespace Module

theorem finrank_eq_one_of_finrank_prod_eq_three
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × F) = 2 + 1) :
    Module.finrank ℝ F = 1 := by
  rw [Module.finrank_prod, finrank_euclideanSpace_fin] at hd
  omega

end Module

namespace DifferentialGeometry.Analysis

theorem finrank_real_prod_real : Module.finrank ℝ (ℝ × ℝ) = 2 := by
  rw [Module.finrank_prod, Module.finrank_self]

theorem finrank_torus_line :
    Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
  simp [Module.finrank_prod]

end DifferentialGeometry.Analysis

namespace DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts

theorem not_forall_finrank_eq_of_finrank_ne_two :
    ¬ (∀ V W : Submodule ℝ (Fin 3 → ℝ),
      Module.finrank ℝ V ≠ 2 → Module.finrank ℝ W ≠ 2 →
        Module.finrank ℝ V = Module.finrank ℝ W) := by
  intro h
  have h0 : Module.finrank ℝ (⊥ : Submodule ℝ (Fin 3 → ℝ)) = 0 := by simp
  have h3 : Module.finrank ℝ (⊤ : Submodule ℝ (Fin 3 → ℝ)) = 3 := by
    simp [Module.finrank_fintype_fun_eq_card]
  have hne0 : Module.finrank ℝ (⊥ : Submodule ℝ (Fin 3 → ℝ)) ≠ 2 := by
    rw [h0]
    norm_num
  have hne3 : Module.finrank ℝ (⊤ : Submodule ℝ (Fin 3 → ℝ)) ≠ 2 := by
    rw [h3]
    norm_num
  have hres := h _ _ hne0 hne3
  rw [h0, h3] at hres
  norm_num at hres

end DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts
