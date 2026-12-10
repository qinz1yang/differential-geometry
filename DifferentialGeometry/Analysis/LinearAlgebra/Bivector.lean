module

public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.LinearAlgebra

def bivectorIndex3 (i : Fin 3) : Fin 3 × Fin 3 :=
  if i = 0 then (0, 1) else if i = 1 then (0, 2) else (1, 2)

theorem exists_pair_eq_bivector_coordinates (c : Fin 3 → Real) :
    ∃ u v : Fin 3 → Real, ∀ i : Fin 3,
      u (bivectorIndex3 i).1 * v (bivectorIndex3 i).2 -
        u (bivectorIndex3 i).2 * v (bivectorIndex3 i).1 = c i := by
  by_cases h₀ : c 0 = 0
  · by_cases h₁ : c 1 = 0
    · refine ⟨![0, 1, 0], ![0, 0, c 2], ?_⟩
      intro i
      fin_cases i <;> simp [bivectorIndex3, h₀, h₁]
    · refine ⟨![1, c 2 / c 1, 0], ![0, 0, c 1], ?_⟩
      intro i
      fin_cases i <;> simp [bivectorIndex3, h₀, h₁]
  · refine ⟨![1, 0, -(c 2 / c 0)], ![0, c 0, c 1], ?_⟩
    intro i
    fin_cases i <;> simp [bivectorIndex3, h₀]

end DifferentialGeometry.Analysis.LinearAlgebra
