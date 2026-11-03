module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry

theorem le_div_sqrt_two_of_sq_le {k r : ℝ} (hr : 0 < r)
    (h : k ^ 2 ≤ r ^ 2 / 2) : k ≤ r / Real.sqrt 2 := by
  by_cases hk : 0 ≤ k
  · have hsqrt : 0 < Real.sqrt 2 := by positivity
    have hb2 : (r / Real.sqrt 2) ^ 2 = r ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
    exact (sq_le_sq₀ hk (div_pos hr hsqrt).le).mp (by rwa [hb2])
  · have hnonneg : 0 ≤ r / Real.sqrt 2 :=
      div_nonneg hr.le (Real.sqrt_nonneg 2)
    linarith

end DifferentialGeometry
