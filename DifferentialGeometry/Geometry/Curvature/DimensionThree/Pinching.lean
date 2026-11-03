module

public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

theorem pinching_of_posDef_of_scalar_bound
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B Q : V → V → ℝ} {c R C : ℝ}
    (hQ : ∀ v, 0 ≤ Q v v)
    (hB : ∀ v, c * Q v v ≤ B v v)
    (hc : 0 < c) (hR : R ≤ C) (hC : 0 < C) :
    let delta := min ((1 : ℝ) / 6) (c / C)
    0 < delta ∧ delta < (1 : ℝ) / 3 ∧
      ∀ v, 0 ≤ B v v - delta * R * Q v v := by
  let delta : ℝ := min ((1 : ℝ) / 6) (c / C)
  have hsix : 0 < (1 : ℝ) / 6 := by norm_num
  have hdiv : 0 < c / C := div_pos hc hC
  have hdelta_pos : 0 < delta := by
    dsimp only [delta]
    exact lt_min hsix hdiv
  have hdelta_le : delta ≤ (1 : ℝ) / 6 := by
    dsimp only [delta]
    exact min_le_left _ _
  have hdelta_lt : delta < (1 : ℝ) / 3 := by
    linarith
  have hdelta_nonneg : 0 ≤ delta := le_of_lt hdelta_pos
  have hdelta_div : delta ≤ c / C := by
    dsimp only [delta]
    exact min_le_right _ _
  have hdeltaC : delta * C ≤ c := by
    have hmul := mul_le_mul_of_nonneg_right hdelta_div (le_of_lt hC)
    simpa [div_mul_cancel₀ c hC.ne'] using hmul
  have hdeltaR : delta * R ≤ c :=
    (mul_le_mul_of_nonneg_left hR hdelta_nonneg).trans hdeltaC
  refine ⟨?_, hdelta_lt, ?_⟩
  · simpa only [delta] using hdelta_pos
  · intro v
    have hmul : delta * R * Q v v ≤ c * Q v v :=
      mul_le_mul_of_nonneg_right hdeltaR (hQ v)
    linarith [hB v]

end DifferentialGeometry.Geometry.Curvature
