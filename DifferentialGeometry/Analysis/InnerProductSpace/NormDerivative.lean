module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

open scoped InnerProductSpace

theorem HasDerivAt.norm_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} {v : E} {t : ℝ} {q : E} (hγ : HasDerivAt γ v t) (hq : γ t ≠ q) :
    HasDerivAt (fun s => ‖γ s - q‖) (⟪γ t - q, v⟫_ℝ / ‖γ t - q‖) t := by
  have hsub : HasDerivAt (fun s => γ s - q) v t := hγ.sub_const q
  have hsq := hsub.norm_sq
  have hnorm : ‖γ t - q‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq)
  have hs := hsq.sqrt (by positivity)
  have hfun : (fun s => Real.sqrt (‖γ s - q‖ ^ 2)) = fun s => ‖γ s - q‖ := by
    funext s
    exact Real.sqrt_sq (norm_nonneg _)
  rw [hfun] at hs
  refine hs.congr_deriv ?_
  rw [Real.sqrt_sq (norm_nonneg _)]
  field_simp [hnorm]
