module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace HasFDerivAt

theorem of_le_of_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l f u : X → ℝ} {x : X} {D : X →L[ℝ] ℝ}
    (hl : HasFDerivAt l D x) (hu : HasFDerivAt u D x)
    (hlx : l x = f x) (hux : f x = u x)
    (h : ∀ᶠ y in 𝓝 x, l y ≤ f y ∧ f y ≤ u y) :
    HasFDerivAt f D x := by
  rw [hasFDerivAt_iff_tendsto] at hl hu ⊢
  have hmax := hl.max hu
  simp only [max_self] at hmax
  refine squeeze_zero'
    (g := fun y =>
      max
        (‖y - x‖⁻¹ * ‖l y - l x - D (y - x)‖)
        (‖y - x‖⁻¹ * ‖u y - u x - D (y - x)‖)) ?_ ?_ hmax
  · exact Eventually.of_forall fun y =>
      mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)
  · filter_upwards [h] with y hy
    have hres :
        l y - l x - D (y - x) ≤ f y - f x - D (y - x) ∧
          f y - f x - D (y - x) ≤ u y - u x - D (y - x) := by
      constructor <;> linarith
    have habs := abs_le_max_abs_abs hres.1 hres.2
    rw [← Real.norm_eq_abs] at habs
    calc
      ‖y - x‖⁻¹ * ‖f y - f x - D (y - x)‖ ≤
          ‖y - x‖⁻¹ *
            max ‖l y - l x - D (y - x)‖
              ‖u y - u x - D (y - x)‖ :=
        mul_le_mul_of_nonneg_left habs
          (inv_nonneg.mpr (norm_nonneg (y - x)))
      _ = max
          (‖y - x‖⁻¹ * ‖l y - l x - D (y - x)‖)
          (‖y - x‖⁻¹ * ‖u y - u x - D (y - x)‖) := by
        rw [mul_max_of_nonneg _ _
          (inv_nonneg.mpr (norm_nonneg (y - x)))]

end HasFDerivAt
