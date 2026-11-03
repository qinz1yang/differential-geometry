module

public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section

namespace DifferentialGeometry
namespace Analysis

theorem injOn_and_injective_fderiv_of_norm_fderiv_sub_le {V F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} {L : V →L[ℝ] F} {c : ℝ} (hc : 0 < c)
    (hL : ∀ v, c * ‖v‖ ≤ ‖L v‖) {K : Set V} (hK : Convex ℝ K)
    (hd : ∀ x ∈ K, DifferentiableAt ℝ f x)
    (hclose : ∀ x ∈ K, ‖fderiv ℝ f x - L‖ ≤ c / 2) :
    Set.InjOn f K ∧ ∀ x ∈ K, Function.Injective (fderiv ℝ f x) := by
  constructor
  · intro x hx y hy hxy
    have hG : ∀ ξ ∈ K, HasFDerivWithinAt (fun z => f z - L z) (fderiv ℝ f ξ - L) K ξ :=
      fun ξ hξ => ((hd ξ hξ).hasFDerivAt.sub L.hasFDerivAt).hasFDerivWithinAt
    have hmv := hK.norm_image_sub_le_of_norm_hasFDerivWithin_le hG hclose hx hy
    have hLxy : ‖L (y - x)‖ ≤ c / 2 * ‖y - x‖ := by
      have h2 : (f y - L y) - (f x - L x) = -(L (y - x)) := by
        rw [map_sub, ← hxy]
        abel
      rw [h2, norm_neg] at hmv
      exact hmv
    have h3 := hL (y - x)
    have hn : ‖y - x‖ ≤ 0 := by nlinarith [norm_nonneg (y - x)]
    have h4 : y - x = 0 := norm_le_zero_iff.mp hn
    exact (sub_eq_zero.mp h4).symm
  · intro x hx a b hab
    have hD : fderiv ℝ f x (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have h1 : ‖L (a - b)‖ ≤ c / 2 * ‖a - b‖ := by
      have h2 : L (a - b) = (L - fderiv ℝ f x) (a - b) := by
        rw [sub_apply, hD, sub_zero]
      rw [h2]
      calc ‖(L - fderiv ℝ f x) (a - b)‖ ≤ ‖L - fderiv ℝ f x‖ * ‖a - b‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ c / 2 * ‖a - b‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            rw [norm_sub_rev]
            exact hclose x hx
    have h3 := hL (a - b)
    have hn : ‖a - b‖ ≤ 0 := by nlinarith [norm_nonneg (a - b)]
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hn))

end Analysis
end DifferentialGeometry

end
