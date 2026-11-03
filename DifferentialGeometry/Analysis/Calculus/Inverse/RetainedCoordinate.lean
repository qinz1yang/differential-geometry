module

public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Calculus

variable {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem retainedCoordinate_expanding (L : Submodule ℝ H) (π : H →L[ℝ] F)
    (hπ : ‖π‖ ≤ 1) {m a R : ℝ} (hm : ∀ v ∈ L, m * ‖v‖ ≤ ‖π v‖) (g : L → H)
    (hg : ∀ t ∈ Metric.ball (0 : L) R, DifferentiableAt ℝ g t)
    (hDg : ∀ t ∈ Metric.ball (0 : L) R, ‖fderiv ℝ g t‖ ≤ a) (x : H) {t₁ t₂ : L}
    (h₁ : t₁ ∈ Metric.ball (0 : L) R) (h₂ : t₂ ∈ Metric.ball (0 : L) R) :
    (m - a) * ‖t₁ - t₂‖ ≤ ‖π (x + t₁ + g t₁) - π (x + t₂ + g t₂)‖ := by
  have hmv : ‖g t₁ - g t₂‖ ≤ a * ‖t₁ - t₂‖ :=
    (convex_ball (0 : L) R).norm_image_sub_le_of_norm_fderiv_le hg hDg h₂ h₁
  have hsplit : π (x + t₁ + g t₁) - π (x + t₂ + g t₂) =
      π ((t₁ - t₂ : L) : H) + π (g t₁ - g t₂) := by
    simp only [map_add, map_sub, Submodule.coe_sub]
    abel
  have hlow : m * ‖t₁ - t₂‖ ≤ ‖π ((t₁ - t₂ : L) : H)‖ := by
    have := hm _ (t₁ - t₂).property
    rwa [Submodule.norm_coe] at this
  have hup : ‖π (g t₁ - g t₂)‖ ≤ a * ‖t₁ - t₂‖ :=
    (π.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hπ).trans hmv)
  rw [hsplit]
  have htri := norm_sub_norm_le (π ((t₁ - t₂ : L) : H)) (-π (g t₁ - g t₂))
  rw [sub_neg_eq_add, norm_neg] at htri
  linarith

theorem injOn_retained_coordinate_graph (L : Submodule ℝ H) (π : H →L[ℝ] F)
    (hπ : ‖π‖ ≤ 1) {m a R : ℝ} (hm : ∀ v ∈ L, m * ‖v‖ ≤ ‖π v‖) (hma : a < m) (g : L → H)
    (hg : ∀ t ∈ Metric.ball (0 : L) R, DifferentiableAt ℝ g t)
    (hDg : ∀ t ∈ Metric.ball (0 : L) R, ‖fderiv ℝ g t‖ ≤ a) (x : H) :
    Set.InjOn (fun t : L => π (x + t + g t)) (Metric.ball 0 R) := by
  intro t₁ h₁ t₂ h₂ heq
  have h := retainedCoordinate_expanding L π hπ hm g hg hDg x h₁ h₂
  simp only at heq
  rw [heq, sub_self, norm_zero] at h
  have hz : ‖t₁ - t₂‖ = 0 := le_antisymm
    (by nlinarith [norm_nonneg (t₁ - t₂)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

end DifferentialGeometry.Analysis.Calculus
