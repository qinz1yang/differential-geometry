module

public import DifferentialGeometry.Geometry.Metric.CloudSmoothingModulusRow

@[expose] public section

set_option autoImplicit false

open Filter Topology

namespace DifferentialGeometry.MetricGeometry

theorem exists_modulus_le_self :
    ∃ θ₁ : ℝ, 0 < θ₁ ∧ ∃ Ξ : ℝ → ℝ, Tendsto Ξ (𝓝[>] 0) (𝓝 0) ∧
      ∀ Γ, 0 < Γ → Γ < θ₁ → Γ ≤ Ξ Γ := by
  obtain ⟨θ₁, hθ, Ξ, hlim, hΞ⟩ :=
    DifferentialGeometry.Analysis.ParameterSelection.exists_modulus_of_thresholds
      (P := fun ε Γ => Γ ≤ ε) (fun m => ⟨(1 / 2 : ℝ) ^ (m + 4), by positivity,
        fun _ _ hΓ => hΓ⟩)
  exact ⟨θ₁, hθ, Ξ, hlim, fun Γ hΓ hΓθ => (hΞ Γ hΓ hΓθ).2⟩

theorem modulus_le_sixteenth (k K : ℕ) :
    ∃ θ₁ : ℝ, 0 < θ₁ ∧ ∃ Ξ : ℝ → ℝ, Tendsto Ξ (𝓝[>] 0) (𝓝 0) ∧
      ∀ Γ, 0 < Γ → Γ < θ₁ → 0 < Ξ Γ ∧ Ξ Γ ≤ 1 / 16 := by
  obtain ⟨θ₁, hθ, Ξ, hlim, hΞ⟩ := modulus_row.{0} k K 1 le_rfl
  refine ⟨θ₁, hθ, Ξ, hlim, fun Γ hΓ hΓθ => ?_⟩
  obtain ⟨m, hm⟩ := (hΞ Γ hΓ hΓθ).1
  rw [hm]
  refine ⟨by positivity, ?_⟩
  calc (1 / 2 : ℝ) ^ (m + 4) ≤ (1 / 2 : ℝ) ^ 4 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 16 := by norm_num

end DifferentialGeometry.MetricGeometry
