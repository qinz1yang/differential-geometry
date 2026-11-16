module

public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Collapse.EdgeDisk

open DifferentialGeometry.MetricGeometry

universe u v

theorem scaledSplittingRank_eq_one_of_exclusions {M : Type u} [m : MetricSpace M]
    {ρ : M → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {p : M}
    (h0 : scaledSplittingRank.{u, v} ρ hρ β p ≠ 0)
    (h2 : ¬ @HasEuclideanSplitting.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 2 (β 2))
    (h3 : ¬ @HasEuclideanSplitting.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 3 (β 3)) :
    p ∈ scaledSplittingStratum.{u, v} ρ hρ β 1 := by
  have hle := scaledSplittingRank_le.{u, v} ρ hρ β p
  have hspl := (scaledSplittingRank_eq_iff.{u, v}.mp rfl).2.1 h0
  change scaledSplittingRank.{u, v} ρ hρ β p = 1
  generalize hk : scaledSplittingRank.{u, v} ρ hρ β p = k at hle hspl h0
  interval_cases k
  · exact absurd rfl h0
  · rfl
  · exact absurd hspl h2
  · exact absurd hspl h3

theorem edgeReplacement_coordinate_lt {a a' b b' w θ c₃ Δ : ℝ} (hΔ : 100 < Δ) (hθ : θ < 1 / 100)
    (hc₃ : c₃ < 1 / 100000) (ha' : |a'| < 4 / 5 * Δ) (hb : |b - b'| < 1 / 100 * Δ)
    (hcmp : |a - a'| ≤ (|b - b'| + 2 * θ) / (99 / 100)) (hw : |w - a| ≤ 5 * c₃ / 4) :
    |a - a'| < 4 / 100 * Δ ∧ |a| < 2 * Δ ∧ |w| < 3 * Δ ∧ 7 / 10 * Δ + 101 / 100 < 72 / 100 * Δ := by
  have h1 : |a - a'| < 4 / 100 * Δ := by
    have h2 : (|b - b'| + 2 * θ) / (99 / 100) < 4 / 100 * Δ := by
      rw [div_lt_iff₀ (by norm_num)]
      linarith
    linarith
  have h3 : |a| < 2 * Δ := by
    have := abs_sub_abs_le_abs_sub a a'
    linarith
  have h4 : |w| < 3 * Δ := by
    have := abs_sub_abs_le_abs_sub w a
    linarith
  exact ⟨h1, h3, h4, by linarith⟩

end DifferentialGeometry.Geometry.Collapse.EdgeDisk
