module

public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata
public import DifferentialGeometry.Geometry.Metric.Approximation.NonslimEndpointRecognition
public import DifferentialGeometry.Geometry.Metric.Approximation.RealSplitting

public section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Geometry.Metric.Approximation

universe u v w

theorem exists_nearby_endpoint_of_no_two_splitting
    {X : Type u} {Y : Type w} [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    {p : X} {q : Y} {e β₂ Δ : ℝ}
    (F : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), q)) e)
    (hβ₂ : 0 < β₂) (hβ₂small : β₂ < 1 / 100) (hΔ : 100 / β₂ < Δ) (he : e < β₂ / 100)
    (hno : ¬ SplittingRank.HasEuclideanSplitting.{u, v} p 2 β₂)
    (hsegments : ∀ a b : Y, ∃ γ : Icc (0 : ℝ) 1 → Y, Continuous γ ∧
      γ ⟨0, by norm_num⟩ = a ∧ γ ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (γ s) (γ t) = dist a b * dist s t)
    (hcomp : Comparison.fourPointComparison 0 (univ : Set Y)) (hdim : dimH (univ : Set Y) ≤ 1)
    (hlarge : ∃ a b : Y, 500 * Δ < dist a b) :
    (∃ C : ℝ, 500 * Δ < C ∧ ∃ f : Y ≃ᵢ Icc (0 : ℝ) C, (f q).val < Δ / 2) ∨
      (∃ f : Y ≃ᵢ Ici (0 : ℝ), (f q).val < Δ / 2) :=
  exists_interval_or_ray_of_no_plane_approximation F hβ₂ hβ₂small hΔ he
    (fun ⟨G⟩ => hno (hasEuclideanSplitting_two_of_plane_approximation.{u, v} G))
    (Metric.arbitrarily_short_curves_of_metric_segments hsegments) hcomp hdim hlarge

theorem splitting_one_and_no_two_of_mem_scaledSplittingStratum_one
    {M : Type u} [m : MetricSpace M] {ρ : M → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {p : M}
    (hp : p ∈ SplittingRankStrata.scaledSplittingStratum.{u, v} ρ hρ β 1) :
    @SplittingRank.HasEuclideanSplitting.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 1 (β 1) ∧
      ¬ @SplittingRank.HasEuclideanSplitting.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 2 (β 2) := by
  obtain ⟨_, hyes, hno⟩ := scaledSplittingRank_eq_iff.mp hp
  exact ⟨hyes one_ne_zero, hno 2 (by decide) (by decide)⟩

end DifferentialGeometry.Geometry.Metric.Approximation
