import DifferentialGeometry.Analysis.Integration.Integral.MeanSquareDeviation
import DifferentialGeometry.External.DeGiorgi.Oscillation.Campanato
import DifferentialGeometry.External.DeGiorgi.Poincare
import DifferentialGeometry.Topology.MetricSpace.HolderContinuity
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.CampanatoGradient

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology ENNReal

universe u

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem exists_uniform_holder_bound_of_continuous_gradient_excess
    {a : E} {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type u) (F G : ι → E → E),
      (∀ i, MemLp (F i) 2 (volume.restrict (ball a R))) →
      (∀ i, G i =ᵐ[volume.restrict (ball a R)] F i) →
      (∀ i, ContinuousOn (G i) (ball a (R / 2))) →
      (∀ i, ∀ b : DeGiorgi.CampanatoBall a R,
        (∫ x in ball b.center b.radius,
          ‖F i x - ⨍ y in ball b.center b.radius, F i y‖ ^ 2) ≤
            K * b.radius ^ 3) →
      ∀ i, ∀ x ∈ ball a (R / 2), ∀ y ∈ ball a (R / 2),
        ‖G i x - G i y‖ ≤ C * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_uniform_holder_bound_of_mean_square_excess
    (d := 2) (m := 2) (a := a) (R := R) (K := K) hR hK
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  refine ⟨C, hC, ?_⟩
  intro ι F G hF hGF hGc hexcess
  exact h ι F G hF hGF hGc (by
    intro i b
    have hh := hexcess i b
    simpa only [show ((2 : ℕ) : ℝ) + 2 * (1 / 2 : ℝ) = 3 by norm_num, Real.rpow_ofNat]
      using hh)

end DifferentialGeometry.Analysis.Sobolev.Euclidean
