import DifferentialGeometry.Geometry.Comparison.MaximalPairedRank
import DifferentialGeometry.Geometry.Comparison.RankExclusionChart
import DifferentialGeometry.Geometry.Comparison.ScaledPairedChart

set_option autoImplicit false

open Set Metric Real
open scoped Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X : Type*} [MetricSpace X] [Nontrivial X]

theorem exists_distance_chart_in_open_set
    (hcurves : ∀ x y : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
        eVariationOn c univ < ENNReal.ofReal (dist x y + η))
    {Ω O : Set X} (hcomp : fourPointComparison 1 Ω) (hOΩ : O ⊆ Ω)
    (hO : IsOpen O) (hOne : O.Nonempty)
    (hcomplete : ∀ z ∈ Ω, ∃ R : ℝ, 0 < R ∧ IsComplete (closedBall z R))
    {n : ℕ} (hn : 1 ≤ n) (hdim : dimH Ω ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ ∃ q ∈ O, ∃ a : Fin m → X, range a ⊆ Ω ∧
      ∃ r : ℝ, 0 < r ∧ ball q r ⊆ O ∧
      ∃ U : Set (PiLp 2 (fun _ : Fin m => ℝ)), IsOpen U ∧
      ∃ e : ball q r ≃ₜ U,
        (∀ z, (e z : PiLp 2 (fun _ : Fin m => ℝ)) = distanceCoordinates 2 a (z : X)) ∧
        (∀ x y, (pairedChartQuality n (m + 1) / (100 * Real.pi)) ^ 2 * dist x y ≤ dist (e x) (e y)) ∧
        LipschitzWith (NNReal.sqrt m) e := by
  obtain ⟨m, hm1, hmn, q, hq, a, b, _hp, hab, r, hr, hball, U, hU, e, he, hlo, hLip⟩ :=
    exists_distance_chart_of_scaled_quality_in_open_set
      hcurves hcomp hOΩ hO hOne hcomplete hn hdim
      (by norm_num : (0 : ℝ) < 1) le_rfl
  exact ⟨m, hm1, hmn, q, hq, a, fun z hz => hab (Or.inl hz), r, hr, hball, U, hU, e, he,
    by simpa only [one_mul] using hlo, hLip⟩

end DifferentialGeometry.Geometry.Comparison.Toponogov
