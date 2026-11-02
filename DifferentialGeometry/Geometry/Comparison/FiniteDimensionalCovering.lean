import DifferentialGeometry.Geometry.Comparison.FiniteDimensionalLocalCompactness
import DifferentialGeometry.Geometry.Comparison.LocalChartCovering
import DifferentialGeometry.Geometry.Comparison.NearbyPairedChart
import DifferentialGeometry.Topology.MetricSpace.ChartNetBound
import DifferentialGeometry.Geometry.Comparison.BoundedCurvatureCovering

set_option autoImplicit false

open Set Metric Real

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_closedBall_net_of_local_comparison_and_dimH
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + η))
    (o : X) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    (hdim : dimH (ball o (256 * R)) ≤ n)
    (hlocal : ∀ z ∈ ball o (256 * R),
      ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison 1 Ω ∧ z ∈ Ω) :
    ∃ T : Finset X,
      T.card ≤ (1 + ⌈4 * (pairedChartDistortion n) ^ 2 * sqrt n * sinh (2 * R) / ε⌉₊) ^ n ∧
      (T : Set X) ⊆ closedBall o R ∧ ∀ x ∈ closedBall o R, ∃ y ∈ T, dist x y < ε := by
  exact exists_closedBall_net_of_local_curvature_comparison_and_dimH (κ := 1) hcurves o
    zero_le_one le_rfl hR hε hn hdim hlocal

theorem exists_closedBall_net_of_intrinsic_local_comparison_and_dimH
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + η))
    (o : X) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    (hdim : dimH (ball o (256 * R)) ≤ n)
    (hlocal : ∀ p : ball o (256 * R), ∃ Ω : Set (ball o (256 * R)),
      @IsOpen (ball o (256 * R))
        (intrinsicBallMetricSpace hcurves o (by positivity : 0 < 256 * R)).toUniformSpace.toTopologicalSpace Ω ∧
      @fourPointComparison (ball o (256 * R))
        (intrinsicBallMetricSpace hcurves o (by positivity : 0 < 256 * R)) 1 Ω ∧ p ∈ Ω) :
    ∃ T : Finset X,
      T.card ≤ (1 + ⌈4 * (pairedChartDistortion n) ^ 2 * sqrt n * sinh (2 * R) / ε⌉₊) ^ n ∧
      (T : Set X) ⊆ closedBall o R ∧ ∀ x ∈ closedBall o R, ∃ y ∈ T, dist x y < ε := by
  apply exists_closedBall_net_of_local_curvature_comparison_and_dimH (κ := 1) hcurves o
    zero_le_one le_rfl hR hε hn hdim
  intro p hp
  exact (exists_local_fourPointComparison_intrinsicBall_iff hcurves o
    (by positivity : 0 < 256 * R) ⟨p, hp⟩).mp (hlocal ⟨p, hp⟩)

end DifferentialGeometry.Geometry.Comparison.Toponogov
