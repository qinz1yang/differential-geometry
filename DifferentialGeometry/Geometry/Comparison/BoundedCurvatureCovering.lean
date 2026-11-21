module

public import DifferentialGeometry.Geometry.Comparison.CurvatureWeakening
public import DifferentialGeometry.Geometry.Comparison.IntrinsicLocalComparison
public import DifferentialGeometry.Geometry.Comparison.LocalChartCovering
public import DifferentialGeometry.Geometry.Comparison.NearbyPairedChart
public import DifferentialGeometry.Geometry.Comparison.RescaleComparison
public import DifferentialGeometry.Geometry.Metric.Scaling.RescaleGeometry
public import DifferentialGeometry.Geometry.Metric.Scaling.RescaleLength
public import DifferentialGeometry.Topology.MetricSpace.ChartNetBound
public import DifferentialGeometry.Topology.MetricSpace.RescaleNetBound

@[expose] public section

set_option autoImplicit false

open Set Metric Real

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

private theorem exists_closedBall_net_of_local_unit_comparison_and_dimH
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
  classical
  rcases subsingleton_or_nontrivial X with hsub | hnontriv
  · refine ⟨{o}, ?_, ?_, ?_⟩
    · simp only [Finset.card_singleton]
      have hpos : 0 < (1 + ⌈4 * (pairedChartDistortion n) ^ 2 * sqrt n * sinh (2 * R) / ε⌉₊) ^ n :=
        pow_pos (by omega) _
      omega
    · intro x hx
      have hx' : x = o := Finset.mem_singleton.mp hx
      subst x
      simpa only [mem_closedBall, dist_self] using hR.le
    · intro x hx
      refine ⟨o, Finset.mem_singleton_self o, ?_⟩
      rw [Subsingleton.elim x o, dist_self]
      exact hε
  · let : LocallyCompactSpace (ball o (256 * R)) :=
      locallyCompactSpace_of_local_comparison_and_dimH hcurves isOpen_ball hdim hlocal
    have ho : o ∈ ball o (256 * R) := mem_ball_self (by positivity)
    obtain ⟨m, hm1, hmn, q, hq, a, _, r, hr, _, φ, _, hzero, hlo, hhi⟩ :=
      exists_centered_chart_near_of_local_comparison hcurves isOpen_ball hn hdim ho
        (hlocal o ho) (by positivity : 0 < R / 2)
    obtain ⟨T, hcard, hT, hnet⟩ := exists_closedBall_net_of_local_256_comparison_and_chart
      hcurves o hR hlocal hq.2 (by omega : 0 < m) (one_le_pairedChartDistortion hn)
      hr hε φ hzero hlo hhi
    exact ⟨T, hcard.trans (chart_net_bound_mono_dimension hmn hR.le hε), hT, hnet⟩

theorem exists_closedBall_net_of_local_curvature_comparison_and_dimH
    {X : Type*} [m : MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + η))
    (o : X) {κ R ε : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hR : 0 < R) (hε : 0 < ε)
    {n : ℕ} (hn : 1 ≤ n) (hdim : dimH (ball o (256 * R)) ≤ n)
    (hlocal : ∀ z ∈ ball o (256 * R),
      ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison κ Ω ∧ z ∈ Ω) :
    ∃ T : Finset X,
      T.card ≤ (1 + ⌈4 * (pairedChartDistortion n) ^ 2 * sqrt n * sinh (2 * R) / ε⌉₊) ^ n ∧
      (T : Set X) ⊆ closedBall o R ∧ ∀ x ∈ closedBall o R, ∃ y ∈ T, dist x y < ε := by
  rcases eq_or_lt_of_le hκ with hzero | hpos
  · have hk : κ = 0 := hzero.symm
    subst κ
    exact exists_closedBall_net_of_local_unit_comparison_and_dimH hcurves o hR hε hn hdim
      (fun z hz => by
        obtain ⟨Ω, hΩ, hc, hp⟩ := hlocal z hz
        exact ⟨Ω, hΩ, hc.of_zero zero_le_one, hp⟩)
  · let c := sqrt κ
    have hc : 0 < c := sqrt_pos.mpr hpos
    have hc1 : c ≤ 1 := sqrt_le_one.mpr hκ1
    let m' := m.rescale c hc
    have hcomplete : @CompleteSpace X m'.toUniformSpace :=
      (m.rescale_completeSpace_iff c hc).mpr inferInstance
    have hcurves' := @MetricSpace.rescale_arbitrarily_short_curves X m hcurves c hc
    have hball : @ball X m'.toPseudoMetricSpace o (256 * (c * R)) = @ball X m.toPseudoMetricSpace o (256 * R) := by
      rw [show 256 * (c * R) = c * (256 * R) by ring]
      exact m.rescale_ball c hc o (256 * R)
    have hdim' : @dimH X m'.toEMetricSpace (@ball X m'.toPseudoMetricSpace o (256 * (c * R))) ≤ n := by
      rw [hball, MetricSpace.rescale_dimH]
      exact hdim
    have hlocal' : ∀ z ∈ @ball X m'.toPseudoMetricSpace o (256 * (c * R)),
        ∃ Ω : Set X, @IsOpen X m'.toUniformSpace.toTopologicalSpace Ω ∧
          @fourPointComparison X m' 1 Ω ∧ z ∈ Ω := by
      rw [hball]
      intro z hz
      exact (@local_fourPointComparison_rescale_sqrt_iff X m κ hpos z).mpr (hlocal z hz)
    obtain ⟨T, hcard, hT, hnet⟩ := @exists_closedBall_net_of_local_unit_comparison_and_dimH X m'
      hcomplete (fun a b η hη => hcurves' a b hη) o (c * R) (c * ε)
      (mul_pos hc hR) (mul_pos hc hε) n hn hdim' hlocal'
    refine ⟨T, hcard.trans (chart_net_bound_rescale_le hR.le hε hc hc1), ?_, ?_⟩
    · rwa [m.rescale_closedBall c hc o R] at hT
    · intro x hx
      have hx' : x ∈ @closedBall X m'.toPseudoMetricSpace o (c * R) := by
        rwa [m.rescale_closedBall c hc o R]
      obtain ⟨y, hy, hxy⟩ := hnet x hx'
      exact ⟨y, hy, (mul_lt_mul_iff_right₀ hc).mp hxy⟩

end DifferentialGeometry.Geometry.Comparison.Toponogov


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
