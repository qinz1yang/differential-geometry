module

public import DifferentialGeometry.Analysis.Convex.Hyperbolic
public import DifferentialGeometry.Geometry.Comparison.EightFiniteDimensionalCovering
public import DifferentialGeometry.Geometry.Comparison.FourPoint
public import DifferentialGeometry.Geometry.Comparison.RescaleComparison
public import DifferentialGeometry.Geometry.Metric.Scaling.RescaleGeometry
public import DifferentialGeometry.Geometry.Metric.Scaling.RescaleLength
public import DifferentialGeometry.Topology.MetricSpace.RescaleNetBound

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

private theorem hyperbolic_cosine_ge_euclidean {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlower : |a - b| ≤ c) (hupper : c ≤ a + b) :
    (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) ≤
      (Real.cosh a * Real.cosh b - Real.cosh c) / (Real.sinh a * Real.sinh b) := by
  let v := (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b)
  have hv : v ∈ Icc (-1 : ℝ) 1 := comparison_cosine_mem_Icc ha hb hlower hupper
  have hc : 0 ≤ c := (abs_nonneg _).trans hlower
  have hconv := Real.convexOn_cosh_sqrt.2 (sq_nonneg (a - b)) (sq_nonneg (a + b))
    (show 0 ≤ (1 + v) / 2 by linarith [hv.1])
    (show 0 ≤ (1 - v) / 2 by linarith [hv.2])
    (show (1 + v) / 2 + (1 - v) / 2 = 1 by ring)
  simp only [smul_eq_mul] at hconv
  have harg : (1 + v) / 2 * (a - b) ^ 2 + (1 - v) / 2 * (a + b) ^ 2 = c ^ 2 := by
    dsimp [v]
    field_simp
    ring
  rw [harg, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
    abs_of_nonneg hc, Real.cosh_abs, Real.cosh_abs, Real.cosh_sub, Real.cosh_add] at hconv
  have hden : 0 < Real.sinh a * Real.sinh b :=
    mul_pos (Real.sinh_pos_iff.mpr ha) (Real.sinh_pos_iff.mpr hb)
  change v ≤ _
  rw [le_div_iff₀ hden]
  nlinarith

theorem comparisonAngleNegCurvature_le_comparisonAngle {κ a b c : ℝ}
    (hκ : 0 ≤ κ) (ha : 0 < a) (hb : 0 < b)
    (hlower : |a - b| ≤ c) (hupper : c ≤ a + b) :
    comparisonAngleNegCurvature κ a b c ≤ comparisonAngle a b c := by
  by_cases hk : κ = 0
  · simp [hk]
  have hs : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (lt_of_le_of_ne hκ (Ne.symm hk))
  have hlo : |Real.sqrt κ * a - Real.sqrt κ * b| ≤ Real.sqrt κ * c := by
    rw [← mul_sub, abs_mul, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left hlower hs.le
  have hup : Real.sqrt κ * c ≤ Real.sqrt κ * a + Real.sqrt κ * b := by
    simpa [mul_add] using mul_le_mul_of_nonneg_left hupper hs.le
  have hcos := hyperbolic_cosine_ge_euclidean (mul_pos hs ha) (mul_pos hs hb) hlo hup
  have hangle := Real.arccos_le_arccos hcos
  change Real.arccos _ ≤ comparisonAngle (Real.sqrt κ * a) (Real.sqrt κ * b)
    (Real.sqrt κ * c) at hangle
  rw [comparisonAngle_scale a b c hs] at hangle
  simpa only [comparisonAngleNegCurvature, ite_eq_right hk] using hangle

theorem fourPointComparison.of_zero {X : Type*} [MetricSpace X] {s : Set X}
    (h : fourPointComparison 0 s) {κ : ℝ} (hκ : 0 ≤ κ) : fourPointComparison κ s := by
  intro x hx a ha b hb c hc hax hbx hcx
  have hangle (u v : X) (hu : u ≠ x) (hv : v ≠ x) :
      comparisonAngleNegCurvature κ (dist x u) (dist x v) (dist u v) ≤
        comparisonAngle (dist x u) (dist x v) (dist u v) := by
    apply comparisonAngleNegCurvature_le_comparisonAngle hκ
      (dist_pos.mpr hu.symm) (dist_pos.mpr hv.symm)
    · simpa only [dist_comm x u, dist_comm x v] using abs_dist_sub_le u v x
    · simpa only [dist_comm u x] using dist_triangle u x v
  have hh := h x hx a ha b hb c hc hax hbx hcx
  simp only [comparisonAngleNegCurvature_zero] at hh
  linarith [hangle a b hax hbx, hangle b c hbx hcx, hangle c a hcx hax]

end DifferentialGeometry.Geometry.Comparison.Toponogov

section

set_option autoImplicit false

open Set Metric Real

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_closedBall_net_of_bounded_eight_local_curvature_and_dimH
    {X : Type*} [m : MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + η))
    (o : X) {κ R ε : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hR : 0 < R) (hε : 0 < ε)
    {n : ℕ} (hn : 1 ≤ n) (hdim : dimH (ball o (8 * R)) ≤ n)
    (hlocal : ∀ z ∈ ball o (8 * R),
      ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison κ Ω ∧ z ∈ Ω) :
    ∃ T : Finset X,
      T.card ≤ (1 + ⌈4 * (pairedChartDistortion n) ^ 2 * sqrt n * sinh (2 * R) / ε⌉₊) ^ n ∧
      (T : Set X) ⊆ closedBall o R ∧ ∀ x ∈ closedBall o R, ∃ y ∈ T, dist x y < ε := by
  rcases eq_or_lt_of_le hκ with hzero | hpos
  · have hk : κ = 0 := hzero.symm
    subst κ
    apply exists_closedBall_net_of_local_eight_comparison_and_dimH hcurves o hR hε hn hdim
    intro z hz
    obtain ⟨Ω, hΩ, hc, hp⟩ := hlocal z hz
    exact ⟨Ω, hΩ, hc.of_zero zero_le_one, hp⟩
  · let c := sqrt κ
    have hc : 0 < c := sqrt_pos.mpr hpos
    have hc1 : c ≤ 1 := sqrt_le_one.mpr hκ1
    let m' := m.rescale c hc
    have hcomplete : @CompleteSpace X m'.toUniformSpace :=
      (m.rescale_completeSpace_iff c hc).mpr inferInstance
    have hcurves' := @MetricSpace.rescale_arbitrarily_short_curves X m hcurves c hc
    have hball : @ball X m'.toPseudoMetricSpace o (8 * (c * R)) = @ball X m.toPseudoMetricSpace o (8 * R) := by
      rw [show 8 * (c * R) = c * (8 * R) by ring]
      exact m.rescale_ball c hc o (8 * R)
    have hdim' : @dimH X m'.toEMetricSpace (@ball X m'.toPseudoMetricSpace o (8 * (c * R))) ≤ n := by
      rw [hball, MetricSpace.rescale_dimH]
      exact hdim
    have hlocal' : ∀ z ∈ @ball X m'.toPseudoMetricSpace o (8 * (c * R)),
        ∃ Ω : Set X, @IsOpen X m'.toUniformSpace.toTopologicalSpace Ω ∧
          @fourPointComparison X m' 1 Ω ∧ z ∈ Ω := by
      rw [hball]
      intro z hz
      exact (@local_fourPointComparison_rescale_sqrt_iff X m κ hpos z).mpr (hlocal z hz)
    obtain ⟨T, hcard, hT, hnet⟩ := @exists_closedBall_net_of_local_eight_comparison_and_dimH X m'
      hcomplete (fun a b η hη => hcurves' a b hη) o (c * R) (c * ε)
      (mul_pos hc hR) (mul_pos hc hε) n hn hdim' hlocal'
    refine ⟨T, hcard.trans (chart_net_bound_rescale_le hR.le hε hc hc1), ?_, ?_⟩
    · rwa [m.rescale_closedBall c hc o R] at hT
    · intro x hx
      have hx' : x ∈ @closedBall X m'.toPseudoMetricSpace o (c * R) := by
        rwa [m.rescale_closedBall c hc o R]
      obtain ⟨y, hy, hxy⟩ := hnet x hx'
      exact ⟨y, hy, (mul_lt_mul_iff_right₀ hc).mp hxy⟩

theorem exists_closedBall_net_of_bounded_intrinsic_eight_local_curvature_and_dimH
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + η))
    (o : X) {κ R ε : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hR : 0 < R) (hε : 0 < ε)
    {n : ℕ} (hn : 1 ≤ n) (hdim : dimH (ball o (8 * R)) ≤ n)
    (hlocal : ∀ p : ball o (8 * R), ∃ Ω : Set (ball o (8 * R)),
      @IsOpen (ball o (8 * R))
        (intrinsicBallMetricSpace hcurves o (by positivity : 0 < 8 * R)).toUniformSpace.toTopologicalSpace Ω ∧
      @fourPointComparison (ball o (8 * R))
        (intrinsicBallMetricSpace hcurves o (by positivity : 0 < 8 * R)) κ Ω ∧ p ∈ Ω) :
    ∃ T : Finset X,
      T.card ≤ (1 + ⌈4 * (pairedChartDistortion n) ^ 2 * sqrt n * sinh (2 * R) / ε⌉₊) ^ n ∧
      (T : Set X) ⊆ closedBall o R ∧ ∀ x ∈ closedBall o R, ∃ y ∈ T, dist x y < ε := by
  apply exists_closedBall_net_of_bounded_eight_local_curvature_and_dimH hcurves o hκ hκ1 hR hε hn hdim
  intro p hp
  exact (exists_local_fourPointComparison_intrinsicBall_iff hcurves o
    (by positivity : 0 < 8 * R) ⟨p, hp⟩).mp (hlocal ⟨p, hp⟩)

end DifferentialGeometry.Geometry.Comparison.Toponogov

end
