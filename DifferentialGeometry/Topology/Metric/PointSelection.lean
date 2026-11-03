module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.Compact

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Topology.PointSelection

open Set

private theorem one_sub_inv_sqrt_two_bounds :
    0 < 1 - 1 / Real.sqrt 2 ∧ 1 - 1 / Real.sqrt 2 < 1 ∧
      (1 - (1 - 1 / Real.sqrt 2)) ^ 2 = 1 / 2 := by
  have hroot : 0 < Real.sqrt 2 := zero_lt_one.trans Real.one_lt_sqrt_two
  refine ⟨sub_pos.mpr ((div_lt_one hroot).2 Real.one_lt_sqrt_two), ?_, ?_⟩
  · linarith [one_div_pos.mpr hroot]
  · have heq : 1 - (1 - 1 / Real.sqrt 2) = 1 / Real.sqrt 2 := by ring
    rw [heq, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem exists_continuous_ball_growth_le_two {X : Type*} [MetricSpace X] [ProperSpace X]
    (f : X → ℝ) (hf : Continuous f) (p q : X) {D : ℝ} (hD : 0 ≤ D)
    (hq : dist p q < D) (hfq : 0 < f q) :
    ∃ w : X,
      let sigma := D + 1 - dist p w
      let s := (1 - 1 / Real.sqrt 2) * sigma
      dist p w < D + 1 ∧ 0 < sigma ∧ 0 < s ∧ 0 < f w ∧
        (1 - 1 / Real.sqrt 2) ^ 2 * f q ≤ f w * s ^ 2 ∧
        ∀ z : X, dist w z < s → f z ≤ 2 * f w := by
  let eta : ℝ := 1 - 1 / Real.sqrt 2
  obtain ⟨heta_pos, heta_lt, heta_square⟩ := one_sub_inv_sqrt_two_bounds
  change 0 < eta at heta_pos
  change eta < 1 at heta_lt
  change (1 - eta) ^ 2 = 1 / 2 at heta_square
  let F : X → ℝ := fun z => f z * (D + 1 - dist p z) ^ 2
  have hF : Continuous F :=
    hf.mul ((continuous_const.sub (continuous_const.dist continuous_id)).pow 2)
  have hRpos : 0 < D + 1 := by linarith only [hD]
  obtain ⟨w, hw, hmax⟩ := (isCompact_closedBall p (D + 1)).exists_isMaxOn
    ⟨p, by simpa only [Metric.mem_closedBall, dist_self] using hRpos.le⟩
    hF.continuousOn
  let sigma : ℝ := D + 1 - dist p w
  have hwle : dist p w ≤ D + 1 := by
    simpa only [Metric.mem_closedBall, dist_comm] using hw
  have hsigma_nonneg : 0 ≤ sigma := sub_nonneg.mpr hwle
  have hqball : q ∈ Metric.closedBall p (D + 1) := by
    rw [Metric.mem_closedBall, dist_comm]
    linarith
  have hqslack : 1 ≤ D + 1 - dist p q := by linarith
  have hqslack_square : 1 ≤ (D + 1 - dist p q) ^ 2 := by
    nlinarith only [mul_self_le_mul_self zero_le_one hqslack]
  have hweight : f q ≤ f w * sigma ^ 2 := by
    have hmaxq : F q ≤ F w := hmax hqball
    exact (le_mul_of_one_le_right hfq.le hqslack_square).trans hmaxq
  have hsigma_pos : 0 < sigma := by
    by_contra hn
    have hz : sigma = 0 := le_antisymm (le_of_not_gt hn) hsigma_nonneg
    rw [hz, zero_pow (by decide), mul_zero] at hweight
    exact (not_le_of_gt hfq) hweight
  have hfw : 0 < f w :=
    (mul_pos_iff_of_pos_right (sq_pos_of_pos hsigma_pos)).mp (hfq.trans_le hweight)
  have hwinside : dist p w < D + 1 := sub_pos.mp hsigma_pos
  have hwidentity : dist p w + sigma = D + 1 := by
    dsimp only [sigma]
    ring
  refine ⟨w, hwinside, hsigma_pos, mul_pos heta_pos hsigma_pos, hfw, ?_, ?_⟩
  · calc
      eta ^ 2 * f q ≤ eta ^ 2 * (f w * sigma ^ 2) :=
        mul_le_mul_of_nonneg_left hweight (sq_nonneg eta)
      _ = f w * (eta * sigma) ^ 2 := by ring
  · intro z hz
    change dist w z < eta * sigma at hz
    by_cases hfz : 0 ≤ f z
    · have htri := dist_triangle p w z
      have hslack : (1 - eta) * sigma ≤ D + 1 - dist p z := by
        nlinarith only [htri, hz, hwidentity]
      have hslack_pos : 0 < (1 - eta) * sigma :=
        mul_pos (sub_pos.mpr heta_lt) hsigma_pos
      have hzball : z ∈ Metric.closedBall p (D + 1) := by
        rw [Metric.mem_closedBall, dist_comm]
        linarith only [hslack, hslack_pos]
      have hsquare : ((1 - eta) * sigma) ^ 2 ≤ (D + 1 - dist p z) ^ 2 := by
        nlinarith only [mul_self_le_mul_self hslack_pos.le hslack]
      rw [mul_pow, heta_square] at hsquare
      have hmaxz : f z * (D + 1 - dist p z) ^ 2 ≤ f w * sigma ^ 2 := hmax hzball
      have hprod := mul_le_mul_of_nonneg_left hsquare hfz
      apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hsigma_pos)).mp
      nlinarith only [hmaxz, hprod]
    · exact (lt_of_not_ge hfz).le.trans (by linarith only [hfw])

end DifferentialGeometry.Topology.PointSelection
