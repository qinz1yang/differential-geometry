module

public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Approximation.Trapezoid

@[expose] public section

noncomputable section

open MeasureTheory Set intervalIntegral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

namespace DifferentialGeometry.Analysis

theorem integral_le_of_weighted_sq_integral_le (R : ℝ → ℝ) {C A r L : ℝ}
    (hR : ContinuousOn R (Set.Icc 0 L)) (hr : 0 < r) (hL : 2 * r ≤ L)
    (hweighted : ∀ q : timeH1 ℝ L, q.toFun 0 = 0 → q.toFun L = 0 →
      (∫ t in (0 : ℝ)..L, q.toFun t ^ 2 * R t) ≤ C * ‖q.deriv‖ ^ 2)
    (hendpoint : ∀ t ∈ Set.Icc 0 L, t < r ∨ L - r < t → R t ≤ A) :
    (∫ t in (0 : ℝ)..L, R t) ≤ C * (2 / r) + A * (4 * r / 3) := by
  classical
  have hLpos : 0 < L := lt_of_lt_of_le (by linarith : 0 < 2 * r) hL
  have hL0 : (0 : ℝ) ≤ L := hLpos.le
  let q : timeH1 ℝ L := timeH1.trapezoid L r
  have hq0 : q.toFun 0 = 0 := by
    dsimp only [q]
    rw [timeH1.trapezoid_toFun_left hr hL ⟨le_rfl, hr.le⟩]
    simp only [zero_div]
  have hqL : q.toFun L = 0 := by
    dsimp only [q]
    rw [timeH1.trapezoid_toFun_right hr hL ⟨sub_le_self L hr.le, le_rfl⟩]
    simp only [sub_self, zero_div]
  have hRInt : IntervalIntegrable R volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hL0]
  have hWeighted :
      (∫ t in (0 : ℝ)..L, q.toFun t ^ 2 * R t) ≤
        C * (2 / r) := by
    have h := hweighted q hq0 hqL
    have hqnorm : ‖q.deriv‖ ^ 2 = 2 / r := timeH1.norm_deriv_trapezoid_sq hr hL
    simpa only [hqnorm] using h
  let defect : ℝ → ℝ := fun t ↦ 1 - q.toFun t ^ 2
  have hDefectCont : ContinuousOn defect (Icc (0 : ℝ) L) :=
    continuousOn_const.sub (q.continuousOn_toFun.pow 2)
  have hDefectRInt : IntervalIntegrable (fun t ↦ defect t * R t) volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hL0]
    exact hDefectCont.mul hR
  have hDefectInt : IntervalIntegrable defect volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hL0]
  have hDefectBound :
      (∫ t in (0 : ℝ)..L, defect t * R t) ≤
        A * (4 * r / 3) := by
    have hpoint : ∀ᵐ t ∂(volume.restrict (uIoc (0 : ℝ) L)),
        defect t * R t ≤ A * defect t := by
      have hmem : ∀ᵐ t ∂(volume.restrict (uIoc (0 : ℝ) L)),
          t ∈ Ioo (0 : ℝ) L := by
        rw [uIoc_of_le hL0, ← restrict_Ioo_eq_restrict_Ioc]
        exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [hmem] with t ht
      have htIcc : t ∈ Icc (0 : ℝ) L := ⟨ht.1.le, ht.2.le⟩
      by_cases hleft : t < r
      · have hRt : R t ≤ A := hendpoint t htIcc (Or.inl hleft)
        have hq : q.toFun t = t / r :=
          timeH1.trapezoid_toFun_left hr hL ⟨ht.1.le, hleft.le⟩
        have hd : 0 ≤ defect t := by
          dsimp only [defect]
          rw [hq]
          have hnonneg : 0 ≤ t / r := div_nonneg ht.1.le hr.le
          have hone : t / r ≤ 1 := (div_le_one hr).2 hleft.le
          nlinarith
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left hRt hd
      · by_cases hright : L - r < t
        · have hRt : R t ≤ A := hendpoint t htIcc (Or.inr hright)
          have hq : q.toFun t = (L - t) / r :=
            timeH1.trapezoid_toFun_right hr hL ⟨hright.le, ht.2.le⟩
          have hd : 0 ≤ defect t := by
            dsimp only [defect]
            rw [hq]
            have hnonneg : 0 ≤ (L - t) / r := div_nonneg (sub_nonneg.mpr ht.2.le) hr.le
            have hone : (L - t) / r ≤ 1 := (div_le_one hr).2 (by linarith)
            nlinarith
          simpa only [mul_comm] using mul_le_mul_of_nonneg_left hRt hd
        · have hq : q.toFun t = 1 :=
            timeH1.trapezoid_toFun_mid hr ⟨le_of_not_gt hleft, le_of_not_gt hright⟩
          simp only [defect, hq, one_pow, sub_self, zero_mul, mul_zero]
          exact le_rfl
    calc
      (∫ t in (0 : ℝ)..L, defect t * R t) ≤
          ∫ t in (0 : ℝ)..L, A * defect t :=
        intervalIntegral.integral_mono_ae_restrict hL0 hDefectRInt
          (hDefectInt.const_mul A) (by
            simpa only [uIoc_of_le hL0, restrict_Ioc_eq_restrict_Icc,
              Filter.EventuallyLE] using hpoint)
      _ = A * (∫ t in (0 : ℝ)..L, defect t) := by
        rw [intervalIntegral.integral_const_mul]
      _ = A * (4 * r / 3) := by
        rw [show (∫ t in (0 : ℝ)..L, defect t) = 4 * r / 3 by
          exact timeH1.integral_one_sub_trapezoid_sq hr hL]
  have hSplit :
      (∫ t in (0 : ℝ)..L, R t) =
        (∫ t in (0 : ℝ)..L, q.toFun t ^ 2 * R t) +
          ∫ t in (0 : ℝ)..L, defect t * R t := by
    have hWeightedInt : IntervalIntegrable
        (fun t ↦ q.toFun t ^ 2 * R t) volume 0 L := by
      have hqCont : ContinuousOn (fun t ↦ q.toFun t ^ 2)
          (uIcc (0 : ℝ) L) := by
        rw [uIcc_of_le hL0]
        exact q.continuousOn_toFun.pow 2
      simpa only [mul_comm] using
        hRInt.mul_continuousOn hqCont
    rw [← intervalIntegral.integral_add hWeightedInt hDefectRInt]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [defect]
    ring
  rw [hSplit]
  linarith

end DifferentialGeometry.Analysis

end
