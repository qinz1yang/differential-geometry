module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Approximation.Tent

@[expose] public section

section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev.timeH1

noncomputable def trapezoid (L r : ℝ) : timeH1 ℝ L :=
  ((L - r) / L) • (tent L r (1 : ℝ) + tent L (L - r) (1 : ℝ))

theorem trapezoid_toFun_left {L r t : ℝ} (hr : 0 < r) (hL : 2 * r ≤ L)
    (ht : t ∈ Icc (0 : ℝ) r) :
    (trapezoid L r).toFun t = t / r := by
  have hLpos : 0 < L := lt_of_lt_of_le (by linarith : 0 < 2 * r) hL
  have hrL : r < L := by linarith
  have hrLr : r ≤ L - r := by linarith
  have hLrL : L - r < L := by linarith
  have htL : t ∈ Icc (0 : ℝ) L := ⟨ht.1, ht.2.trans hrL.le⟩
  have htLr : t ∈ Icc (0 : ℝ) (L - r) := ⟨ht.1, ht.2.trans hrLr⟩
  rw [trapezoid, toFun_smul _ _ htL, toFun_add _ _ htL,
    tent_toFun_left (1 : ℝ) hrL ht,
    tent_toFun_left (1 : ℝ) hLrL htLr]
  simp only [smul_eq_mul, mul_one]
  field_simp [hLpos.ne', hr.ne', sub_ne_zero.mpr hrL.ne']
  ring

theorem trapezoid_toFun_mid {L r t : ℝ} (hr : 0 < r)
    (ht : t ∈ Icc r (L - r)) :
    (trapezoid L r).toFun t = 1 := by
  have hL : 2 * r ≤ L := by linarith [ht.1, ht.2]
  have hLpos : 0 < L := lt_of_lt_of_le (by linarith : 0 < 2 * r) hL
  have hrL : r < L := by linarith
  have hLrpos : 0 < L - r := sub_pos.mpr hrL
  have hLrL : L - r < L := by linarith
  have htL : t ∈ Icc (0 : ℝ) L :=
    ⟨hr.le.trans ht.1, ht.2.trans hLrL.le⟩
  have htrL : t ∈ Icc r L := ⟨ht.1, ht.2.trans hLrL.le⟩
  have htLr : t ∈ Icc (0 : ℝ) (L - r) := ⟨hr.le.trans ht.1, ht.2⟩
  rw [trapezoid, toFun_smul _ _ htL, toFun_add _ _ htL,
    tent_toFun_right (1 : ℝ) hr hrL htrL,
    tent_toFun_left (1 : ℝ) hLrL htLr]
  simp only [smul_eq_mul, mul_one]
  field_simp [hLpos.ne', hLrpos.ne']
  ring

theorem trapezoid_toFun_right {L r t : ℝ} (hr : 0 < r) (hL : 2 * r ≤ L)
    (ht : t ∈ Icc (L - r) L) :
    (trapezoid L r).toFun t = (L - t) / r := by
  have hLpos : 0 < L := lt_of_lt_of_le (by linarith : 0 < 2 * r) hL
  have hrL : r < L := by linarith
  have hLrpos : 0 < L - r := sub_pos.mpr hrL
  have hrLr : r ≤ L - r := by linarith
  have htL : t ∈ Icc (0 : ℝ) L :=
    ⟨hr.le.trans (hrLr.trans ht.1), ht.2⟩
  have htrL : t ∈ Icc r L := ⟨hrLr.trans ht.1, ht.2⟩
  rw [trapezoid, toFun_smul _ _ htL, toFun_add _ _ htL,
    tent_toFun_right (1 : ℝ) hr hrL htrL,
    tent_toFun_right (1 : ℝ) hLrpos (by linarith) ht]
  simp only [smul_eq_mul, mul_one]
  field_simp [hLpos.ne', hr.ne', hLrpos.ne']
  ring

private theorem trapezoid_deriv_left {L r : ℝ} (hr : 0 < r) (hL : 2 * r ≤ L) :
    (trapezoid L r).deriv =ᵐ[volume.restrict (Icc (0 : ℝ) r)]
      fun _ => 1 / r := by
  have hLpos : 0 < L := lt_of_lt_of_le (by linarith : 0 < 2 * r) hL
  have hrL : r < L := by linarith
  have hrLr : r ≤ L - r := by linarith
  have hLrL : L - r < L := by linarith
  have hle : volume.restrict (Icc (0 : ℝ) r) ≤ timeMeasure L := by
    unfold timeMeasure
    exact Measure.restrict_mono (Icc_subset_Icc le_rfl hrL.le) le_rfl
  have hleLr : volume.restrict (Icc (0 : ℝ) r) ≤
      volume.restrict (Icc (0 : ℝ) (L - r)) :=
    Measure.restrict_mono (Icc_subset_Icc le_rfl hrLr) le_rfl
  have h₁ := tent_deriv_left (T := L) (c := r) (1 : ℝ) hrL
  have h₂ := tent_deriv_left (T := L) (c := L - r) (1 : ℝ) hLrL
  rw [restrict_Ioo_eq_restrict_Icc] at h₁ h₂
  filter_upwards [
    (Lp.coeFn_smul ((L - r) / L)
      ((tent L r (1 : ℝ)).deriv +
        (tent L (L - r) (1 : ℝ)).deriv)).filter_mono
        (ae_mono hle),
    (Lp.coeFn_add (tent L r (1 : ℝ)).deriv
      (tent L (L - r) (1 : ℝ)).deriv).filter_mono (ae_mono hle),
    h₁, h₂.filter_mono (ae_mono hleLr)] with t hsmul hadd h₁t h₂t
  simp only [trapezoid, timeH1.deriv_smul, timeH1.deriv_add]
  rw [hsmul, Pi.smul_apply, hadd, Pi.add_apply, h₁t, h₂t]
  simp only [smul_eq_mul, mul_one]
  field_simp [hLpos.ne', hr.ne', sub_ne_zero.mpr hrL.ne']
  ring

private theorem trapezoid_deriv_mid {L r : ℝ} (hr : 0 < r) (hL : 2 * r ≤ L) :
    (trapezoid L r).deriv =ᵐ[volume.restrict (Icc r (L - r))]
      fun _ => 0 := by
  have hrL : r < L := by linarith
  have hrLr : r ≤ L - r := by linarith
  have hLrL : L - r < L := by linarith
  have hle : volume.restrict (Icc r (L - r)) ≤ timeMeasure L := by
    unfold timeMeasure
    exact Measure.restrict_mono
      (Icc_subset_Icc (by linarith : 0 ≤ r) hLrL.le) le_rfl
  have hleRight : volume.restrict (Icc r (L - r)) ≤
      volume.restrict (Icc r L) :=
    Measure.restrict_mono (Icc_subset_Icc le_rfl hLrL.le) le_rfl
  have hleLeft : volume.restrict (Icc r (L - r)) ≤
      volume.restrict (Icc (0 : ℝ) (L - r)) :=
    Measure.restrict_mono (Icc_subset_Icc hr.le le_rfl) le_rfl
  have h₁ := tent_deriv_right (T := L) (c := r) (1 : ℝ) hr
  have h₂ := tent_deriv_left (T := L) (c := L - r) (1 : ℝ) hLrL
  rw [restrict_Ioo_eq_restrict_Icc] at h₁ h₂
  filter_upwards [
    (Lp.coeFn_smul ((L - r) / L)
      ((tent L r (1 : ℝ)).deriv +
        (tent L (L - r) (1 : ℝ)).deriv)).filter_mono
        (ae_mono hle),
    (Lp.coeFn_add (tent L r (1 : ℝ)).deriv
      (tent L (L - r) (1 : ℝ)).deriv).filter_mono (ae_mono hle),
    h₁.filter_mono (ae_mono hleRight), h₂.filter_mono (ae_mono hleLeft)]
      with t hsmul hadd h₁t h₂t
  simp only [trapezoid, timeH1.deriv_smul, timeH1.deriv_add]
  rw [hsmul, Pi.smul_apply, hadd, Pi.add_apply, h₁t, h₂t]
  simp only [smul_eq_mul, mul_one]
  ring

private theorem trapezoid_deriv_right {L r : ℝ} (hr : 0 < r) (hL : 2 * r ≤ L) :
    (trapezoid L r).deriv =ᵐ[volume.restrict (Icc (L - r) L)]
      fun _ => -(1 / r) := by
  have hLpos : 0 < L := lt_of_lt_of_le (by linarith : 0 < 2 * r) hL
  have hrL : r < L := by linarith
  have hLrpos : 0 < L - r := sub_pos.mpr hrL
  have hrLr : r ≤ L - r := by linarith
  have hle : volume.restrict (Icc (L - r) L) ≤ timeMeasure L := by
    unfold timeMeasure
    exact Measure.restrict_mono
      (Icc_subset_Icc (sub_nonneg.mpr hrL.le) le_rfl) le_rfl
  have hleR : volume.restrict (Icc (L - r) L) ≤
      volume.restrict (Icc r L) :=
    Measure.restrict_mono (Icc_subset_Icc hrLr le_rfl) le_rfl
  have h₁ := tent_deriv_right (T := L) (c := r) (1 : ℝ) hr
  have h₂ := tent_deriv_right (T := L) (c := L - r) (1 : ℝ) hLrpos
  rw [restrict_Ioo_eq_restrict_Icc] at h₁ h₂
  filter_upwards [
    (Lp.coeFn_smul ((L - r) / L)
      ((tent L r (1 : ℝ)).deriv +
        (tent L (L - r) (1 : ℝ)).deriv)).filter_mono
        (ae_mono hle),
    (Lp.coeFn_add (tent L r (1 : ℝ)).deriv
      (tent L (L - r) (1 : ℝ)).deriv).filter_mono (ae_mono hle),
    h₁.filter_mono (ae_mono hleR), h₂] with t hsmul hadd h₁t h₂t
  simp only [trapezoid, timeH1.deriv_smul, timeH1.deriv_add]
  rw [hsmul, Pi.smul_apply, hadd, Pi.add_apply, h₁t, h₂t]
  simp only [smul_eq_mul, mul_one, sub_sub_cancel]
  field_simp [hLpos.ne', hr.ne', hLrpos.ne']
  ring

theorem norm_deriv_trapezoid_sq {L r : ℝ} (hr : 0 < r) (hL : 2 * r ≤ L) :
    ‖(trapezoid L r).deriv‖ ^ 2 = 2 / r := by
  have hLpos : 0 < L := lt_of_lt_of_le (by linarith : 0 < 2 * r) hL
  have hrL : r < L := by linarith
  have hrLr : r ≤ L - r := by linarith
  have hLrL : L - r < L := by linarith
  let F : ℝ → ℝ := fun t => ‖(trapezoid L r).deriv t‖ ^ 2
  have hfull : IntervalIntegrable F volume (0 : ℝ) L := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hLpos.le]
    exact (Lp.memLp (trapezoid L r).deriv).integrable_norm_pow (by norm_num)
  have hleftInt : IntervalIntegrable F volume (0 : ℝ) r :=
    hfull.mono_set (by
      rw [uIcc_of_le hr.le, uIcc_of_le hLpos.le]
      exact Icc_subset_Icc le_rfl hrL.le)
  have hmidInt : IntervalIntegrable F volume r (L - r) :=
    hfull.mono_set (by
      rw [uIcc_of_le hrLr, uIcc_of_le hLpos.le]
      exact Icc_subset_Icc hr.le hLrL.le)
  have hrightInt : IntervalIntegrable F volume (L - r) L :=
    hfull.mono_set (by
      rw [uIcc_of_le hLrL.le, uIcc_of_le hLpos.le]
      exact Icc_subset_Icc (sub_nonneg.mpr hrL.le) le_rfl)
  have hzeroMidInt : IntervalIntegrable F volume (0 : ℝ) (L - r) :=
    hfull.mono_set (by
      rw [uIcc_of_le (sub_nonneg.mpr hrL.le), uIcc_of_le hLpos.le]
      exact Icc_subset_Icc le_rfl hLrL.le)
  have hleft : (∫ t in (0 : ℝ)..r, F t) = 1 / r := by
    rw [show (∫ t in (0 : ℝ)..r, F t) = ∫ _t in (0 : ℝ)..r, (1 / r) ^ 2 by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le hr.le, restrict_Ioc_eq_restrict_Icc]
      filter_upwards [trapezoid_deriv_left hr hL] with t ht
      dsimp only [F]
      rw [ht, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hr)]
    ]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [hr.ne']
  have hmid : (∫ t in r..(L - r), F t) = 0 := by
    rw [show (∫ t in r..(L - r), F t) = ∫ _t in r..(L - r), (0 : ℝ) by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le hrLr, restrict_Ioc_eq_restrict_Icc]
      filter_upwards [trapezoid_deriv_mid hr hL] with t ht
      dsimp only [F]
      rw [ht, norm_zero]
      norm_num]
    simp only [intervalIntegral.integral_const, smul_zero]
  have hright : (∫ t in (L - r)..L, F t) = 1 / r := by
    rw [show (∫ t in (L - r)..L, F t) =
        ∫ _t in (L - r)..L, (1 / r) ^ 2 by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le hLrL.le, restrict_Ioc_eq_restrict_Icc]
      filter_upwards [trapezoid_deriv_right hr hL] with t ht
      dsimp only [F]
      rw [ht, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hr)]
    ]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hr.ne']
    ring
  rw [TimeSobolev.norm_sq_eq_integral, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hLpos.le]
  dsimp only [F] at hleftInt hmidInt hrightInt hzeroMidInt hleft hmid hright ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals hzeroMidInt hrightInt,
    ← intervalIntegral.integral_add_adjacent_intervals hleftInt hmidInt,
    hleft, hmid, hright]
  ring

theorem integral_one_sub_trapezoid_sq {L r : ℝ} (hr : 0 < r) (hL : 2 * r ≤ L) :
    (∫ t in (0 : ℝ)..L, 1 - (trapezoid L r).toFun t ^ 2) = 4 * r / 3 := by
  have hLpos : 0 < L := lt_of_lt_of_le (by linarith : 0 < 2 * r) hL
  have hrL : r < L := by linarith
  have hrLr : r ≤ L - r := by linarith
  have hLrL : L - r < L := by linarith
  let F : ℝ → ℝ := fun t => 1 - (trapezoid L r).toFun t ^ 2
  have hFcont : ContinuousOn F (Icc (0 : ℝ) L) :=
    continuousOn_const.sub ((trapezoid L r).continuousOn_toFun.pow 2)
  have hleftInt : IntervalIntegrable F volume (0 : ℝ) r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr.le]
    exact hFcont.mono (Icc_subset_Icc le_rfl hrL.le)
  have hmidInt : IntervalIntegrable F volume r (L - r) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hrLr]
    exact hFcont.mono (Icc_subset_Icc hr.le hLrL.le)
  have hrightInt : IntervalIntegrable F volume (L - r) L := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hLrL.le]
    exact hFcont.mono (Icc_subset_Icc (sub_nonneg.mpr hrL.le) le_rfl)
  have hzeroMidInt : IntervalIntegrable F volume (0 : ℝ) (L - r) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (sub_nonneg.mpr hrL.le)]
    exact hFcont.mono (Icc_subset_Icc le_rfl hLrL.le)
  have hbase : (∫ t in (0 : ℝ)..r, 1 - (t / r) ^ 2) = 2 * r / 3 := by
    have hone : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 r :=
      continuous_const.intervalIntegrable 0 r
    have hsq : IntervalIntegrable (fun t : ℝ => r⁻¹ ^ 2 * t ^ 2) volume 0 r :=
      ((continuous_const.pow 2).mul (continuous_id.pow 2)).intervalIntegrable 0 r
    rw [show (fun t : ℝ => 1 - (t / r) ^ 2) =
        fun t => 1 - r⁻¹ ^ 2 * t ^ 2 by
      funext t
      simp only [div_eq_mul_inv]
      ring]
    rw [intervalIntegral.integral_sub hone hsq,
      intervalIntegral.integral_const_mul, integral_pow]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    norm_num
    field_simp [hr.ne']
    ring
  have hleft : (∫ t in (0 : ℝ)..r, F t) = 2 * r / 3 := by
    rw [show (∫ t in (0 : ℝ)..r, F t) =
        ∫ t in (0 : ℝ)..r, 1 - (t / r) ^ 2 by
      apply intervalIntegral.integral_congr
      intro t ht
      exact congrArg (fun x : ℝ => 1 - x ^ 2)
        (trapezoid_toFun_left hr hL (by simpa only [uIcc_of_le hr.le] using ht))]
    exact hbase
  have hmid : (∫ t in r..(L - r), F t) = 0 := by
    rw [show (∫ t in r..(L - r), F t) = ∫ _t in r..(L - r), (0 : ℝ) by
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only [F]
      rw [trapezoid_toFun_mid hr (by simpa only [uIcc_of_le hrLr] using ht)]
      norm_num]
    simp only [intervalIntegral.integral_const, smul_zero]
  have hright : (∫ t in (L - r)..L, F t) = 2 * r / 3 := by
    rw [show (∫ t in (L - r)..L, F t) =
        ∫ t in (L - r)..L, 1 - ((L - t) / r) ^ 2 by
      apply intervalIntegral.integral_congr
      intro t ht
      exact congrArg (fun x : ℝ => 1 - x ^ 2)
        (trapezoid_toFun_right hr hL (by simpa only [uIcc_of_le hLrL.le] using ht))]
    have hreflect := intervalIntegral.integral_comp_sub_left
      (f := fun t : ℝ => 1 - (t / r) ^ 2)
      (a := L - r) (b := L) L
    simp only [sub_self, sub_sub_cancel] at hreflect
    exact hreflect.trans hbase
  dsimp only [F] at hleftInt hmidInt hrightInt hzeroMidInt ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals hzeroMidInt hrightInt,
    ← intervalIntegral.integral_add_adjacent_intervals hleftInt hmidInt,
    hleft, hmid, hright]
  ring

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev.timeH1
end
end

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
