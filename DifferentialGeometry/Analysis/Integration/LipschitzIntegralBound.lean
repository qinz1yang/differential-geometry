module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace DifferentialGeometry.Analysis

theorem le_of_sub_le_integral_mul {u v : ℝ → ℝ} {a b K ell lam : ℝ}
    (hab : a < b) (hK : 0 < K) (hell : 0 < ell)
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hv0 : ∀ x ∈ Icc a b, 0 ≤ v x) (hu0 : ∀ x ∈ Icc a b, 0 ≤ u x)
    (hslope : ∀ x ∈ Icc a b, u a - K * ∫ z in a..x, v z ≤ u x)
    (hmass : ∫ z in a..b, u z * v z = lam)
    (hlen : ell ≤ ∫ z in a..b, v z) :
    u a ≤ 2 * lam / ell + 2 * Real.sqrt (K * lam) := by
  have hab' : a ≤ b := hab.le
  have hlam : 0 ≤ lam := by
    rw [← hmass]
    exact intervalIntegral.integral_nonneg hab' fun z hz =>
      mul_nonneg (hu0 z hz) (hv0 z hz)
  have hLu : uIcc a b = Icc a b := uIcc_of_le hab'
  have hvcont' : ContinuousOn v (uIcc a b) := by rw [hLu]; exact hv
  have hucont' : ContinuousOn u (uIcc a b) := by rw [hLu]; exact hu
  have hLint : IntervalIntegrable v volume a b := hvcont'.intervalIntegrable
  have hFc : ContinuousOn (fun x => ∫ z in a..x, v z) (Icc a b) := by
    rw [← hLu]
    exact intervalIntegral.continuousOn_primitive_interval' hLint left_mem_uIcc
  rcases le_or_gt (u a) 0 with hm | hm
  · have h1 : 0 ≤ 2 * lam / ell := by positivity
    have h2 : 0 ≤ 2 * Real.sqrt (K * lam) := by
      have : 0 ≤ K * lam := mul_nonneg hK.le hlam
      positivity
    linarith
  set L := ∫ z in a..b, v z with hLdef
  have hLpos : 0 < L := lt_of_lt_of_le hell hlen
  have hmem : min L (u a / (2 * K)) ∈
      Icc ((fun x => ∫ z in a..x, v z) a) ((fun x => ∫ z in a..x, v z) b) := by
    have h0 : (fun x => ∫ z in a..x, v z) a = 0 := intervalIntegral.integral_same
    have h1 : (fun x => ∫ z in a..x, v z) b = L := rfl
    rw [h0, h1]
    exact ⟨le_min hLpos.le (by positivity), min_le_left _ _⟩
  obtain ⟨xi, hxi, hxieq⟩ := intermediate_value_Icc hab' hFc hmem
  have hxieq' : (∫ w in a..xi, v w) = min L (u a / (2 * K)) := hxieq
  have hxi1 : a ≤ xi := hxi.1
  have hxi2 : xi ≤ b := hxi.2
  have hsub : Icc a xi ⊆ Icc a b := Icc_subset_Icc le_rfl hxi2
  have hmono : ∀ (f : ℝ → ℝ), ContinuousOn f (Icc a b) →
      IntervalIntegrable f volume a xi := by
    intro f hf
    have : ContinuousOn f (uIcc a xi) := by rw [uIcc_of_le hxi1]; exact hf.mono hsub
    exact this.intervalIntegrable
  have hFmono : ∀ z ∈ Icc a xi, (∫ w in a..z, v w) ≤ min L (u a / (2 * K)) := by
    intro z hz
    have hle : (∫ w in a..z, v w) ≤ ∫ w in a..xi, v w :=
      intervalIntegral.integral_mono_interval le_rfl hz.1 hz.2
        ((ae_restrict_iff' measurableSet_Ioc).mpr
          (ae_of_all _ (fun w hw => hv0 w ⟨hw.1.le, hw.2.trans hxi2⟩)))
        (hmono v hv)
    rw [hxieq'] at hle
    exact hle
  have hpt : ∀ z ∈ Icc a xi, u a - K * min L (u a / (2 * K)) ≤ u z := by
    intro z hz
    have h := hslope z (hsub hz)
    have h2 : K * (∫ w in a..z, v w) ≤ K * min L (u a / (2 * K)) :=
      mul_le_mul_of_nonneg_left (hFmono z hz) hK.le
    linarith
  have hhalf : u a / 2 ≤ u a - K * min L (u a / (2 * K)) := by
    have hq := min_le_right L (u a / (2 * K))
    have h2K : (0 : ℝ) < 2 * K := by positivity
    have h1 : min L (u a / (2 * K)) * (2 * K) ≤ u a := by
      calc min L (u a / (2 * K)) * (2 * K) ≤ (u a / (2 * K)) * (2 * K) :=
            mul_le_mul_of_nonneg_right hq h2K.le
        _ = u a := by field_simp
    nlinarith [h1]
  have hint_uv : IntervalIntegrable (fun z => u z * v z) volume a xi :=
    hmono _ (hu.mul hv)
  have hint_tail : IntervalIntegrable (fun z => u z * v z) volume xi b := by
    have hsub' : Icc xi b ⊆ Icc a b := Icc_subset_Icc hxi1 le_rfl
    have : ContinuousOn (fun z => u z * v z) (uIcc xi b) := by
      rw [uIcc_of_le hxi2]
      exact (hu.mul hv).mono hsub'
    exact this.intervalIntegrable
  have hsplit : (∫ z in a..xi, u z * v z) + (∫ z in xi..b, u z * v z) = lam := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint_uv hint_tail, hmass]
  have htail : 0 ≤ ∫ z in xi..b, u z * v z :=
    intervalIntegral.integral_nonneg hxi2 (fun z hz =>
      mul_nonneg (hu0 z (Icc_subset_Icc hxi1 le_rfl hz))
        (hv0 z (Icc_subset_Icc hxi1 le_rfl hz)))
  have hmain : (u a / 2) * min L (u a / (2 * K)) ≤ lam := by
    have hc : IntervalIntegrable (fun z => (u a - K * min L (u a / (2 * K))) * v z)
        volume a xi := hmono _ (continuousOn_const.mul hv)
    have hmono1 : (∫ z in a..xi, (u a - K * min L (u a / (2 * K))) * v z) ≤
        ∫ z in a..xi, u z * v z :=
      intervalIntegral.integral_mono_on hxi1 hc hint_uv
        (fun z hz => mul_le_mul_of_nonneg_right (hpt z hz) (hv0 z (hsub hz)))
    have hconst : (∫ z in a..xi, (u a - K * min L (u a / (2 * K))) * v z) =
        (u a - K * min L (u a / (2 * K))) * min L (u a / (2 * K)) := by
      rw [intervalIntegral.integral_const_mul, hxieq']
    have hstep : (u a - K * min L (u a / (2 * K))) * min L (u a / (2 * K)) ≤
        ∫ z in a..xi, u z * v z := by rw [← hconst]; exact hmono1
    have hfin : (∫ z in a..xi, u z * v z) ≤ lam := by linarith [hsplit, htail]
    nlinarith [hm, hhalf, hstep, hfin]
  rcases le_or_gt L (u a / (2 * K)) with hcase | hcase
  · have hq : min L (u a / (2 * K)) = L := min_eq_left hcase
    rw [hq] at hmain
    have hle1 : (u a / 2) * ell ≤ lam :=
      (mul_le_mul_of_nonneg_left hlen (by positivity)).trans hmain
    have hle2 : u a ≤ 2 * lam / ell := by
      rw [le_div_iff₀ hell]
      nlinarith
    have h2 : 0 ≤ 2 * Real.sqrt (K * lam) := by
      have : 0 ≤ K * lam := mul_nonneg hK.le hlam
      positivity
    linarith
  · have hq : min L (u a / (2 * K)) = u a / (2 * K) := min_eq_right hcase.le
    rw [hq] at hmain
    have hval : (u a / 2) * (u a / (2 * K)) = u a ^ 2 / (4 * K) := by
      field_simp
      ring
    have hfin : u a ^ 2 / (4 * K) ≤ lam := hval ▸ hmain
    have hsq : u a ^ 2 ≤ 4 * K * lam := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * K)] at hfin
      linarith
    have hroot : u a ≤ Real.sqrt (4 * K * lam) := by
      rw [← Real.sqrt_sq hm.le]
      exact Real.sqrt_le_sqrt hsq
    have hres : Real.sqrt (4 * K * lam) = 2 * Real.sqrt (K * lam) := by
      rw [show (4 : ℝ) * K * lam = 2 ^ 2 * (K * lam) by ring,
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 2),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hres] at hroot
    have hl : 0 ≤ 2 * lam / ell := by positivity
    linarith

end DifferentialGeometry.Analysis

end
