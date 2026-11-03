module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem sub_le_two_mul_sqrt_sub_sqrt_of_slope_bound
    {a t b C : ℝ} (hat : a < t) (htb : t ≤ b) (hC : 0 ≤ C)
    (d : ℝ → ℝ)
    (hstep : ∀ u ∈ Icc t b, ∀ v ∈ Icc t b, u ≤ v →
      0 ≤ d u - d v ∧ d u - d v ≤ C / Real.sqrt (u - a) * (v - u)) :
    0 ≤ d t - d b ∧
      d t - d b ≤ 2 * C * (Real.sqrt (b - a) - Real.sqrt (t - a)) := by
  have hroot : 0 < Real.sqrt (t - a) := Real.sqrt_pos.mpr (sub_pos.mpr hat)
  have hLip : LipschitzOnWith ⟨C / Real.sqrt (t - a), div_nonneg hC hroot.le⟩ d (Icc t b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    have hbound (u : ℝ) (hu : u ∈ Icc t b) (v : ℝ) (hv : v ∈ Icc t b) (huv : u ≤ v) :
        |d u - d v| ≤ C / Real.sqrt (t - a) * |u - v| := by
      have hh := hstep u hu v hv huv
      rw [abs_of_nonneg hh.1, abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
      exact hh.2.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hC hroot
          (Real.sqrt_le_sqrt (sub_le_sub_right hu.1 a))) (sub_nonneg.mpr huv))
    change |d u - d v| ≤ (C / Real.sqrt (t - a)) * |u - v|
    rcases le_total u v with huv | hvu
    · simpa only [Real.dist_eq, NNReal.coe_mk] using hbound u hu v hv huv
    · simpa only [Real.dist_eq, NNReal.coe_mk, abs_sub_comm] using hbound v hv u hu hvu
  let f := fun r => -d r
  let B := fun r => -d t + 2 * C * (Real.sqrt (r - a) - Real.sqrt (t - a))
  let B' := fun r => C / Real.sqrt (r - a)
  have hf : ContinuousOn f (Icc t b) := hLip.continuousOn.neg
  have hB : ContinuousOn B (Icc t b) := by fun_prop
  have hderiv (r : ℝ) (hr : r ∈ Ico t b) : HasDerivWithinAt B (B' r) (Ici r) r := by
    have hpos : 0 < r - a := sub_pos.mpr (hat.trans_le hr.1)
    have h := (((hasDerivAt_id r).sub_const a).sqrt hpos.ne').sub_const (Real.sqrt (t - a))
    have hd := (h.const_mul (2 * C)).const_add (-d t)
    change HasDerivWithinAt (fun r => -d t + 2 * C *
      (Real.sqrt (r - a) - Real.sqrt (t - a))) (C / Real.sqrt (r - a)) (Ici r) r
    convert! hd.hasDerivWithinAt using 1
    simp only [id_eq]
    ring
  have hbound : ∀ r ∈ Ico t b, ∀ z, B' r < z → ∃ᶠ q in 𝓝[>] r, slope f r q < z := by
    intro r hr z hz
    have hnear : ∀ᶠ q in 𝓝[>] r, q ∈ Ioc r b := Ioc_mem_nhdsGT hr.2
    apply Filter.Eventually.frequently
    filter_upwards [hnear] with q hq
    have hh := (hstep r ⟨hr.1, hr.2.le⟩ q ⟨hr.1.trans hq.1.le, hq.2⟩ hq.1.le).2
    have hslope : slope f r q ≤ B' r := by
      rw [slope_def_field]
      dsimp [f, B']
      apply (div_le_iff₀ (sub_pos.mpr hq.1)).mpr
      linarith
    exact hslope.trans_lt hz
  have hb := image_le_of_liminf_slope_right_le_deriv_boundary hf
    (by dsimp [f, B]; simp) hB hderiv hbound (right_mem_Icc.mpr htb)
  refine ⟨(hstep t ⟨le_rfl, htb⟩ b ⟨htb, le_rfl⟩ htb).1, ?_⟩
  dsimp [f, B] at hb
  linarith

end DifferentialGeometry.Analysis
