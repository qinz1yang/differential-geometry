module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Trace.GreenLimit
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace DifferentialGeometry.Analysis

local notation "diskRegion" => regionBetween (fun x : ℝ => -Real.sqrt (1 - x ^ 2))
  (fun x : ℝ => Real.sqrt (1 - x ^ 2)) (Ioo (-1 : ℝ) 1)
local notation "μ" => volume.restrict diskRegion

private theorem diskRegion_subset_square :
    diskRegion ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  intro p hp
  have hroot : Real.sqrt (1 - p.1 ^ 2) ≤ 1 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num, by nlinarith [sq_nonneg p.1]⟩
  exact ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩

private instance diskRegion_finiteMeasure : IsFiniteMeasure μ :=
  isFiniteMeasure_restrict.mpr
    ((measure_mono diskRegion_subset_square).trans_lt
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne

private theorem memLp_diskRegion_of_continuous {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    MemLp g 2 μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hg.continuousOn
  apply MemLp.of_bound hg.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (measurableSet_regionBetween (by fun_prop) (by fun_prop)
    measurableSet_Ioo)] with p hp
  exact hC p (diskRegion_subset_square hp)

theorem memLp_fderiv_snd_diskRegion {K : ℝ≥0} {f : ℝ × ℝ → ℝ}
    (hf : LipschitzWith K f) : MemLp (fun p => fderiv ℝ f p (0, 1)) 2 μ := by
  apply MemLp.of_bound (measurable_fderiv_apply_const ℝ f (0, 1)).aestronglyMeasurable (K : ℝ)
  apply Eventually.of_forall
  intro p
  have h := (fderiv ℝ f p).le_opNorm (0, 1)
  have hn : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp
  rw [hn, mul_one] at h
  exact h.trans (norm_fderiv_le_of_lipschitz ℝ hf)

private theorem memLp_restrict_Ioo_of_continuousOn
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (-1 : ℝ) 1)) :
    MemLp h 2 (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  exact MemLp.of_bound ((hh.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hC x (Ioo_subset_Icc_self hx))

private theorem tendsto_eLpNorm_two_of_tendstoUniformlyOn_Icc
    {f : ℕ → ℝ → ℝ} {η : ℝ → ℝ}
    (hf : ∀ n, ContinuousOn (f n) (Icc (-1 : ℝ) 1))
    (h : TendstoUniformlyOn f η atTop (Icc (-1 : ℝ) 1)) :
    Tendsto (fun n => eLpNorm (fun x => f n x - η x) 2
      (volume.restrict (Ioo (-1 : ℝ) 1))) atTop (𝓝 0) := by
  have hη : ContinuousOn η (Icc (-1 : ℝ) 1) :=
    h.continuousOn (Frequently.of_forall hf)
  have hWtop : volume (Ioo (-1 : ℝ) 1) ^ (2 : ℝ≥0∞).toReal⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_Ioo_lt_top).ne
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεtop : ε = ∞
  · simp [hεtop]
  have hε0 : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  let W : ℝ≥0∞ := volume (Ioo (-1 : ℝ) 1) ^ (2 : ℝ≥0∞).toReal⁻¹
  let C : ℝ := ε.toReal / (W.toReal + 1)
  have hC0 : 0 < C := div_pos hε0 (by positivity)
  have hW0 : 0 ≤ W.toReal := by positivity
  have hCW : C * W.toReal < ε.toReal := by
    dsimp only [C]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hbound : W * ENNReal.ofReal C < ε := by
    rw [← ENNReal.toReal_lt_toReal (by
      exact ENNReal.mul_ne_top hWtop ENNReal.ofReal_ne_top) hεtop]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0.le]
    simpa only [mul_comm] using hCW
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h C hC0] with n hn
  have hm : AEStronglyMeasurable (fun x => f n x - η x)
      (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    ((hf n).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo |>.sub
      ((hη.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
  apply (eLpNorm_le_of_ae_bound (p := 2) hm (C := C) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simpa only [dist_comm, dist_eq_norm] using (hn x (Ioo_subset_Icc_self hx)).le
  · simpa only [W, Measure.restrict_apply_univ] using hbound.le

theorem integral_mul_weak_deriv_snd_add_unit_disk_eq_boundary_of_uniform_limit
    {K : ℕ → ℝ≥0} {f : ℕ → ℝ × ℝ → ℝ} (hf : ∀ n, LipschitzWith (K n) (f n))
    {v G : ℝ × ℝ → ℝ} (hv : MemLp v 2 μ) (hG : MemLp G 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (fun p => f n p - v p) 2 μ) atTop (𝓝 0))
    (hweak : ∀ z : Lp ℝ 2 μ,
      Tendsto (fun n => inner ℝ
        ((memLp_fderiv_snd_diskRegion (hf n)).toLp (fun p => fderiv ℝ (f n) p (0, 1))) z)
        atTop (𝓝 (inner ℝ (hG.toLp G) z)))
    {ηa ηb : ℝ → ℝ}
    (haLim : TendstoUniformlyOn (fun n x => f n (x, -Real.sqrt (1 - x ^ 2))) ηa
      atTop (Icc (-1 : ℝ) 1))
    (hbLim : TendstoUniformlyOn (fun n x => f n (x, Real.sqrt (1 - x ^ 2))) ηb
      atTop (Icc (-1 : ℝ) 1))
    {L : ℝ≥0} {g : ℝ × ℝ → ℝ} (hg : LipschitzWith L g) :
    (∫ p in diskRegion, G p * g p + v p * fderiv ℝ g p (0, 1)) =
      ∫ x in Ioo (-1 : ℝ) 1,
        ηb x * g (x, Real.sqrt (1 - x ^ 2)) - ηa x * g (x, -Real.sqrt (1 - x ^ 2)) := by
  have hfa (n : ℕ) : MemLp (fun x : ℝ => f n (x, -Real.sqrt (1 - x ^ 2))) 2
      (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    memLp_restrict_Ioo_of_continuousOn
      (((hf n).continuous.comp (by fun_prop)).continuousOn)
  have hfb (n : ℕ) : MemLp (fun x : ℝ => f n (x, Real.sqrt (1 - x ^ 2))) 2
      (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    memLp_restrict_Ioo_of_continuousOn
      (((hf n).continuous.comp (by fun_prop)).continuousOn)
  have hηa : MemLp ηa 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    memLp_restrict_Ioo_of_continuousOn
      (haLim.continuousOn (Frequently.of_forall fun n =>
        ((hf n).continuous.comp (by fun_prop)).continuousOn))
  have hηb : MemLp ηb 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    memLp_restrict_Ioo_of_continuousOn
      (hbLim.continuousOn (Frequently.of_forall fun n =>
        ((hf n).continuous.comp (by fun_prop)).continuousOn))
  have hga : MemLp (fun x : ℝ => g (x, -Real.sqrt (1 - x ^ 2))) 2
      (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    memLp_restrict_Ioo_of_continuousOn
      ((hg.continuous.comp (by fun_prop)).continuousOn)
  have hgb : MemLp (fun x : ℝ => g (x, Real.sqrt (1 - x ^ 2))) 2
      (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    memLp_restrict_Ioo_of_continuousOn
      ((hg.continuous.comp (by fun_prop)).continuousOn)
  exact integral_mul_weak_deriv_snd_add_eq_boundary_of_tendsto_L2_boundary
    (a := fun x : ℝ => -Real.sqrt (1 - x ^ 2))
    (b := fun x : ℝ => Real.sqrt (1 - x ^ 2)) (s := Ioo (-1 : ℝ) 1)
    hf (by fun_prop) (by fun_prop) measurableSet_Ioo
    (fun x _ => by linarith [Real.sqrt_nonneg (1 - x ^ 2)])
    (fun n => memLp_diskRegion_of_continuous (hf n).continuous)
    (fun n => memLp_fderiv_snd_diskRegion (hf n)) hv hG hlim hweak hg
    (memLp_diskRegion_of_continuous hg.continuous) (memLp_fderiv_snd_diskRegion hg)
    hfa hfb hηa hηb hga hgb
    (tendsto_eLpNorm_two_of_tendstoUniformlyOn_Icc
      (fun n => ((hf n).continuous.comp (by fun_prop)).continuousOn) haLim)
    (tendsto_eLpNorm_two_of_tendstoUniformlyOn_Icc
      (fun n => ((hf n).continuous.comp (by fun_prop)).continuousOn) hbLim)

end DifferentialGeometry.Analysis
