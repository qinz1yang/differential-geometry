/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.BoundaryLocalization
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.MassRepresentation
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.ProductHomotopy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Slicing

open Currents

noncomputable section
private theorem pointwise_cutoff_tendsto :
    ∀ (P : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ (f : EuclideanSpace ℝ (Fin P) → ℝ) (L : ℝ≥0), LipschitzOnWith L f U → ∀ (ν : Measure (EuclideanSpace ℝ (Fin P))) (F : EuclideanSpace ℝ (Fin P) → ℝ), Integrable F ν → (∀ x, x ∉ U → F x = 0) → ∀ (t : ℝ) (χ : ℝ → ℝ → ℝ), (∀ h : ℝ, 0 < h → Measurable (χ h)) → (∀ h s : ℝ, 0 < h → |χ h s| ≤ 1) → (∀ h s : ℝ, 0 < h → s ≤ t - h → χ h s = 1) → (∀ h s : ℝ, 0 < h → t ≤ s → χ h s = 0) → Tendsto (fun h : ℝ => ∫ x, χ h (f x) * F x ∂ν) (𝓝[>] 0) (𝓝 (∫ x in {x | x ∈ U ∧ f x < t}, F x ∂ν)) := by
  intro P U hU f L hf ν F hF hF0 t χ hχm hχb hχ1 hχ0
  obtain ⟨g, hg, hfg⟩ := hf.extend_real
  have hgc : Continuous g := hg.continuous
  set A : Set (EuclideanSpace ℝ (Fin P)) := {x | x ∈ U ∧ f x < t} with hA
  have hAeq : A = U ∩ g ⁻¹' Iio t := by
    ext x
    constructor
    · rintro ⟨hx, hfx⟩
      exact ⟨hx, show g x < t from hfg hx ▸ hfx⟩
    · rintro ⟨hx, hgx⟩
      exact ⟨hx, show f x < t from (hfg hx).symm ▸ hgx⟩
  have hAm : MeasurableSet A := by
    rw [hAeq]
    exact (hU.inter (isOpen_Iio.preimage hgc)).measurableSet
  rw [← integral_indicator hAm]
  have hfg' : ∀ h x, χ h (f x) * F x = χ h (g x) * F x := by
    intro h x
    by_cases hx : x ∈ U
    · rw [hfg hx]
    · simp [hF0 x hx]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖F x‖) ?_ ?_ hF.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have : (fun x => χ h (f x) * F x) = fun x => χ h (g x) * F x := funext (hfg' h)
    rw [this]
    exact ((hχm h hh).comp hgc.measurable).aestronglyMeasurable.mul hF.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul, Real.norm_eq_abs (χ h (f x))]
    calc |χ h (f x)| * ‖F x‖ ≤ 1 * ‖F x‖ := by gcongr; exact hχb h _ hh
      _ = ‖F x‖ := one_mul _
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ U
    · by_cases hft : f x < t
      · rw [indicator_of_mem (show x ∈ A from ⟨hx, hft⟩)]
        apply tendsto_const_nhds.congr'
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hft)] with h hh
        rw [hχ1 h (f x) hh.1 (by linarith [hh.2]), one_mul]
      · rw [indicator_of_notMem (show x ∉ A from fun h => hft h.2)]
        apply tendsto_const_nhds.congr'
        filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        rw [hχ0 h (f x) hh (not_lt.mp hft), zero_mul]
    · rw [indicator_of_notMem (show x ∉ A from fun h => hx h.1), hF0 x hx]
      simp
private theorem pointwise_liminf_bound :
    ∀ (a : ℝ → ℝ≥0∞) (LW : ℝ≥0) (r : ℝ),
      (∀ ε : ℝ, 0 < ε → ∃ X : ℝ → ℝ, Tendsto X (𝓝[>] 0) (𝓝 r) ∧
        ∀ h : ℝ, 0 < h →
          ENNReal.ofReal |X h| ≤ ENNReal.ofReal ((1 + ε) / h) * (LW : ℝ≥0∞) * a h) →
      ENNReal.ofReal |r| ≤
        (LW : ℝ≥0∞) * liminf (fun h : ℝ => a h / ENNReal.ofReal h) (𝓝[>] 0) := by
  intro a LW r hX
  have key : ∀ ε : ℝ, 0 < ε → ENNReal.ofReal |r| ≤ ENNReal.ofReal (1 + ε) *
      ((LW : ℝ≥0∞) * liminf (fun h : ℝ => a h / ENNReal.ofReal h) (𝓝[>] 0)) := by
    intro ε hε
    obtain ⟨X, hXr, hXb⟩ := hX ε hε
    have hlim : Tendsto (fun h => ENNReal.ofReal |X h|) (𝓝[>] 0) (𝓝 (ENNReal.ofReal |r|)) :=
      ENNReal.tendsto_ofReal hXr.abs
    have hle : ∀ᶠ h in 𝓝[>] (0 : ℝ), ENNReal.ofReal |X h| ≤
        ENNReal.ofReal (1 + ε) * (LW : ℝ≥0∞) * (a h / ENNReal.ofReal h) := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      calc ENNReal.ofReal |X h| ≤ ENNReal.ofReal ((1 + ε) / h) * (LW : ℝ≥0∞) * a h := hXb h hh
        _ = ENNReal.ofReal (1 + ε) * (LW : ℝ≥0∞) * (a h / ENNReal.ofReal h) := by
          rw [ENNReal.ofReal_div_of_pos hh, div_eq_mul_inv, div_eq_mul_inv]
          ring
    calc ENNReal.ofReal |r| = liminf (fun h => ENNReal.ofReal |X h|) (𝓝[>] 0) :=
          hlim.liminf_eq.symm
      _ ≤ liminf (fun h => ENNReal.ofReal (1 + ε) * (LW : ℝ≥0∞) * (a h / ENNReal.ofReal h))
            (𝓝[>] 0) := liminf_le_liminf hle
      _ = ENNReal.ofReal (1 + ε) * (LW : ℝ≥0∞) *
            liminf (fun h : ℝ => a h / ENNReal.ofReal h) (𝓝[>] 0) :=
          ENNReal.liminf_const_mul_of_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            ENNReal.coe_ne_top)
      _ = ENNReal.ofReal (1 + ε) *
            ((LW : ℝ≥0∞) * liminf (fun h : ℝ => a h / ENNReal.ofReal h) (𝓝[>] 0)) :=
          mul_assoc _ _ _
  have hone : Tendsto (fun ε : ℝ => ENNReal.ofReal (1 + ε)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun ε : ℝ => 1 + ε) (𝓝[>] 0) (𝓝 (1 + 0)) :=
      ((continuous_const.add continuous_id).tendsto' 0 (1 + 0) rfl).mono_left nhdsWithin_le_nhds
    have h2 := ENNReal.tendsto_ofReal h1
    rwa [add_zero, ENNReal.ofReal_one] at h2
  have hY := ENNReal.Tendsto.mul_const hone (Or.inl one_ne_zero)
    (b := (LW : ℝ≥0∞) * liminf (fun h : ℝ => a h / ENNReal.ofReal h) (𝓝[>] 0))
  rw [one_mul] at hY
  exact ge_of_tendsto hY (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)
private theorem cutoff : ∀ (t h ε : ℝ), 0 < h → 0 < ε → ∃ χ : ℝ → ℝ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ (∀ s, 0 ≤ χ s ∧ χ s ≤ 1) ∧
    (∀ s, s ≤ t - h → χ s = 1) ∧ (∀ s, t ≤ s → χ s = 0) ∧
    (∀ s, |deriv χ s| ≤ (1 + ε) / h) ∧ (∀ s, s ∉ Ioo (t - h) t → deriv χ s = 0) := by
  intro t h ε hh hε
  set K : ℝ := (1 + ε) / h with hK_def
  have hK : 0 < K := by positivity
  set κ : ℝ := ε * h / (2 * (1 + ε)) with hκ_def
  have hκ : 0 < κ := by positivity
  have hκK : (h - 2 * κ) * K = 1 := by
    rw [hK_def, hκ_def]; field_simp; ring
  set r : ℝ := κ / 2 with hr_def
  have hr : 0 < r := by positivity
  set Kn : ℝ≥0 := ⟨K, hK.le⟩ with hKn_def
  have hKn : (Kn : ℝ) = K := rfl
  set lam : ℝ → ℝ := fun u => min (max 0 ((t - κ - u) * K)) 1 with hlam_def
  have haff_lip : LipschitzWith Kn (fun u : ℝ => (t - κ - u) * K) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Real.dist_eq, Real.dist_eq, hKn,
      show (t - κ - a) * K - (t - κ - b) * K = -((a - b) * K) by ring, abs_neg, abs_mul,
      abs_of_pos hK, mul_comm]
  have hlam_lip : LipschitzWith Kn lam := (haff_lip.const_max 0).min_const 1
  have hlam_cont : Continuous lam := hlam_lip.continuous
  have hlam01 : ∀ u, 0 ≤ lam u ∧ lam u ≤ 1 := fun u =>
    ⟨le_min (le_max_left _ _) zero_le_one, min_le_right _ _⟩
  have hlam_one : ∀ u, u < t - h + κ → lam u = 1 := by
    intro u hu
    have h1 : 1 < (t - κ - u) * K := by
      rw [← hκK]; exact mul_lt_mul_of_pos_right (by linarith) hK
    simp only [hlam_def]
    rw [max_eq_right (by linarith), min_eq_right h1.le]
  have hlam_zero : ∀ u, t - κ < u → lam u = 0 := by
    intro u hu
    have h1 : (t - κ - u) * K ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hK.le
    simp only [hlam_def]
    rw [max_eq_left h1, min_eq_left zero_le_one]
  let φ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, by positivity, by linarith⟩
  have hφ_int_pos : 0 < ∫ y, φ y := by
    refine φ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero φ.hasCompactSupport
      (fun y => φ.nonneg) (x := 0) ?_
    rw [φ.one_of_mem_closedBall (by rw [mem_closedBall, dist_self]; linarith [φ.rIn_pos])]
    exact one_ne_zero
  set I : ℝ := ∫ y, φ y with hI_def
  set ρ : ℝ → ℝ := fun y => I⁻¹ * φ y with hρ_def
  have hρ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ := contDiff_const.mul φ.contDiff
  have hρ_cs : HasCompactSupport ρ := φ.hasCompactSupport.mul_left
  have hρ_cont : Continuous ρ := hρ_smooth.continuous
  have hρ_nonneg : ∀ y, 0 ≤ ρ y := fun y => mul_nonneg (inv_nonneg.2 hφ_int_pos.le) φ.nonneg
  have hρ_int : Integrable ρ := hρ_cont.integrable_of_hasCompactSupport hρ_cs
  have hρ_one : ∫ y, ρ y = 1 := by
    simp only [hρ_def]; rw [integral_const_mul]; exact inv_mul_cancel₀ hφ_int_pos.ne'
  have hρ_supp : ∀ y, ρ y ≠ 0 → |y| < r := by
    intro y hy
    have hy' : y ∈ Function.support φ := fun h0 => hy (by simp [hρ_def, h0])
    rw [φ.support_eq, mem_ball, Real.dist_eq, sub_zero] at hy'
    exact hy'
  set χ : ℝ → ℝ := convolution ρ lam (ContinuousLinearMap.lsmul ℝ ℝ) volume with hχ_def
  have hχ : ∀ s, χ s = ∫ y, ρ y * lam (s - y) := by
    intro s
    simp only [hχ_def, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hint : ∀ s, Integrable (fun y => ρ y * lam (s - y)) := fun s =>
    Continuous.integrable_of_hasCompactSupport
      (hρ_cont.mul (hlam_cont.comp (continuous_const.sub continuous_id))) hρ_cs.mul_right
  have hχ_one : ∀ s, s < t - h + r → χ s = 1 := by
    intro s hs
    rw [hχ s, ← hρ_one]
    congr 1
    funext y
    by_cases hy : ρ y = 0
    · simp [hy]
    · have := (abs_lt.1 (hρ_supp y hy)).1
      rw [hlam_one (s - y) (by linarith), mul_one]
  have hχ_zero : ∀ s, t - r < s → χ s = 0 := by
    intro s hs
    rw [hχ s]
    have : (fun y => ρ y * lam (s - y)) = fun _ => 0 := by
      funext y
      by_cases hy : ρ y = 0
      · simp [hy]
      · have := (abs_lt.1 (hρ_supp y hy)).2
        rw [hlam_zero (s - y) (by linarith), mul_zero]
    rw [this, integral_zero]
  have hχ_lip : LipschitzWith Kn χ := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Real.dist_eq, Real.dist_eq, hχ a, hχ b, ← integral_sub (hint a) (hint b),
      ← Real.norm_eq_abs]
    calc ‖∫ y, (ρ y * lam (a - y) - ρ y * lam (b - y))‖ ≤ ∫ y, ρ y * (K * |a - b|) := by
          refine norm_integral_le_of_norm_le (hρ_int.mul_const _)
            (Eventually.of_forall fun y => ?_)
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (hρ_nonneg y)]
          refine mul_le_mul_of_nonneg_left ?_ (hρ_nonneg y)
          have := hlam_lip.dist_le_mul (a - y) (b - y)
          rw [Real.dist_eq, Real.dist_eq, hKn, sub_sub_sub_cancel_right] at this
          exact this
      _ = ↑Kn * |a - b| := by rw [integral_mul_const, hρ_one, one_mul, hKn]
  refine ⟨χ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hρ_cs.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ_smooth
      hlam_cont.locallyIntegrable
  · intro s
    rw [hχ s]
    refine ⟨integral_nonneg fun y => mul_nonneg (hρ_nonneg y) (hlam01 _).1, ?_⟩
    calc ∫ y, ρ y * lam (s - y) ≤ ∫ y, ρ y :=
          integral_mono (hint s) hρ_int fun y =>
            mul_le_of_le_one_right (hρ_nonneg y) (hlam01 _).2
      _ = 1 := hρ_one
  · intro s hs
    exact hχ_one s (by linarith)
  · intro s hs
    exact hχ_zero s (by linarith)
  · intro s
    have := norm_deriv_le_of_lipschitz (x₀ := s) hχ_lip
    rwa [Real.norm_eq_abs, hKn] at this
  · intro s hs
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs
    rcases hs with hs | hs
    · have hev : χ =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds (show s < t - h + r by linarith)] with u hu
        exact hχ_one u hu
      rw [hev.deriv_eq, deriv_const]
    · have hev : χ =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (show t - r < s by linarith)] with u hu
        exact hχ_zero u hu
      rw [hev.deriv_eq, deriv_const]
private theorem grad_lintegral_le :
    ∀ (P m : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin P))) (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) (f g : EuclideanSpace ℝ (Fin P) → ℝ) (LW : ℝ≥0) (χ : ℝ → ℝ) (t h c δ : ℝ), (∀ x, euclideanCovectorNorm (ω x) ≤ 1) → Differentiable ℝ g → Differentiable ℝ χ → (∀ x ∈ tsupport ω, |g x - f x| ≤ δ) → (∀ x ∈ tsupport ω, ‖fderiv ℝ g x‖₊ ≤ LW) → (∀ s, |deriv χ s| ≤ c) → (∀ s, s ∉ Ioo (t - h) t → deriv χ s = 0) → ∫⁻ x, (‖fderiv ℝ (fun y => χ (g y)) x‖₊ : ℝ≥0∞) * ENNReal.ofReal (euclideanCovectorNorm (ω x)) ∂μ ≤ ENNReal.ofReal c * (LW : ℝ≥0∞) * μ (tsupport ω ∩ f ⁻¹' Ioo (t - h - δ) (t + δ)) := by
  intro P m μ ω f g LW χ t h c δ hω hg hχ hgf hDg hc hband
  set E := tsupport ω ∩ f ⁻¹' Ioo (t - h - δ) (t + δ)
  set a : ℝ≥0∞ := ENNReal.ofReal c * (LW : ℝ≥0∞)
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have hpt : ∀ x, (‖fderiv ℝ (fun y => χ (g y)) x‖₊ : ℝ≥0∞) *
      ENNReal.ofReal (euclideanCovectorNorm (ω x)) ≤ E.indicator (fun _ => a) x := by
    intro x
    by_cases hxK : x ∈ tsupport ω
    · have hchain : fderiv ℝ (fun y => χ (g y)) x = (fderiv ℝ χ (g x)).comp (fderiv ℝ g x) :=
        fderiv_fun_comp x (hχ (g x)) (hg x)
      by_cases hgx : g x ∈ Ioo (t - h) t
      · have hxE : x ∈ E := by
          refine ⟨hxK, ?_⟩
          have hab := abs_le.mp (hgf x hxK)
          rw [mem_Ioo] at hgx
          rw [mem_preimage, mem_Ioo]
          constructor <;> linarith [hgx.1, hgx.2, hab.1, hab.2]
        rw [indicator_of_mem hxE]
        have hnorm : ‖fderiv ℝ (fun y => χ (g y)) x‖ ≤ c * LW := by
          rw [hchain]
          calc ‖(fderiv ℝ χ (g x)).comp (fderiv ℝ g x)‖
              ≤ ‖fderiv ℝ χ (g x)‖ * ‖fderiv ℝ g x‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ c * LW := by
              apply mul_le_mul _ _ (norm_nonneg _) hc0
              · rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]
                exact hc _
              · exact_mod_cast hDg x hxK
        have h1 : (‖fderiv ℝ (fun y => χ (g y)) x‖₊ : ℝ≥0∞) ≤ a := by
          calc (‖fderiv ℝ (fun y => χ (g y)) x‖₊ : ℝ≥0∞)
              = ENNReal.ofReal ‖fderiv ℝ (fun y => χ (g y)) x‖ := (ofReal_norm _).symm
            _ ≤ ENNReal.ofReal (c * LW) := ENNReal.ofReal_le_ofReal hnorm
            _ = a := by rw [ENNReal.ofReal_mul hc0, ENNReal.ofReal_coe_nnreal]
        have h2 : ENNReal.ofReal (euclideanCovectorNorm (ω x)) ≤ 1 :=
          ENNReal.ofReal_le_one.mpr (hω x)
        calc (‖fderiv ℝ (fun y => χ (g y)) x‖₊ : ℝ≥0∞) *
              ENNReal.ofReal (euclideanCovectorNorm (ω x))
            ≤ a * 1 := mul_le_mul' h1 h2
          _ = a := mul_one _
      · have hfd : fderiv ℝ χ (g x) = 0 := by
          rw [← norm_eq_zero, ← norm_deriv_eq_norm_fderiv, hband _ hgx, norm_zero]
        rw [hchain, hfd]
        simp
    · have h0 : ω x = 0 := image_eq_zero_of_notMem_tsupport hxK
      simp [h0]
  calc ∫⁻ x, (‖fderiv ℝ (fun y => χ (g y)) x‖₊ : ℝ≥0∞) *
        ENNReal.ofReal (euclideanCovectorNorm (ω x)) ∂μ
      ≤ ∫⁻ x, E.indicator (fun _ => a) x ∂μ := lintegral_mono hpt
    _ ≤ a * μ E := lintegral_indicator_const_le _ _
private theorem band_measure_tendsto :
    ∀ (P : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin P))) (K : Set (EuclideanSpace ℝ (Fin P))) (f : EuclideanSpace ℝ (Fin P) → ℝ) (a b : ℝ),
      IsClosed K → ContinuousOn f K → μ K < ∞ →
        Tendsto
          (fun j : ℕ => μ (K ∩ f ⁻¹' Ioo (a - 1 / ((j : ℝ) + 1)) (b + 1 / ((j : ℝ) + 1))))
          atTop (𝓝 (μ (K ∩ f ⁻¹' Icc a b))) := by
  intro P μ K f a b hK hf hμK
  have hmeas : ∀ j : ℕ,
      MeasurableSet (K ∩ f ⁻¹' Ioo (a - 1 / ((j : ℝ) + 1)) (b + 1 / ((j : ℝ) + 1))) := by
    intro j
    have hcl :
        IsClosed (K ∩ f ⁻¹' (Ioo (a - 1 / ((j : ℝ) + 1)) (b + 1 / ((j : ℝ) + 1)))ᶜ) :=
      hf.preimage_isClosed_of_isClosed hK isOpen_Ioo.isClosed_compl
    have heq : K ∩ f ⁻¹' Ioo (a - 1 / ((j : ℝ) + 1)) (b + 1 / ((j : ℝ) + 1)) =
        K \ (K ∩ f ⁻¹' (Ioo (a - 1 / ((j : ℝ) + 1)) (b + 1 / ((j : ℝ) + 1)))ᶜ) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, Set.mem_sdiff, mem_compl_iff]
      tauto
    rw [heq]
    exact hK.measurableSet.diff hcl.measurableSet
  have hanti : Antitone fun j : ℕ =>
      K ∩ f ⁻¹' Ioo (a - 1 / ((j : ℝ) + 1)) (b + 1 / ((j : ℝ) + 1)) := by
    intro i j hij x hx
    have hle : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := Nat.one_div_le_one_div hij
    simp only [mem_inter_iff, mem_preimage, mem_Ioo] at hx ⊢
    exact ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hinter :
      ⋂ j : ℕ, K ∩ f ⁻¹' Ioo (a - 1 / ((j : ℝ) + 1)) (b + 1 / ((j : ℝ) + 1)) =
        K ∩ f ⁻¹' Icc a b := by
    ext x
    simp only [mem_iInter, mem_inter_iff, mem_preimage, mem_Ioo, mem_Icc]
    constructor
    · intro h
      refine ⟨(h 0).1, ?_, ?_⟩
      · by_contra! hlt
        obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        linarith [(h j).2.1]
      · by_contra! hlt
        obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        linarith [(h j).2.2]
    · rintro ⟨hxK, hax, hxb⟩ j
      have hδ : 0 < 1 / ((j : ℝ) + 1) := Nat.one_div_pos_of_nat
      exact ⟨hxK, by linarith, by linarith⟩
  have hfin : ∃ j : ℕ,
      μ (K ∩ f ⁻¹' Ioo (a - 1 / ((j : ℝ) + 1)) (b + 1 / ((j : ℝ) + 1))) ≠ ∞ :=
    ⟨0, ((measure_mono inter_subset_left).trans_lt hμK).ne⟩
  have h := tendsto_measure_iInter_atTop (fun j => (hmeas j).nullMeasurableSet) hanti hfin
  rw [hinter] at h
  exact h
private theorem multiplier_integral_tendsto :
    ∀ (P : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin P))) (F : EuclideanSpace ℝ (Fin P) → ℝ) (K : Set (EuclideanSpace ℝ (Fin P))) (f : EuclideanSpace ℝ (Fin P) → ℝ)
      (g : ℕ → EuclideanSpace ℝ (Fin P) → ℝ) (χ : ℝ → ℝ), Integrable F ν → (∀ x, x ∉ K → F x = 0) →
      (∀ j, Measurable (g j)) → (∀ x ∈ K, Tendsto (fun j => g j x) atTop (𝓝 (f x))) →
      Continuous χ → (∀ s, |χ s| ≤ 1) →
      Tendsto (fun j => ∫ x, χ (g j x) * F x ∂ν) atTop (𝓝 (∫ x, χ (f x) * F x ∂ν)) := by
  intro P ν F K f g χ hF hFK hg hgf hχ hχ1
  refine tendsto_integral_of_dominated_convergence (fun x => ‖F x‖) (fun j => ?_) hF.norm
    (fun j => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · exact (hχ.measurable.comp (hg j)).aestronglyMeasurable.mul hF.aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs (χ (g j x))]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 _)
  · by_cases hx : x ∈ K
    · exact ((hχ.tendsto (f x)).comp (hgf x hx)).mul_const (F x)
    · simp only [hFK x hx, mul_zero]
      exact tendsto_const_nhds
private theorem abs_integral_sub_le_mul : ∀ (P : ℕ) (F : EuclideanSpace ℝ (Fin P) → ℝ) (L : ℝ≥0), LipschitzWith L F → ∀ (ρ : EuclideanSpace ℝ (Fin P) → ℝ) (σ : ℝ), Continuous ρ → HasCompactSupport ρ → (∀ y, 0 ≤ ρ y) → (∀ y : EuclideanSpace ℝ (Fin P), σ ≤ ‖y‖ → ρ y = 0) → ∫ y, ρ y = 1 → ∀ x : EuclideanSpace ℝ (Fin P), |(∫ y, ρ y * F (x - y)) - F x| ≤ (L : ℝ) * σ := by
  intro P F L hF ρ σ hρc hρs hρ0 hρσ hρ1 x
  have hρi : Integrable ρ := hρc.integrable_of_hasCompactSupport hρs
  have hgi : Integrable fun y => ρ y * F (x - y) :=
    (hρc.mul (hF.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      hρs.mul_right
  have herr : (∫ y, ρ y * F (x - y)) - F x = ∫ y, ρ y * (F (x - y) - F x) := by
    simp_rw [mul_sub]
    rw [integral_sub hgi (hρi.mul_const (F x)), integral_mul_const, hρ1, one_mul]
  have hpt : ∀ y, ‖ρ y * (F (x - y) - F x)‖ ≤ ρ y * ((L : ℝ) * σ) := by
    intro y
    by_cases hy : ρ y = 0
    · simp [hy]
    have hyσ : ‖y‖ ≤ σ := (not_le.mp fun h => hy (hρσ y h)).le
    have hlip : |F (x - y) - F x| ≤ (L : ℝ) * σ := by
      rw [← Real.dist_eq]
      calc dist (F (x - y)) (F x) ≤ (L : ℝ) * dist (x - y) x := hF.dist_le_mul _ _
        _ = (L : ℝ) * ‖y‖ := by rw [dist_self_sub_left]
        _ ≤ (L : ℝ) * σ := mul_le_mul_of_nonneg_left hyσ L.coe_nonneg
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ0 y)]
    exact mul_le_mul_of_nonneg_left hlip (hρ0 y)
  rw [herr, ← Real.norm_eq_abs]
  calc ‖∫ y, ρ y * (F (x - y) - F x)‖ ≤ ∫ y, ρ y * ((L : ℝ) * σ) :=
        norm_integral_le_of_norm_le (hρi.mul_const _) (Eventually.of_forall hpt)
    _ = (L : ℝ) * σ := by rw [integral_mul_const, hρ1, one_mul]
private theorem hasFDerivAt_integral_mul_sub :
    ∀ (P : ℕ) (F : EuclideanSpace ℝ (Fin P) → ℝ) (L : ℝ≥0), LipschitzWith L F → ∀ ρ : EuclideanSpace ℝ (Fin P) → ℝ, Continuous ρ →
      HasCompactSupport ρ → ∀ x : EuclideanSpace ℝ (Fin P),
        HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin P) => ∫ y, ρ y * F (x' - y))
          (∫ y, ρ y • fderiv ℝ F (x - y)) x := by
  intro P F L hF ρ hρc hρs x
  have hae : ∀ᵐ y : EuclideanSpace ℝ (Fin P), DifferentiableAt ℝ F (x - y) :=
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
      hF.ae_differentiableAt
  have hcont : ∀ x' : EuclideanSpace ℝ (Fin P), Continuous fun y : EuclideanSpace ℝ (Fin P) => ρ y * F (x' - y) := fun x' =>
    hρc.mul (hF.continuous.comp (continuous_const.sub continuous_id))
  have hlip : ∀ y : EuclideanSpace ℝ (Fin P),
      LipschitzOnWith (Real.nnabs (L * |ρ y|)) (fun x' : EuclideanSpace ℝ (Fin P) => ρ y * F (x' - y)) univ := by
    refine fun y => (LipschitzWith.of_dist_le_mul fun a b => ?_).lipschitzOnWith
    calc dist (ρ y * F (a - y)) (ρ y * F (b - y)) = |ρ y| * dist (F (a - y)) (F (b - y)) := by
          rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
      _ ≤ |ρ y| * (L * dist (a - y) (b - y)) := by gcongr; exact hF.dist_le_mul _ _
      _ = Real.nnabs (L * |ρ y|) * dist a b := by
          rw [dist_sub_right, Real.coe_nnabs, abs_mul, abs_abs, NNReal.abs_eq]; ring
  have hderiv : ∀ᵐ y : EuclideanSpace ℝ (Fin P),
      HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin P) => ρ y * F (x' - y)) (ρ y • fderiv ℝ F (x - y)) x := by
    filter_upwards [hae] with y hy
    have h := hy.hasFDerivAt.comp x (hasFDerivAt_sub_const (𝕜 := ℝ) (x := x) y)
    rw [ContinuousLinearMap.comp_id] at h
    exact h.const_mul (ρ y)
  exact (hasFDerivAt_integral_of_dominated_loc_of_lip univ_mem
    (Eventually.of_forall fun x' => (hcont x').aestronglyMeasurable)
    ((hcont x).integrable_of_hasCompactSupport hρs.mul_right)
    (hρc.measurable.smul ((measurable_fderiv ℝ F).comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable
    (Eventually.of_forall hlip)
    ((hρc.abs.integrable_of_hasCompactSupport hρs.abs).const_mul _) hderiv).2
private theorem exists_mollifier :
    ∀ (P : ℕ) (σ : ℝ), 0 < σ → ∃ ρ : EuclideanSpace ℝ (Fin P) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ ∧
      HasCompactSupport ρ ∧ (∀ y, 0 ≤ ρ y) ∧ (∀ y : EuclideanSpace ℝ (Fin P), σ ≤ ‖y‖ → ρ y = 0) ∧
      ∫ y, ρ y = 1 := by
  intro P σ hσ
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin P)) := ⟨σ / 2, σ, half_pos hσ, half_lt_self hσ⟩
  have hφi : Integrable φ := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hc : 0 < ∫ y, φ y := by
    rw [integral_pos_iff_support_of_nonneg (fun y => φ.nonneg) hφi, φ.support_eq]
    exact measure_ball_pos _ _ hσ
  refine ⟨fun y => (∫ y, φ y)⁻¹ * φ y, contDiff_const.mul φ.contDiff,
    φ.hasCompactSupport.mul_left, fun y => mul_nonneg (inv_nonneg.2 hc.le) φ.nonneg,
    fun y hy => mul_eq_zero_of_right _ (φ.zero_of_le_dist (by rwa [dist_zero_right])), ?_⟩
  rw [integral_const_mul, inv_mul_cancel₀ hc.ne']
private theorem smooth_approx :
    ∀ (P : ℕ) (W : Set (EuclideanSpace ℝ (Fin P))), IsOpen W → ∀ (f : EuclideanSpace ℝ (Fin P) → ℝ) (L : ℝ≥0),
      LipschitzOnWith L f W → ∀ LW : ℝ≥0,
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin P))), x ∈ W → ‖fderiv ℝ f x‖₊ ≤ LW) →
      ∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ W → ∀ δ : ℝ, 0 < δ →
      ∃ g : EuclideanSpace ℝ (Fin P) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧ (∀ x ∈ K, |g x - f x| ≤ δ) ∧
        (∀ x ∈ K, ‖fderiv ℝ g x‖₊ ≤ LW) := by
  intro P W hW f L hf LW hLW K hK hKW δ hδ
  obtain ⟨r, hr, hrW⟩ := hK.exists_cthickening_subset_open hW hKW
  obtain ⟨F, hFL, hfF⟩ := hf.extend_real
  obtain ⟨σ, hσ, hσr, hσδ⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ r ∧ (L : ℝ) * σ ≤ δ := by
    refine ⟨min r (δ / ((L : ℝ) + 1)), lt_min hr (div_pos hδ (by positivity)), min_le_left _ _, ?_⟩
    calc (L : ℝ) * min r (δ / ((L : ℝ) + 1)) ≤ (L : ℝ) * (δ / ((L : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) L.coe_nonneg
      _ ≤ δ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [L.coe_nonneg]
  obtain ⟨ρ, hρ, hρc, hρ0, hρσ, hρ1⟩ := exists_mollifier P σ hσ
  have hρi : Integrable ρ (volume : Measure (EuclideanSpace ℝ (Fin P))) :=
    hρ.continuous.integrable_of_hasCompactSupport hρc
  refine ⟨fun x => ∫ y, ρ y * F (x - y), ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have hconv : (fun x => ∫ y, ρ y * F (x - y)) =
        convolution ρ F (ContinuousLinearMap.lsmul ℝ ℝ) (volume : Measure (EuclideanSpace ℝ (Fin P))) := by
      funext x
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [hconv]
    exact hρc.contDiff_convolution_left _ hρ hFL.continuous.locallyIntegrable
  · rw [hfF (hKW hx)]
    exact (abs_integral_sub_le_mul P F L hFL ρ σ hρ.continuous hρc hρ0
      hρσ hρ1 x).trans hσδ
  · have hDg : fderiv ℝ (fun x => ∫ y, ρ y * F (x - y)) x = ∫ y, ρ y • fderiv ℝ F (x - y) :=
      (hasFDerivAt_integral_mul_sub P F L hFL ρ hρ.continuous hρc
        x).fderiv
    rw [hDg, ← NNReal.coe_le_coe, coe_nnNorm]
    have hae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin P))),
        x - y ∈ W → ‖fderiv ℝ f (x - y)‖₊ ≤ LW :=
      ((volume : Measure (EuclideanSpace ℝ (Fin P))).measurePreserving_sub_left x).quasiMeasurePreserving.ae hLW
    have hbd : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin P))),
        ‖ρ y • fderiv ℝ F (x - y)‖ ≤ ρ y * LW := by
      filter_upwards [hae] with y hy
      rw [norm_smul, Real.norm_of_nonneg (hρ0 y)]
      rcases eq_or_ne (ρ y) 0 with h0 | h0
      · simp [h0]
      have hyσ : ‖y‖ < σ := not_le.mp fun h => h0 (hρσ y h)
      have hxy : x - y ∈ W := hrW (mem_cthickening_of_dist_le _ x r K hx (by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact hyσ.le.trans hσr))
      have hD : fderiv ℝ F (x - y) = fderiv ℝ f (x - y) :=
        (hfF.symm.eventuallyEq_of_mem (hW.mem_nhds hxy)).fderiv_eq
      rw [hD]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hy hxy) (hρ0 y)
    calc ‖∫ y, ρ y • fderiv ℝ F (x - y)‖ ≤ ∫ y, ‖ρ y • fderiv ℝ F (x - y)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y, ρ y * (LW : ℝ) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hρi.mul_const _) hbd
      _ = LW := by rw [integral_mul_const, hρ1, one_mul]
private theorem integrableOn_apply : ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ (μ : Measure (EuclideanSpace ℝ (Fin P))) (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k), (∀ ω : TestFormOn U k, Integrable (fun x => v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) μ) → ∀ L : Set (EuclideanSpace ℝ (Fin P)), IsCompact L → L ⊆ U → ∀ c : Covector (EuclideanSpace ℝ (Fin P)) k, IntegrableOn (fun x => v x c) L μ := by
  intro P k U hU μ v hv L hL hLU c
  obtain ⟨δ, hδ, hδU⟩ := hL.exists_cthickening_subset_open hU hLU
  obtain ⟨χ, hχ, -, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (isOpen_thickening (δ := δ) (E := L)) hL.isClosed (self_subset_thickening hδ L)
  have hχt : tsupport χ ⊆ cthickening δ L := by
    rw [tsupport, hχs]
    exact closure_thickening_subset_cthickening δ L
  let ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k := fun x => χ x • c
  have hωt : tsupport ω ⊆ tsupport χ := tsupport_smul_subset_left χ fun _ => c
  have hω : ω ∈ TestFormOn U k := by
    refine ⟨⟨hχ.smul contDiff_const, ?_⟩, hωt.trans (hχt.trans hδU)⟩
    exact hL.cthickening.of_isClosed_subset (isClosed_tsupport _) (hωt.trans hχt)
  have h4 : Integrable (fun x => χ x * v x c) μ := by
    simpa [ω, map_smul, smul_eq_mul] using hv ⟨ω, hω⟩
  refine (h4.integrableOn (s := L)).congr_fun (fun x hx => ?_) hL.isClosed.measurableSet
  simp [(hχ1 x).1 hx]
private theorem covector_expansion : ∀ (P k : ℕ) (α : Covector (EuclideanSpace ℝ (Fin P)) k), α = ∑ β : IncreasingMultiIndex k P, euclideanCovectorCoordinate α β • wedgeCovectors k (fun j => EuclideanSpace.proj (β j)) := by
  intro P k α
  classical
  set e : (Fin k → Fin P) → Fin k → EuclideanSpace ℝ (Fin P) := fun v j => EuclideanSpace.single (v j) 1
  set R : Covector (EuclideanSpace ℝ (Fin P)) k := ∑ β : IncreasingMultiIndex k P,
    euclideanCovectorCoordinate α β • wedgeCovectors k (fun j => EuclideanSpace.proj (β j)) with hR
  have hK : ∀ β γ : IncreasingMultiIndex k P,
      wedgeCovectors k (fun j => EuclideanSpace.proj (β j)) (e γ) = if β = γ then 1 else 0 := by
    intro β γ
    rw [wedgeCovectors_apply_det]
    split_ifs with hβγ
    · subst hβγ
      convert Matrix.det_one (n := Fin k) (R := ℝ)
      ext i j
      simp [e, Matrix.one_apply, PiLp.single_apply, β.injective.eq_iff]
    · obtain ⟨j₀, hj₀⟩ : ∃ j₀, ∀ i, γ j₀ ≠ β i := by
        by_contra! h
        apply hβγ
        symm
        rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
        have hsub : Set.range γ ⊆ Set.range β := by
          rintro _ ⟨j, rfl⟩
          obtain ⟨i, hi⟩ := h j
          exact ⟨i, hi.symm⟩
        refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.finite_range β)
        rw [Set.ncard_range_of_injective β.injective, Set.ncard_range_of_injective γ.injective]
      exact Matrix.det_eq_zero_of_column_eq_zero j₀ fun i => by
        simp [e, PiLp.single_apply, (hj₀ i).symm]
  have h1 : ∀ γ : IncreasingMultiIndex k P, R (e γ) = α (e γ) := by
    intro γ
    rw [hR, ContinuousAlternatingMap.sum_apply]
    simp only [ContinuousAlternatingMap.smul_apply, hK, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  have h2 : ∀ v : Fin k → Fin P, Function.Injective v → R (e v) = α (e v) := by
    intro v hv
    have hsm : StrictMono (v ∘ Tuple.sort v) :=
      (Tuple.monotone_sort v).strictMono_of_injective (hv.comp (Tuple.sort v).injective)
    have hγ := h1 (OrderEmbedding.ofStrictMono _ hsm)
    have heq : e (OrderEmbedding.ofStrictMono _ hsm) = e v ∘ Tuple.sort v := rfl
    rw [heq, ← ContinuousAlternatingMap.coe_toAlternatingMap R,
      ← ContinuousAlternatingMap.coe_toAlternatingMap α, AlternatingMap.map_perm,
      AlternatingMap.map_perm] at hγ
    exact smul_left_cancel _ hγ
  symm
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  refine Module.Basis.ext_alternating (EuclideanSpace.basisFun (Fin P) ℝ).toBasis fun v hv => ?_
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    ContinuousAlternatingMap.coe_toAlternatingMap]
  exact h2 v hv
private theorem extDeriv_smul_eq_smul_add :
    ∀ (P m : ℕ) (ψ : EuclideanSpace ℝ (Fin P) → ℝ) (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) (x : EuclideanSpace ℝ (Fin P)), DifferentiableAt ℝ ψ x → DifferentiableAt ℝ ω x → extDeriv (fun y => ψ y • ω y : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x = ψ x • extDeriv ω x + ContinuousAlternatingMap.alternatizeUncurryFin ((fderiv ℝ ψ x).smulRight (ω x)) := by
  intro P m ψ ω x hψ hω
  simp only [extDeriv, extDeriv]
  rw [fderiv_fun_smul hψ hω, ContinuousAlternatingMap.alternatizeUncurryFin_add,
    ContinuousAlternatingMap.alternatizeUncurryFin_smul]
private theorem exists_testForm_smul :
    ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (φ : TestFormOn U k) (ψ : EuclideanSpace ℝ (Fin P) → ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
      ∃ η : TestFormOn U k, ∀ x, (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x =
        ψ x • (φ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x := by
  intro P k U φ ψ hψ
  obtain ⟨⟨hφ, hφc⟩, hφU⟩ := φ.2
  exact ⟨⟨ψ • (φ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k), ⟨hψ.smul hφ, hφc.smul_left⟩,
    (tsupport_smul_subset_right ψ _).trans hφU⟩, fun _ => rfl⟩
private theorem exists_testForm_wedge :
    ∀ (P m : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (ω : TestFormOn U m) (α : EuclideanSpace ℝ (Fin P) → (EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ)),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α →
      ∃ η : TestFormOn U (m + 1), ∀ x, (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) x =
        ContinuousAlternatingMap.alternatizeUncurryFin
          ((α x).smulRight ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x)) := by
  intro P m U ω α hα
  obtain ⟨⟨hωs, hωc⟩, hωU⟩ := ω.2
  have hsupp : Function.support (fun x => ContinuousAlternatingMap.alternatizeUncurryFin
      ((α x).smulRight ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x))) ⊆
      Function.support (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) := by
    intro x hx h0
    apply hx
    simp only [h0, ContinuousLinearMap.smulRight_zero]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (EuclideanSpace ℝ (Fin P)) ℝ)
  refine ⟨⟨fun x => ContinuousAlternatingMap.alternatizeUncurryFin
      ((α x).smulRight ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x)),
    ⟨?_, hωc.mono hsupp⟩, (closure_mono hsupp).trans hωU⟩, fun x => rfl⟩
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (EuclideanSpace ℝ (Fin P)) ℝ).contDiff.comp
    (hα.smulRight hωs)
private theorem repr_bound : ∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (T : CurrentOn U n) (μ : Measure (EuclideanSpace ℝ (Fin P))) (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n), CurrentOn.IsMeasureRepresentation T μ v → (∀ (x : EuclideanSpace ℝ (Fin P)) (α : Covector (EuclideanSpace ℝ (Fin P)) n), |v x α| ≤ euclideanCovectorNorm α) → ∀ η : TestFormOn U n, ENNReal.ofReal |T η| ≤ ∫⁻ x, ENNReal.ofReal (euclideanCovectorNorm ((η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x)) ∂μ := by
  intro P n U T μ v hrep hv η
  rw [(hrep η).2, ← Real.eNorm_eq_ofReal_abs]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x => ?_)
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hv x _)
private theorem adapted_onb :
    ∀ (P : ℕ) (α : EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ), ∃ u : OrthonormalBasis (Fin P) ℝ (EuclideanSpace ℝ (Fin P)),
      ∀ j : Fin P, α (u j) = if (j : ℕ) = 0 then ‖α‖ else 0 := by
  intro P α
  by_cases hα : α = 0
  · exact ⟨EuclideanSpace.basisFun (Fin P) ℝ, fun j => by simp [hα]⟩
  set a : EuclideanSpace ℝ (Fin P) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin P))).symm α
  have hαa : ∀ z, α z = inner ℝ a z := fun z => InnerProductSpace.toDual_symm_apply.symm
  have hna : ‖a‖ = ‖α‖ := LinearIsometryEquiv.norm_map _ _
  have hpos : 0 < ‖a‖ := hna ▸ norm_pos_iff.mpr hα
  have ha0 : a ≠ 0 := norm_pos_iff.mp hpos
  have hP : 0 < P := by
    have := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mpr ⟨a, ha0⟩
    rwa [finrank_euclideanSpace_fin] at this
  set i₀ : Fin P := ⟨0, hP⟩
  obtain ⟨u, hu⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin P)) (by simp) (v := fun _ => ‖a‖⁻¹ • a) (s := {i₀})
    (by
      rw [orthonormal_subsingleton_iff]
      intro i
      exact norm_smul_inv_norm ha0)
  have hu₀ : u i₀ = ‖a‖⁻¹ • a := hu i₀ (Set.mem_singleton _)
  have haU : a = ‖a‖ • u i₀ := by rw [hu₀, smul_inv_smul₀ hpos.ne']
  refine ⟨u, fun j => ?_⟩
  rw [hαa, haU, real_inner_smul_left]
  split_ifs with hj
  · have : j = i₀ := Fin.ext hj
    subst this
    rw [real_inner_self_eq_norm_sq, u.orthonormal.norm_eq_one, one_pow, mul_one, hna]
  · have : i₀ ≠ j := fun h => hj (by rw [← h])
    rw [u.orthonormal.inner_eq_zero this, mul_zero]
private theorem adapted_sum_le :
    ∀ (P m : ℕ) (α : EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ) (γ : Covector (EuclideanSpace ℝ (Fin P)) m) (u : Fin P → EuclideanSpace ℝ (Fin P)) (c : ℝ), (∀ j : Fin P, α (u j) = if (j : ℕ) = 0 then c else 0) → (∑ I : Fin (m + 1) → Fin P, if StrictMono I then (ContinuousAlternatingMap.alternatizeUncurryFin (α.smulRight γ) (fun i => u (I i))) ^ 2 else 0) ≤ c ^ 2 * ∑ I : Fin m → Fin P, if StrictMono I then (γ (fun i => u (I i))) ^ 2 else 0 := by
  intro P m α γ u c hα
  have hval : ∀ I : Fin (m + 1) → Fin P, StrictMono I →
      ContinuousAlternatingMap.alternatizeUncurryFin (α.smulRight γ) (fun i => u (I i)) =
        α (u (I 0)) * γ (fun j => u (I j.succ)) := by
    intro I hI
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
      Finset.sum_eq_zero fun i _ => ?_, add_zero]
    · simp only [Fin.val_zero, pow_zero, one_smul, Fin.removeNth_zero,
        ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      rfl
    · have h : ((I 0 : Fin P) : ℕ) < (I i.succ : ℕ) := hI (Fin.succ_pos i)
      have h0 : ((I i.succ : Fin P) : ℕ) ≠ 0 := by omega
      simp [hα, h0]
  have hL : ∀ I : Fin (m + 1) → Fin P,
      (if StrictMono I then
        (ContinuousAlternatingMap.alternatizeUncurryFin (α.smulRight γ) (fun i => u (I i))) ^ 2
        else 0) =
      if StrictMono I ∧ ((I 0 : Fin P) : ℕ) = 0 then
        c ^ 2 * (γ (fun j => u (I j.succ))) ^ 2 else 0 := by
    intro I
    by_cases hI : StrictMono I
    · rw [hval I hI, hα (I 0)]
      by_cases h0 : ((I 0 : Fin P) : ℕ) = 0 <;> simp [hI, h0, mul_pow]
    · simp [hI]
  rw [Finset.sum_congr rfl fun I _ => hL I, ← Finset.sum_filter, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
  have hinj : Set.InjOn (fun (I : Fin (m + 1) → Fin P) (j : Fin m) => I j.succ)
      (Finset.univ.filter fun I : Fin (m + 1) → Fin P =>
        StrictMono I ∧ ((I 0 : Fin P) : ℕ) = 0) := by
    intro I hI I' hI' h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hI hI'
    funext i
    refine Fin.cases ?_ (fun j => congrFun h j) i
    exact Fin.ext (hI.2.trans hI'.2.symm)
  rw [← Finset.sum_filter,
    ← Finset.sum_image (f := fun J : Fin m → Fin P => (γ (fun i => u (J i))) ^ 2) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun J _ _ => sq_nonneg _
  intro J hJ
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
  obtain ⟨I, ⟨hI, _⟩, rfl⟩ := hJ
  exact hI.comp Fin.strictMono_succ
private theorem wedge_norm_le :
    ∀ (P m : ℕ) (α : EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ) (γ : Covector (EuclideanSpace ℝ (Fin P)) m),
      euclideanCovectorNorm (ContinuousAlternatingMap.alternatizeUncurryFin (α.smulRight γ)) ≤
        ‖α‖ * euclideanCovectorNorm γ := by
  intro P m α γ
  obtain ⟨u, hu⟩ := adapted_onb P α
  refine (sq_le_sq₀ (euclideanCovectorNorm_nonneg _)
    (mul_nonneg (norm_nonneg α) (euclideanCovectorNorm_nonneg γ))).1 ?_
  rw [mul_pow, euclideanCovectorNorm_sq_eq_sum_orthonormalBasis P (m + 1) u,
    euclideanCovectorNorm_sq_eq_sum_orthonormalBasis P m u]
  exact adapted_sum_le P m α γ u ‖α‖ hu
private theorem leibniz_bound :
    ∀ (P m : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (T : CurrentOn U (m + 1)) (μ : Measure (EuclideanSpace ℝ (Fin P)))
      (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) (m + 1)), CurrentOn.IsMeasureRepresentation T μ v →
      (∀ (x : EuclideanSpace ℝ (Fin P)) (α : Covector (EuclideanSpace ℝ (Fin P)) (m + 1)), |v x α| ≤ euclideanCovectorNorm α) →
      ∀ (ω : TestFormOn U m) (ψ : EuclideanSpace ℝ (Fin P) → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
      ∃ (η₁ : TestFormOn U m) (η₂ : TestFormOn U (m + 1)),
        (∀ x, (η₁ : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x = ψ x • (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x) ∧
        (∀ x, (η₂ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) x =
          ψ x • extDeriv (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x) ∧
        ENNReal.ofReal |T.boundary η₁ - T η₂| ≤
          ∫⁻ x, (‖fderiv ℝ ψ x‖₊ : ℝ≥0∞) *
            ENNReal.ofReal (euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x)) ∂μ := by
  intro P m U T μ v hrep hnorm ω ψ hψ
  obtain ⟨η₁, hη₁⟩ := exists_testForm_smul P m U ω ψ hψ
  obtain ⟨η₂, hη₂⟩ :=
    exists_testForm_smul P (m + 1) U (extDerivTestOn U m ω) ψ hψ
  obtain ⟨η₃, hη₃⟩ :=
    exists_testForm_wedge P m U ω (fderiv ℝ ψ) (hψ.fderiv_right (by simp))
  have hη₂' : ∀ x, (η₂ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) x =
      ψ x • extDeriv (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x := hη₂
  refine ⟨η₁, η₂, hη₁, hη₂', ?_⟩
  have hd : extDerivTestOn U m η₁ = η₂ + η₃ := by
    apply Subtype.ext
    funext x
    have h₁ : (η₁ : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) =
        fun y => ψ y • (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) y := funext hη₁
    change extDeriv (η₁ : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x =
      (η₂ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) x + (η₃ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) x
    rw [h₁, hη₂', hη₃, extDeriv_smul_eq_smul_add P m ψ
      (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x (hψ.differentiable (by simp) x)
      (ω.2.1.1.differentiable (by simp) x)]
  have hb : T.boundary η₁ - T η₂ = T η₃ := by
    rw [CurrentOn.boundary_apply, hd, map_add, add_sub_cancel_left]
  rw [hb]
  refine (repr_bound P (m + 1) U T μ v hrep hnorm η₃).trans
    (lintegral_mono fun x => ?_)
  rw [hη₃, ← eNorm_eq_nnNorm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (wedge_norm_le P m _ _)
private theorem cutoff_defect_bound :
    ∀ (P m : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (T : CurrentOn U (m + 1)) (μ : Measure (EuclideanSpace ℝ (Fin P)))
      (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) (m + 1)), CurrentOn.IsMeasureRepresentation T μ v →
      (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → μ K < ∞) →
      (∀ (x : EuclideanSpace ℝ (Fin P)) (α : Covector (EuclideanSpace ℝ (Fin P)) (m + 1)), |v x α| ≤ euclideanCovectorNorm α) →
      ∀ (μ₁ : Measure (EuclideanSpace ℝ (Fin P))) (v₁ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) (m + 1)),
      CurrentOn.IsMeasureRepresentation T μ₁ v₁ →
      ∀ (μ₂ : Measure (EuclideanSpace ℝ (Fin P))) (v₂ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) m),
      CurrentOn.IsMeasureRepresentation T.boundary μ₂ v₂ →
      ∀ (f : EuclideanSpace ℝ (Fin P) → ℝ) (L : ℝ≥0), LipschitzOnWith L f U →
      ∀ W : Set (EuclideanSpace ℝ (Fin P)), IsOpen W → W ⊆ U →
      ∀ LW : ℝ≥0, (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin P))), x ∈ W → ‖fderiv ℝ f x‖₊ ≤ LW) →
      ∀ ω : TestFormOn U m, tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) ⊆ W →
      (∀ x, euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x) ≤ 1) →
      ∀ (χ : ℝ → ℝ) (t h c : ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → (∀ s, |χ s| ≤ 1) →
      (∀ s, |deriv χ s| ≤ c) → (∀ s, s ∉ Ioo (t - h) t → deriv χ s = 0) →
      ENNReal.ofReal |∫ x, χ (f x) * v₂ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x) ∂μ₂ -
        ∫ x, χ (f x) * v₁ x (extDeriv (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x) ∂μ₁| ≤
      ENNReal.ofReal c * (LW : ℝ≥0∞) *
        μ (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) ∩ f ⁻¹' Icc (t - h) t) := by
  intro P m U T μ v hμv hμK hv μ₁ v₁ hμ₁ μ₂ v₂ hμ₂ f L hf W hW hWU LW hLW ω hωW hω1 χ t h c hχ
    hχ1 hχc hχ0
  have hKc : IsCompact (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m)) := ω.property.1.2
  have hKU : tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) ⊆ U := hωW.trans hWU
  choose g hg hgf hgD using fun j : ℕ =>
    smooth_approx P W hW f L (hf.mono hWU) LW hLW _ hKc hωW
      (1 / ((j : ℝ) + 1)) (by positivity)
  have key : ∀ j : ℕ,
      ENNReal.ofReal |∫ x, χ (g j x) * v₂ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x) ∂μ₂ -
        ∫ x, χ (g j x) * v₁ x (extDeriv (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x) ∂μ₁| ≤
      ENNReal.ofReal c * (LW : ℝ≥0∞) * μ (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) ∩
        f ⁻¹' Ioo (t - h - 1 / ((j : ℝ) + 1)) (t + 1 / ((j : ℝ) + 1))) := by
    intro j
    obtain ⟨η₁, η₂, hη₁, hη₂, hle⟩ := leibniz_bound P m U T μ v hμv hv ω
      (fun y => χ (g j y)) (hχ.comp (hg j))
    have e₁ : T.boundary η₁ =
        ∫ x, χ (g j x) * v₂ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x) ∂μ₂ := by
      rw [(hμ₂ η₁).2]
      congr 1
      funext x
      rw [hη₁ x, map_smul, smul_eq_mul]
    have e₂ : T η₂ =
        ∫ x, χ (g j x) * v₁ x (extDeriv (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x) ∂μ₁ := by
      rw [(hμ₁ η₂).2]
      congr 1
      funext x
      rw [hη₂ x, map_smul, smul_eq_mul]
    rw [← e₁, ← e₂]
    exact hle.trans (grad_lintegral_le P m μ _ f (g j) LW χ t h c
      (1 / ((j : ℝ) + 1)) hω1 ((hg j).differentiable (by simp)) (hχ.differentiable (by simp))
      (hgf j) (hgD j) hχc hχ0)
  have hconv : ∀ x ∈ tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m),
      Tendsto (fun j => g j x) atTop (𝓝 (f x)) := by
    intro x hx
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun j => dist_nonneg) (fun j => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.dist_eq]
    exact hgf j x hx
  have hL₂ := multiplier_integral_tendsto P μ₂
    (fun x => v₂ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x)) _ f g χ (hμ₂ ω).1
    (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
    (fun j => (hg j).continuous.measurable) hconv hχ.continuous hχ1
  have hL₁ := multiplier_integral_tendsto P μ₁
    (fun x => v₁ x (extDeriv (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x)) _ f g χ
    (hμ₁ (extDerivTestOn U m ω)).1
    (fun x hx => by
      have hx' : x ∉ tsupport (extDeriv (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m)) :=
        fun h' => hx (tsupport_extDeriv_subset _ h')
      simp [image_eq_zero_of_notMem_tsupport hx'])
    (fun j => (hg j).continuous.measurable) hconv hχ.continuous hχ1
  have hR := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c * (LW : ℝ≥0∞))
    (band_measure_tendsto P μ _ f (t - h) t (isClosed_tsupport _)
      (hf.continuousOn.mono hKU) (hμK _ hKc hKU))
    (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top))
  exact le_of_tendsto_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp (hL₂.sub hL₁).abs)
    hR key
private theorem pointwise : ∀ (P m : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U →
    ∀ (T : CurrentOn U (m + 1)) (μ : Measure (EuclideanSpace ℝ (Fin P)))
      (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) (m + 1)), CurrentOn.IsMeasureRepresentation T μ v →
    (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → μ K < ∞) →
    (∀ (x : EuclideanSpace ℝ (Fin P)) (α : Covector (EuclideanSpace ℝ (Fin P)) (m + 1)), |v x α| ≤ euclideanCovectorNorm α) →
    ∀ (f : EuclideanSpace ℝ (Fin P) → ℝ) (L : ℝ≥0), LipschitzOnWith L f U →
    ∀ (t : ℝ) (S : CurrentOn U m), CurrentOn.IsSlice T f t S →
    ∀ W : Set (EuclideanSpace ℝ (Fin P)), IsOpen W → W ⊆ U → ∀ LW : ℝ≥0,
    (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin P))), x ∈ W → ‖fderiv ℝ f x‖₊ ≤ LW) →
    S.massOn W ≤ (LW : ℝ≥0∞) *
      liminf (fun h : ℝ => μ (W ∩ f ⁻¹' Icc (t - h) t) / ENNReal.ofReal h) (𝓝[>] 0) := by
  intro P m U hU T μ v hT hμ hv f L hf t S hS W hW hWU LW hLW
  obtain ⟨A, B, ⟨-, μ₁, v₁, hT₁, hA⟩, ⟨-, μ₂, v₂, hT₂, hB⟩, hSAB⟩ := hS
  refine sSup_le ?_
  rintro _ ⟨ω, ⟨hωW, hω1⟩, rfl⟩
  have hSω : S ω = (∫ x in {x | x ∈ U ∧ f x < t},
        v₁ x (extDeriv (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x) ∂μ₁) -
      ∫ x in {x | x ∈ U ∧ f x < t}, v₂ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x) ∂μ₂ := by
    have := hSAB ω
    rw [CurrentOn.boundary_apply, hA, hB] at this
    exact this
  have hint₂ : Integrable (fun x => v₂ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x)) μ₂ := (hT₂ ω).1
  have hint₁ : Integrable
      (fun x => v₁ x (extDeriv (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x)) μ₁ :=
    (hT₁ (extDerivTestOn U m ω)).1
  have hvan₂ : ∀ x, x ∉ U → v₂ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x) = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun hx' => hx (ω.property.2 hx'), map_zero]
  have hvan₁ : ∀ x, x ∉ U → v₁ x (extDeriv (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x) = 0 :=
    fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun hx' =>
        hx (ω.property.2 (tsupport_extDeriv_subset _ hx')), map_zero]
  calc ENNReal.ofReal (S ω) ≤ ENNReal.ofReal |S ω| := ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ = ENNReal.ofReal |(∫ x in {x | x ∈ U ∧ f x < t},
          v₂ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x) ∂μ₂) -
        ∫ x in {x | x ∈ U ∧ f x < t},
          v₁ x (extDeriv (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x) ∂μ₁| := by
      rw [hSω, abs_sub_comm]
    _ ≤ _ := by
      refine pointwise_liminf_bound
        (fun h => μ (W ∩ f ⁻¹' Icc (t - h) t)) LW _ fun ε hε => ?_
      choose! χ hχs hχ01 hχ1 hχ0 hχd hχd0 using
        fun h (hh : 0 < h) => cutoff t h ε hh hε
      have hχm : ∀ h : ℝ, 0 < h → Measurable (χ h) := fun h hh =>
        (hχs h hh).continuous.measurable
      have hχabs : ∀ h s : ℝ, 0 < h → |χ h s| ≤ 1 := fun h s hh =>
        abs_le.2 ⟨by linarith [(hχ01 h hh s).1], (hχ01 h hh s).2⟩
      refine ⟨fun h => (∫ x, χ h (f x) * v₂ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x) ∂μ₂) -
          ∫ x, χ h (f x) * v₁ x (extDeriv (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x) ∂μ₁,
        ?_, fun h hh => ?_⟩
      · exact (pointwise_cutoff_tendsto P U hU f L hf μ₂ _ hint₂ hvan₂ t χ
          hχm hχabs (fun h s hh => hχ1 h hh s) (fun h s hh => hχ0 h hh s)).sub
          (pointwise_cutoff_tendsto P U hU f L hf μ₁ _ hint₁ hvan₁ t χ
            hχm hχabs (fun h s hh => hχ1 h hh s) (fun h s hh => hχ0 h hh s))
      · refine (cutoff_defect_bound P m U T μ v hT hμ hv μ₁ v₁ hT₁ μ₂ v₂
          hT₂ f L hf W hW hWU LW hLW ω hωW hω1 (χ h) t h ((1 + ε) / h) (hχs h hh)
          (fun s => hχabs h s hh) (hχd h hh) (hχd0 h hh)).trans ?_
        gcongr
private theorem distribution_mono_rightcont :
    ∀ (ν : Measure ℝ) (a b : ℝ), ν (Ioo a b) ≠ ∞ →
      Monotone (fun r : ℝ => (ν (Ioo a b ∩ Iic r)).toReal) ∧
      ∀ s : ℝ, ContinuousWithinAt (fun r : ℝ => (ν (Ioo a b ∩ Iic r)).toReal) (Ici s) s := by
  intro ν a b hab
  have hfin : ∀ r : ℝ, ν (Ioo a b ∩ Iic r) ≠ ∞ := fun r =>
    ne_top_of_le_ne_top hab (measure_mono inter_subset_left)
  have hsub : ∀ r r' : ℝ, r ≤ r' → Ioo a b ∩ Iic r ⊆ Ioo a b ∩ Iic r' := fun r r' h =>
    inter_subset_inter_right _ (Iic_subset_Iic.2 h)
  refine ⟨fun r r' h => ENNReal.toReal_mono (hfin r') (measure_mono (hsub r r' h)), fun s => ?_⟩
  rw [← continuousWithinAt_Ioi_iff_Ici]
  have hinter : (⋂ r > s, Ioo a b ∩ Iic r) = Ioo a b ∩ Iic s := by
    ext x
    simp only [mem_iInter, mem_inter_iff, mem_Iic]
    constructor
    · intro h
      exact ⟨(h (s + 1) (by linarith)).1, le_of_forall_gt_imp_ge_of_dense fun r hr => (h r hr).2⟩
    · intro h r hr
      exact ⟨h.1, h.2.trans hr.le⟩
  have hlim : Tendsto (fun r => ν (Ioo a b ∩ Iic r)) (𝓝[>] s) (𝓝 (ν (Ioo a b ∩ Iic s))) := by
    rw [← hinter]
    exact tendsto_measure_biInter_gt (s := fun r => Ioo a b ∩ Iic r)
      (fun r _ => (measurableSet_Ioo.inter measurableSet_Iic).nullMeasurableSet)
      (fun i j _ hij => hsub i j hij) ⟨s + 1, by linarith, hfin (s + 1)⟩
  exact (ENNReal.tendsto_toReal (hfin s)).comp hlim
private theorem lowerLeftDini_measurable :
    ∀ G : ℝ → ℝ, Monotone G → (∀ s : ℝ, ContinuousWithinAt G (Ici s) s) →
      Measurable (fun t : ℝ => liminf (fun k : ℝ => ENNReal.ofReal ((G t - G (t - k)) / k))
        (𝓝[>] 0)) := by
  intro G hG hG_cont
  have hbasis : (𝓝[>] (0 : ℝ)).HasBasis (fun _ : ℕ => True)
      (fun j => Ioo 0 (1 / ((j : ℝ) + 1))) := by
    refine (nhdsGT_basis (0 : ℝ)).to_hasBasis (fun δ hδ => ?_) (fun j _ => ?_)
    · obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
      exact ⟨j, trivial, Ioo_subset_Ioo_right hj.le⟩
    · exact ⟨1 / ((j : ℝ) + 1), Nat.one_div_pos_of_nat, subset_rfl⟩
  have hleft : ∀ t k : ℝ, 0 < k → ContinuousWithinAt
      (fun k : ℝ => ENNReal.ofReal ((G t - G (t - k)) / k)) (Iio k) k := by
    intro t k hk
    have hGk : ContinuousWithinAt (fun x : ℝ => G (t - x)) (Iio k) k := by
      have h1 : ContinuousWithinAt G (Ioi (t - k)) (t - k) :=
        continuousWithinAt_Ioi_iff_Ici.2 (hG_cont (t - k))
      refine h1.comp (continuous_const.sub continuous_id).continuousWithinAt ?_
      intro x hx
      simp only [mem_Ioi, mem_Iio] at hx ⊢
      linarith
    exact ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
      ((continuousWithinAt_const.sub hGk).div continuousWithinAt_id hk.ne')
  have hrat : ∀ t δ : ℝ, (⨅ k ∈ Ioo 0 δ, ENNReal.ofReal ((G t - G (t - k)) / k)) =
      ⨅ (q : ℚ) (_ : (q : ℝ) ∈ Ioo 0 δ), ENNReal.ofReal ((G t - G (t - q)) / q) := by
    intro t δ
    refine le_antisymm (le_iInf₂ fun q hq => iInf₂_le (q : ℝ) hq) (le_iInf₂ fun k hk => ?_)
    have hex : ∀ n : ℕ, ∃ q : ℚ, max 0 (k - 1 / ((n : ℝ) + 1)) < q ∧ (q : ℝ) < k := fun n =>
      exists_rat_btwn (max_lt hk.1 (sub_lt_self k Nat.one_div_pos_of_nat))
    choose q hq_lo hq_hi using hex
    have hq_tendsto : Tendsto (fun n => (q n : ℝ)) atTop (𝓝[<] k) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall hq_hi)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => k - 1 / ((n : ℝ) + 1))
        (h := fun _ => k) ?_ tendsto_const_nhds
        (fun n => (le_max_right _ _).trans (hq_lo n).le) (fun n => (hq_hi n).le)
      simpa using (tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := k)).sub
        tendsto_one_div_add_atTop_nhds_zero_nat
    refine ge_of_tendsto' ((hleft t k hk.1).tendsto.comp hq_tendsto) fun n => ?_
    exact iInf₂_le (q n) ⟨(le_max_left _ _).trans_lt (hq_lo n), (hq_hi n).trans hk.2⟩
  have hformula : (fun t : ℝ => liminf (fun k : ℝ => ENNReal.ofReal ((G t - G (t - k)) / k))
      (𝓝[>] 0)) = fun t => ⨆ j : ℕ, ⨅ (q : ℚ) (_ : (q : ℝ) ∈ Ioo 0 (1 / ((j : ℝ) + 1))),
        ENNReal.ofReal ((G t - G (t - q)) / q) := by
    funext t
    rw [hbasis.liminf_eq_iSup_iInf]
    simp only [iSup_true]
    exact iSup_congr fun j => hrat t _
  rw [hformula]
  have hGm : Measurable G := hG.measurable
  refine Measurable.iSup fun j => Measurable.iInf fun q => Measurable.iInf_Prop _ ?_
  exact ENNReal.measurable_ofReal.comp
    ((hGm.sub (hGm.comp (measurable_id.sub_const _))).div_const _)
private theorem lintegral_lowerLeftDini_le :
    ∀ G : ℝ → ℝ, Monotone G → ∀ a b : ℝ, a ≤ b →
      ∫⁻ t in Ioo a b, liminf (fun k : ℝ => ENNReal.ofReal ((G t - G (t - k)) / k)) (𝓝[>] 0) ≤
        ENNReal.ofReal (G b - G a) := by
  intro G hG a b hab
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δ n := fun n => Nat.one_div_pos_of_nat
  have hδ_lim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hδ_tendsto : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ_lim
      (Eventually.of_forall hδ_pos)
  set F : ℕ → ℝ → ℝ≥0∞ := fun n => (Ioi (a + δ n)).indicator
    (fun t => ENNReal.ofReal ((G t - G (t - δ n)) / δ n)) with hF_def
  have hGm : Measurable G := hG.measurable
  have hF_meas : ∀ n, Measurable (F n) := fun n =>
    (ENNReal.measurable_ofReal.comp
      ((hGm.sub (hGm.comp (measurable_id.sub_const _))).div_const _)).indicator measurableSet_Ioi
  have hpt : ∀ t ∈ Ioo a b,
      liminf (fun k : ℝ => ENNReal.ofReal ((G t - G (t - k)) / k)) (𝓝[>] 0) ≤
        liminf (fun n => F n t) atTop := by
    intro t ht
    refine hδ_tendsto.liminf_le_liminf_comp.trans_eq (liminf_congr ?_)
    filter_upwards [(tendsto_order.1 hδ_lim).2 _ (sub_pos.2 ht.1)] with n hn
    have hmem : t ∈ Ioi (a + δ n) := by
      simp only [mem_Ioi]
      linarith
    simp only [hF_def, Function.comp_apply, indicator_of_mem hmem]
  have hbound : ∀ n, ∫⁻ t in Ioo a b, F n t ≤ ENNReal.ofReal (G b - G a) := by
    intro n
    have hc : 0 < δ n := hδ_pos n
    simp only [hF_def]
    rw [setLIntegral_indicator measurableSet_Ioi, inter_comm, Ioo_inter_Ioi,
      max_eq_right (by linarith : a ≤ a + δ n)]
    rcases le_or_gt b (a + δ n) with hb | hb
    · rw [Ioo_eq_empty (not_lt.2 hb), setLIntegral_empty]
      exact zero_le
    have hGc : Monotone (fun t => G (t - δ n)) := fun x y hxy => hG (by linarith)
    have hint : IntervalIntegrable (fun t => (G t - G (t - δ n)) / δ n) volume (a + δ n) b :=
      (hG.intervalIntegrable.sub hGc.intervalIntegrable).div_const _
    have hintOn : IntegrableOn (fun t => (G t - G (t - δ n)) / δ n) (Ioo (a + δ n) b) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).1 hint).mono_set Ioo_subset_Ioc_self
    have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo (a + δ n) b)]
        (fun t => (G t - G (t - δ n)) / δ n) :=
      Eventually.of_forall fun t => div_nonneg (sub_nonneg.2 (hG (by linarith))) hc.le
    have hreal : ∫ t in Ioo (a + δ n) b, (G t - G (t - δ n)) / δ n ≤ G b - G a := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb.le,
        intervalIntegral.integral_div,
        intervalIntegral.integral_sub hG.intervalIntegrable hGc.intervalIntegrable,
        intervalIntegral.integral_comp_sub_right G (δ n), add_sub_cancel_right, div_le_iff₀ hc]
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hG.intervalIntegrable (μ := volume) (a := a + δ n) (b := b - δ n))
        (hG.intervalIntegrable (μ := volume) (a := b - δ n) (b := b))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hG.intervalIntegrable (μ := volume) (a := a) (b := a + δ n))
        (hG.intervalIntegrable (μ := volume) (a := a + δ n) (b := b - δ n))
      have h3 : ∫ x in (b - δ n)..b, G x ≤ δ n * G b := by
        have := intervalIntegral.integral_mono_on (μ := volume) (by linarith : b - δ n ≤ b)
          hG.intervalIntegrable intervalIntegrable_const (fun x hx => hG hx.2)
        simpa [intervalIntegral.integral_const] using this
      have h4 : δ n * G a ≤ ∫ x in a..(a + δ n), G x := by
        have := intervalIntegral.integral_mono_on (μ := volume) (by linarith : a ≤ a + δ n)
          intervalIntegrable_const hG.intervalIntegrable (fun x hx => hG hx.1)
        simpa [intervalIntegral.integral_const] using this
      linarith
    calc ∫⁻ t in Ioo (a + δ n) b, ENNReal.ofReal ((G t - G (t - δ n)) / δ n)
        = ENNReal.ofReal (∫ t in Ioo (a + δ n) b, (G t - G (t - δ n)) / δ n) :=
          (ofReal_integral_eq_lintegral_ofReal hintOn hnonneg).symm
      _ ≤ ENNReal.ofReal (G b - G a) := ENNReal.ofReal_le_ofReal hreal
  calc ∫⁻ t in Ioo a b, liminf (fun k : ℝ => ENNReal.ofReal ((G t - G (t - k)) / k)) (𝓝[>] 0)
      ≤ ∫⁻ t in Ioo a b, liminf (fun n => F n t) atTop := setLIntegral_mono' measurableSet_Ioo hpt
    _ ≤ liminf (fun n => ∫⁻ t in Ioo a b, F n t) atTop := lintegral_liminf_le hF_meas
    _ ≤ ENNReal.ofReal (G b - G a) := liminf_le_of_frequently_le' (Frequently.of_forall hbound)
private theorem density_le_lowerLeftDini : ∀ (ν : Measure ℝ) (a b : ℝ), ν (Ioo a b) ≠ ∞ → ∀ t ∈ Ioo a b, liminf (fun h : ℝ => ν (Icc (t - h) t) / ENNReal.ofReal h) (𝓝[>] 0) ≤ liminf (fun k : ℝ => ENNReal.ofReal (((ν (Ioo a b ∩ Iic t)).toReal - (ν (Ioo a b ∩ Iic (t - k))).toReal) / k)) (𝓝[>] 0) := by
  intro ν a b hν t ht
  obtain ⟨hat, htb⟩ := ht
  have hfin : ∀ r : ℝ, ν (Ioo a b ∩ Iic r) ≠ ∞ := fun r =>
    ne_top_of_le_ne_top hν (measure_mono inter_subset_left)
  have hmono : ∀ r r' : ℝ, r ≤ r' →
      (ν (Ioo a b ∩ Iic r)).toReal ≤ (ν (Ioo a b ∩ Iic r')).toReal := fun r r' hr =>
    ENNReal.toReal_mono (hfin r') (measure_mono (inter_subset_inter_right _ (Iic_subset_Iic.2 hr)))
  have hincr : ∀ s' s : ℝ, s' ≤ s → ν (Ioo a b ∩ Ioc s' s) =
      ENNReal.ofReal ((ν (Ioo a b ∩ Iic s)).toReal - (ν (Ioo a b ∩ Iic s')).toReal) := by
    intro s' s hs
    have hunion : Ioo a b ∩ Iic s = (Ioo a b ∩ Iic s') ∪ (Ioo a b ∩ Ioc s' s) := by
      ext x
      simp only [mem_inter_iff, mem_union, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨hx, hxs⟩
        by_cases hxs' : x ≤ s'
        · exact Or.inl ⟨hx, hxs'⟩
        · exact Or.inr ⟨hx, lt_of_not_ge hxs', hxs⟩
      · rintro (⟨hx, hxs'⟩ | ⟨hx, -, hxs⟩)
        · exact ⟨hx, hxs'.trans hs⟩
        · exact ⟨hx, hxs⟩
    have hdisj : Disjoint (Ioo a b ∩ Iic s') (Ioo a b ∩ Ioc s' s) := by
      rw [Set.disjoint_left]
      rintro x ⟨-, hx₁⟩ ⟨-, hx₂, -⟩
      exact absurd hx₁ (not_le.2 hx₂)
    have hB : ν (Ioo a b ∩ Ioc s' s) ≠ ∞ :=
      ne_top_of_le_ne_top hν (measure_mono inter_subset_left)
    have hadd : (ν (Ioo a b ∩ Iic s)).toReal =
        (ν (Ioo a b ∩ Iic s')).toReal + (ν (Ioo a b ∩ Ioc s' s)).toReal := by
      rw [hunion, measure_union hdisj (measurableSet_Ioo.inter measurableSet_Ioc),
        ENNReal.toReal_add (hfin s') hB]
    rw [← ENNReal.ofReal_toReal hB, hadd, add_sub_cancel_left]
  have hband : ∀ c : ℝ, 1 < c → ∀ᶠ k in 𝓝[>] (0 : ℝ),
      ν (Icc (t - k / c) t) / ENNReal.ofReal (k / c) ≤ ENNReal.ofReal c * ENNReal.ofReal
        (((ν (Ioo a b ∩ Iic t)).toReal - (ν (Ioo a b ∩ Iic (t - k))).toReal) / k) := by
    intro c hc
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hat)] with k hk
    obtain ⟨hk0, hkt⟩ := hk
    have hc0 : 0 < c := zero_lt_one.trans hc
    have hhk : k / c < k := div_lt_self hk0 hc
    have hsub : Icc (t - k / c) t ⊆ Ioo a b ∩ Ioc (t - k) t := by
      rintro x ⟨hx₁, hx₂⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, hx₂⟩
    have hΔ0 : 0 ≤ ((ν (Ioo a b ∩ Iic t)).toReal - (ν (Ioo a b ∩ Iic (t - k))).toReal) / k :=
      div_nonneg (sub_nonneg.2 (hmono _ _ (by linarith))) hk0.le
    apply ENNReal.div_le_of_le_mul
    calc ν (Icc (t - k / c) t) ≤ ν (Ioo a b ∩ Ioc (t - k) t) := measure_mono hsub
      _ = ENNReal.ofReal (c * (((ν (Ioo a b ∩ Iic t)).toReal -
            (ν (Ioo a b ∩ Iic (t - k))).toReal) / k) * (k / c)) := by
        rw [hincr _ _ (by linarith)]
        congr 1
        field_simp
      _ = _ := by
        rw [ENNReal.ofReal_mul (mul_nonneg hc0.le hΔ0), ENNReal.ofReal_mul hc0.le]
  have hc_bound : ∀ c : ℝ, 1 < c →
      liminf (fun h : ℝ => ν (Icc (t - h) t) / ENNReal.ofReal h) (𝓝[>] 0) ≤
        ENNReal.ofReal c * liminf (fun k : ℝ => ENNReal.ofReal
          (((ν (Ioo a b ∩ Iic t)).toReal - (ν (Ioo a b ∩ Iic (t - k))).toReal) / k)) (𝓝[>] 0) := by
    intro c hc
    have hc0 : 0 < c := zero_lt_one.trans hc
    have htend : Tendsto (fun k : ℝ => k / c) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun k : ℝ => k / c) (𝓝 0) (𝓝 (0 / c)) := tendsto_id.div_const c
        rw [zero_div] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with k hk
        exact div_pos hk hc0
    calc liminf (fun h : ℝ => ν (Icc (t - h) t) / ENNReal.ofReal h) (𝓝[>] 0)
        ≤ liminf (fun k : ℝ => ν (Icc (t - k / c) t) / ENNReal.ofReal (k / c)) (𝓝[>] 0) :=
          htend.liminf_le_liminf_comp
      _ ≤ liminf (fun k : ℝ => ENNReal.ofReal c * ENNReal.ofReal
            (((ν (Ioo a b ∩ Iic t)).toReal - (ν (Ioo a b ∩ Iic (t - k))).toReal) / k)) (𝓝[>] 0) :=
          liminf_le_liminf (hband c hc)
      _ = _ := ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top
  set D := liminf (fun k : ℝ => ENNReal.ofReal
    (((ν (Ioo a b ∩ Iic t)).toReal - (ν (Ioo a b ∩ Iic (t - k))).toReal) / k)) (𝓝[>] 0)
  rcases eq_or_ne D ∞ with hD | hD
  · rw [hD]
    exact le_top
  · have h1 : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
    have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1)) * D) atTop (𝓝 D) := by
      simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inr hD)
    refine ge_of_tendsto h2 (Eventually.of_forall fun n => hc_bound _ ?_)
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
private theorem density_majorant :
    ∀ (ν : Measure ℝ) (a b : ℝ), a < b → ∃ g : ℝ → ℝ≥0∞, Measurable g ∧
      (∀ t ∈ Ioo a b,
        liminf (fun h : ℝ => ν (Icc (t - h) t) / ENNReal.ofReal h) (𝓝[>] 0) ≤ g t) ∧
      ∫⁻ t in Ioo a b, g t ≤ ν (Ioo a b) := by
  intro ν a b hab
  by_cases hQ : ν (Ioo a b) = ∞
  · exact ⟨fun _ => ∞, measurable_const, fun _ _ => le_top, by rw [hQ]; exact le_top⟩
  obtain ⟨hG_mono, hG_right⟩ := distribution_mono_rightcont ν a b hQ
  set G : ℝ → ℝ := fun r => (ν (Ioo a b ∩ Iic r)).toReal
  set D : ℝ → ℝ≥0∞ := fun t =>
    liminf (fun k : ℝ => ENNReal.ofReal ((G t - G (t - k)) / k)) (𝓝[>] 0)
  refine ⟨(Ioo a b).indicator D,
    (lowerLeftDini_measurable G hG_mono hG_right).indicator
      measurableSet_Ioo, fun t ht => ?_, ?_⟩
  · rw [Set.indicator_of_mem ht]
    exact density_le_lowerLeftDini ν a b hQ t ht
  · have hGa : G a = 0 := by
      have h : Ioo a b ∩ Iic a = ∅ :=
        eq_empty_of_forall_notMem fun x (hx : x ∈ Ioo a b ∩ Iic a) => not_le.2 hx.1.1 hx.2
      simp only [G, h, measure_empty, ENNReal.toReal_zero]
    have hGb : G b = (ν (Ioo a b)).toReal := by
      have h : Ioo a b ∩ Iic b = Ioo a b := inter_eq_left.2 fun x (hx : x ∈ Ioo a b) => hx.2.le
      simp only [G, h]
    rw [setLIntegral_congr_fun measurableSet_Ioo fun t ht => Set.indicator_of_mem ht D]
    calc ∫⁻ t in Ioo a b, D t ≤ ENNReal.ofReal (G b - G a) :=
          lintegral_lowerLeftDini_le G hG_mono a b hab.le
      _ = ν (Ioo a b) := by rw [hGa, hGb, sub_zero, ENNReal.ofReal_toReal hQ]
private theorem representation_unique :
    ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin P)))
      (v₁ v₂ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k),
      (∀ ω : TestFormOn U k,
        Integrable (fun x => v₁ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) μ₁) →
      (∀ ω : TestFormOn U k,
        Integrable (fun x => v₂ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) μ₂) →
      ∀ W : Set (EuclideanSpace ℝ (Fin P)), IsOpen W →
      (∀ ω : TestFormOn U k, tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ W →
        ∫ x, v₁ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ₁ =
          ∫ x, v₂ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ₂) →
      ∀ A : Set (EuclideanSpace ℝ (Fin P)), MeasurableSet A → ∀ ω : TestFormOn U k,
        tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ W →
        ∫ x in A, v₁ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ₁ =
          ∫ x in A, v₂ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ₂ := by
  intro P k U hU μ₁ μ₂ v₁ v₂ hint₁ hint₂ W hW heq A hA ω hωW
  have hωs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) :=
    ω.property.1.1
  have hωc : HasCompactSupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) := ω.property.1.2
  obtain ⟨O, hO, hωO, hOUW, hOc⟩ := exists_open_between_and_isCompact_closure hωc.isCompact
    (hU.inter hW) (subset_inter ω.property.2 hωW)
  have hOU : closure O ⊆ U := hOUW.trans inter_subset_left
  have hOW : closure O ⊆ W := hOUW.trans inter_subset_right
  have hOm : MeasurableSet (closure O) := isClosed_closure.measurableSet
  have hωz : ∀ x, x ∉ O → (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = 0 :=
    fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hωO h)
  let dx : IncreasingMultiIndex k P → Covector (EuclideanSpace ℝ (Fin P)) k :=
    fun β => wedgeCovectors k fun j => EuclideanSpace.proj (β j)
  let g : (EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k) → IncreasingMultiIndex k P → EuclideanSpace ℝ (Fin P) → ℝ :=
    fun v β => (closure O).indicator fun x => v x (dx β)
  have hg : ∀ (μ : Measure (EuclideanSpace ℝ (Fin P))) (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k),
      (∀ ω : TestFormOn U k,
        Integrable (fun x => v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) μ) →
      ∀ β, Integrable (g v β) μ := fun μ v hv β =>
    (integrableOn_apply P k U hU μ v hv (closure O) hOc hOU
      (dx β)).integrable_indicator hOm
  have hsmooth : ∀ β, ∀ φ : EuclideanSpace ℝ (Fin P) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ O →
      ∫ x, φ x * g v₁ β x ∂μ₁ = ∫ x, φ x * g v₂ β x ∂μ₂ := by
    intro β φ hφ hφc hφO
    have hφs : tsupport (fun x => φ x • dx β) ⊆ closure O :=
      (tsupport_smul_subset_left φ fun _ => dx β).trans (hφO.trans subset_closure)
    let η : TestFormOn U k := ⟨fun x => φ x • dx β,
      ⟨⟨hφ.smul contDiff_const, hφc.smul_right⟩, hφs.trans hOU⟩⟩
    have hη : ∀ (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k) (x : EuclideanSpace ℝ (Fin P)),
        v x ((η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) = φ x * g v β x := by
      intro v x
      change v x (φ x • dx β) = φ x * (closure O).indicator (fun x => v x (dx β)) x
      rw [map_smul, smul_eq_mul]
      by_cases hx : x ∈ closure O
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx,
          image_eq_zero_of_notMem_tsupport fun h => hx (subset_closure (hφO h)), zero_mul,
          mul_zero]
    simp_rw [← hη]
    exact heq η (hφs.trans hOW)
  have hbdd : ∀ β, ∀ h : EuclideanSpace ℝ (Fin P) → ℝ, Measurable h → (∃ C : ℝ, ∀ x, |h x| ≤ C) →
      (∀ x, x ∉ O → h x = 0) → ∫ x, h x * g v₁ β x ∂μ₁ = ∫ x, h x * g v₂ β x ∂μ₂ :=
    fun β => integral_mul_eq_of_continuous_compactSupport_eq P μ₁ μ₂ _ _ (hg μ₁ v₁ hint₁ β)
      (hg μ₂ v₂ hint₂ β) O hO
      (integral_mul_eq_of_smooth_compactSupport_eq P μ₁ μ₂ _ _ (hg μ₁ v₁ hint₁ β)
        (hg μ₂ v₂ hint₂ β) O hO (hsmooth β))
  let a : IncreasingMultiIndex k P → EuclideanSpace ℝ (Fin P) → ℝ := fun β =>
    A.indicator fun x => euclideanCovectorCoordinate ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) β
  have hac : ∀ β, Continuous fun x =>
      euclideanCovectorCoordinate ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) β := fun β =>
    hωs.continuous.eval_const _
  have ham : ∀ β, Measurable (a β) := fun β => (hac β).measurable.indicator hA
  have hab : ∀ β, ∃ C : ℝ, ∀ x, ‖a β x‖ ≤ C := by
    intro β
    obtain ⟨C, hC⟩ := (hac β).bounded_above_of_compact_support
      (hωc.comp_left (g := fun α => euclideanCovectorCoordinate α β) rfl)
    exact ⟨C, fun x => (norm_indicator_le_norm_self _ x).trans (hC x)⟩
  have ha0 : ∀ β x, x ∉ O → a β x = 0 := by
    intro β x hx
    simp [a, euclideanCovectorCoordinate, hωz x hx]
  have hpt : ∀ (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k) (x : EuclideanSpace ℝ (Fin P)),
      A.indicator (fun x => v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) x =
        ∑ β, a β x * g v β x := by
    intro v x
    by_cases hxO : x ∈ closure O
    · by_cases hxA : x ∈ A
      · simp only [a, g, indicator_of_mem hxA, indicator_of_mem hxO]
        conv_lhs => rw [covector_expansion P k
          ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)]
        simp only [map_sum, map_smul, smul_eq_mul, dx]
      · simp [a, indicator_of_notMem hxA]
    · simp [g, hxO, hωz x fun h => hxO (subset_closure h)]
  have hsum : ∀ (μ : Measure (EuclideanSpace ℝ (Fin P))) (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k),
      (∀ ω : TestFormOn U k,
        Integrable (fun x => v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) μ) →
      ∫ x in A, v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ =
        ∑ β, ∫ x, a β x * g v β x ∂μ := by
    intro μ v hv
    rw [← integral_indicator hA]
    calc ∫ x, A.indicator (fun x => v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) x ∂μ
        = ∫ x, ∑ β, a β x * g v β x ∂μ := integral_congr_ae (Eventually.of_forall (hpt v))
      _ = ∑ β, ∫ x, a β x * g v β x ∂μ := integral_finsetSum _ fun β _ => by
          obtain ⟨C, hC⟩ := hab β
          exact (hg μ v hv β).bdd_mul (ham β).aestronglyMeasurable (Eventually.of_forall hC)
  rw [hsum μ₁ v₁ hint₁, hsum μ₂ v₂ hint₂]
  refine Finset.sum_congr rfl fun β _ => hbdd β (a β) (ham β) ?_ (ha0 β)
  obtain ⟨C, hC⟩ := hab β
  exact ⟨C, fun x => (Real.norm_eq_abs (a β x)).symm.le.trans (hC x)⟩
theorem mass_bound : ∀ (P m : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ T : CurrentOn U (m + 1), (∀ W, IsCompactlyContainedOpen W U → T.massOn W < ∞ ∧ T.boundary.massOn W < ∞) → ∀ (f : EuclideanSpace ℝ (Fin P) → ℝ) (L : ℝ≥0), LipschitzOnWith L f U → ∀ S : ℝ → CurrentOn U m, (∀ t, CurrentOn.IsSlice T f t (S t)) → ∀ W, IsOpen W → W ⊆ U → ∀ LW : ℝ≥0, (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin P))), x ∈ W → ‖fderiv ℝ f x‖₊ ≤ LW) → ∀ a b : ℝ, a < b → ∀ R : CurrentOn U (m + 1), CurrentOn.IsRestriction T {x | x ∈ U ∧ a < f x ∧ f x < b} R → ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ t ∈ Ioo a b, (S t).massOn W ≤ g t) ∧ ∫⁻ t in Ioo a b, g t ≤ (LW : ℝ≥0∞) * R.massOn W := by
  intro P m U hU T hT f L hf S hS W hW hWU LW hLW a b hab R hR
  obtain ⟨μ, v, hrep, -, hfin, hnorm, -, hmass⟩ :=
    mass_representation P (m + 1) U hU T fun W' hW' => (hT W' hW').1
  obtain ⟨hA, μR, vR, hrepR, hRA⟩ := hR
  have hR' : ∀ ω : TestFormOn U (m + 1), R ω = ∫ x in {x | x ∈ U ∧ a < f x ∧ f x < b},
      v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) x) ∂μ := by
    intro ω
    rw [hRA ω]
    exact representation_unique P (m + 1) U hU μR μ vR v
      (fun ω => (hrepR ω).1) (fun ω => (hrep ω).1) univ isOpen_univ
      (fun ω _ => (hrepR ω).2.symm.trans (hrep ω).2) _ hA ω (subset_univ _)
  have hRmass : R.massOn W = μ (W ∩ {x | x ∈ U ∧ a < f x ∧ f x < b}) :=
    hmass _ hA R hR' W hW hWU
  have hfm : AEMeasurable f (μ.restrict W) :=
    (hf.continuousOn.mono hWU).aemeasurable hW.measurableSet
  have hν : ∀ s : Set ℝ, MeasurableSet s → (μ.restrict W).map f s = μ (W ∩ f ⁻¹' s) := by
    intro s hs
    rw [Measure.map_apply_of_aemeasurable hfm hs, Measure.restrict_apply' hW.measurableSet,
      inter_comm]
  obtain ⟨g₀, hg₀, hg₀le, hg₀int⟩ :=
    density_majorant ((μ.restrict W).map f) a b hab
  refine ⟨fun t => (LW : ℝ≥0∞) * g₀ t, hg₀.const_mul _, fun t ht => ?_, ?_⟩
  · have hden : (fun h : ℝ => μ (W ∩ f ⁻¹' Icc (t - h) t) / ENNReal.ofReal h) =
        fun h : ℝ => (μ.restrict W).map f (Icc (t - h) t) / ENNReal.ofReal h := by
      funext h
      rw [hν _ measurableSet_Icc]
    calc (S t).massOn W
        ≤ (LW : ℝ≥0∞) *
            liminf (fun h : ℝ => μ (W ∩ f ⁻¹' Icc (t - h) t) / ENNReal.ofReal h) (𝓝[>] 0) :=
          pointwise P m U hU T μ v hrep hfin hnorm f L hf t (S t) (hS t)
            W hW hWU LW hLW
      _ ≤ (LW : ℝ≥0∞) * g₀ t := by
          rw [hden]
          exact mul_le_mul_right (hg₀le t ht) _
  · have hWab : W ∩ f ⁻¹' Ioo a b = W ∩ {x | x ∈ U ∧ a < f x ∧ f x < b} := by
      ext x
      constructor
      · rintro ⟨hx, h⟩
        exact ⟨hx, hWU hx, h⟩
      · rintro ⟨hx, -, h⟩
        exact ⟨hx, h⟩
    calc ∫⁻ t in Ioo a b, (LW : ℝ≥0∞) * g₀ t
        = (LW : ℝ≥0∞) * ∫⁻ t in Ioo a b, g₀ t := lintegral_const_mul _ hg₀
      _ ≤ (LW : ℝ≥0∞) * (μ.restrict W).map f (Ioo a b) := mul_le_mul_right hg₀int _
      _ = (LW : ℝ≥0∞) * R.massOn W := by
          rw [hν _ measurableSet_Ioo, hWab, hRmass]

end

end DifferentialGeometry.Analysis.GeometricMeasure.Slicing
