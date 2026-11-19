/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Monotonicity.LpMonotonicity

@[expose] public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem exists_density_bound_constants : ∀ (n : ℕ) (κ ω : ℝ), 0 < κ → 0 < ω → ∃ δP CP : ℝ, 0 < δP ∧ δP ≤ 1 / 16 ∧ δP ≤ κ ∧ 0 < CP ∧ CP * δP ≤ 1 / 2 ∧ ∀ t : ℝ, 0 < t → t ≤ δP → Real.exp (2 * (t / κ)) * ((1 + t) / (1 - 4 * t) ^ n * ω) + 2 * Real.exp (t / κ) * (t / κ) ≤ (1 + CP * t) * ω ∧ (1 - CP * t) * ω ≤ Real.exp (-(t / κ)) * (ω - t / κ) ∧ Real.exp (t / κ) * (Real.exp (t / κ) * ((1 + t) / (1 - 4 * t) ^ n * ω) + t / κ - ω) ≤ CP * ω * t := by
  intro n κ ω hκ hω
  obtain ⟨t₀, ht₀pos, ht₀le, ht₀κ⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 16 ∧ t₀ ≤ κ :=
    ⟨min (1 / 16) κ, lt_min (by norm_num) hκ, min_le_left _ _, min_le_right _ _⟩
  have hsub : Icc (0 : ℝ) t₀ ⊆ Ioo (-1 / 24 : ℝ) (1 / 4) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have key : ∀ G : ℝ → ℝ, ContDiffOn ℝ 1 G (Ioo (-1 / 24 : ℝ) (1 / 4)) →
      ∃ A : ℝ, ∀ t ∈ Icc (0 : ℝ) t₀, |G t - G 0| ≤ A * t := by
    intro G hG
    have hcont : ContinuousOn (deriv G) (Ioo (-1 / 24 : ℝ) (1 / 4)) :=
      hG.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
    obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t₀)).exists_bound_of_continuousOn
      (hcont.mono hsub)
    refine ⟨A, fun t ht => ?_⟩
    have hdiff : ∀ x ∈ Icc (0 : ℝ) t₀, DifferentiableAt ℝ G x := fun x hx =>
      (hG.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds (hsub hx))
    have h := (convex_Icc (0 : ℝ) t₀).norm_image_sub_le_of_norm_deriv_le hdiff hA
      (left_mem_Icc.2 ht₀pos.le) ht
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h
  have hden : ∀ x ∈ Ioo (-1 / 24 : ℝ) (1 / 4), (1 - 4 * x) ^ n ≠ 0 := fun x hx =>
    pow_ne_zero _ (by linarith [hx.2] : (0 : ℝ) < 1 - 4 * x).ne'
  have hR : ContDiffOn ℝ 1 (fun t : ℝ => (1 + t) / (1 - 4 * t) ^ n * ω)
      (Ioo (-1 / 24 : ℝ) (1 / 4)) := by
    apply ContDiffOn.mul _ contDiffOn_const
    exact ContDiffOn.fun_div (by fun_prop) (by fun_prop) hden
  have hE : ContDiff ℝ 1 (fun t : ℝ => Real.exp (t / κ)) := by fun_prop
  have hE2 : ContDiff ℝ 1 (fun t : ℝ => Real.exp (2 * (t / κ))) := by fun_prop
  obtain ⟨A₁, hA₁⟩ := key (fun t => Real.exp (2 * (t / κ)) * ((1 + t) / (1 - 4 * t) ^ n * ω) +
      2 * Real.exp (t / κ) * (t / κ)) ((hE2.contDiffOn.mul hR).add (by fun_prop))
  obtain ⟨A₂, hA₂⟩ := key (fun t => Real.exp (-(t / κ)) * (ω - t / κ)) (by fun_prop)
  obtain ⟨A₃, hA₃⟩ := key (fun t => Real.exp (t / κ) *
      (Real.exp (t / κ) * ((1 + t) / (1 - 4 * t) ^ n * ω) + t / κ - ω))
    (hE.contDiffOn.mul (((hE.contDiffOn.mul hR).add (by fun_prop)).sub contDiffOn_const))
  obtain ⟨A, hA1, hA2, hA3⟩ : ∃ A : ℝ, A₁ ≤ A ∧ A₂ ≤ A ∧ A₃ ≤ A :=
    ⟨max (max A₁ A₂) A₃, le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _), le_max_right _ _⟩
  obtain ⟨CP, hCP1, hCPA⟩ : ∃ CP : ℝ, 1 ≤ CP ∧ A ≤ CP * ω :=
    ⟨max 1 (A / ω), le_max_left _ _, (div_le_iff₀ hω).1 (le_max_right _ _)⟩
  have hCPpos : 0 < CP := lt_of_lt_of_le one_pos hCP1
  refine ⟨min t₀ (1 / (2 * CP)), CP, lt_min ht₀pos (by positivity),
    le_trans (min_le_left _ _) ht₀le, le_trans (min_le_left _ _) ht₀κ, hCPpos, ?_, ?_⟩
  · calc CP * min t₀ (1 / (2 * CP)) ≤ CP * (1 / (2 * CP)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hCPpos.le
      _ = 1 / 2 := by field_simp
  · intro t ht htδ
    have htI : t ∈ Icc (0 : ℝ) t₀ := ⟨ht.le, le_trans htδ (min_le_left _ _)⟩
    have h1 := hA₁ t htI
    have h2 := hA₂ t htI
    have h3 := hA₃ t htI
    simp only [zero_div, mul_zero, neg_zero, Real.exp_zero, add_zero, sub_zero, one_pow, div_one,
      one_mul, mul_one, sub_self] at h1 h2 h3
    have hAt : A * t ≤ CP * ω * t := mul_le_mul_of_nonneg_right hCPA ht.le
    have h1' : A₁ * t ≤ A * t := mul_le_mul_of_nonneg_right hA1 ht.le
    have h2' : A₂ * t ≤ A * t := mul_le_mul_of_nonneg_right hA2 ht.le
    have h3' : A₃ * t ≤ A * t := mul_le_mul_of_nonneg_right hA3 ht.le
    refine ⟨?_, ?_, ?_⟩
    · linarith [(abs_le.1 h1).2]
    · linarith [(abs_le.1 h2).1]
    · linarith [le_abs_self (Real.exp (t / κ) *
        (Real.exp (t / κ) * ((1 + t) / (1 - 4 * t) ^ n * ω) + t / κ - ω))]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem exists_center_density : ∀ (n : ℕ) (μ : Measure E) (y : E) (F : ℝ → ℝ) (R Λ α : ℝ), 0 < R → 0 < α → μ (closedBall y R) < ⊤ → (∀ r ∈ Ioo 0 R, Real.exp (-Λ) ≤ F r ∧ F r ≤ Real.exp Λ ∧ |F r - 1| ≤ Λ * (r / R) ^ α) → (∀ s r : ℝ, 0 < s → s ≤ r → r < R → F s * (s ^ n)⁻¹ * (μ (closedBall y s)).toReal + F s - 1 ≤ F r * (r ^ n)⁻¹ * (μ (closedBall y r)).toReal + F r - 1) → ∃ t : ℝ, 0 ≤ t ∧ Tendsto (fun r : ℝ => μ (closedBall y r) / ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal t)) ∧ ∀ r ∈ Ioo 0 R, euclideanUnitBallVolume n * t ≤ F r * (r ^ n)⁻¹ * (μ (closedBall y r)).toReal + F r - 1 := by
  intro n μ y F R Λ α hR hα hfin hF hmono0
  set Φ := fun r : ℝ => F r * (r ^ n)⁻¹ * (μ (closedBall y r)).toReal + F r - 1 with hΦ
  have hmono : MonotoneOn Φ (Ioo 0 R) := fun s hs r hr hsr => hmono0 s r hs.1 hsr hr.2
  have hne : (Ioo (0 : ℝ) R).Nonempty := ⟨R / 2, half_pos hR, half_lt_self hR⟩
  have hmfin : ∀ r ∈ Ioo 0 R, μ (closedBall y r) ≠ ⊤ := fun r hr =>
    ne_top_of_le_ne_top hfin.ne (measure_mono (closedBall_subset_closedBall hr.2.le))
  have hFpos : ∀ r ∈ Ioo 0 R, 0 < F r := fun r hr => (Real.exp_pos _).trans_le (hF r hr).1
  have hF1 : Tendsto F (𝓝[>] 0) (𝓝 1) := by
    have hlim : Tendsto (fun r : ℝ => Λ * (r / R) ^ α) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun r : ℝ => Λ * (r / R) ^ α) (𝓝 0) (𝓝 (Λ * (0 / R) ^ α)) :=
        ((tendsto_id.div_const R).rpow_const (Or.inr hα.le)).const_mul Λ
      rw [zero_div, Real.zero_rpow hα.ne', mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun r => norm_nonneg _) ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    rw [Real.norm_eq_abs]
    exact (hF r hr).2.2
  have hbdd : BddBelow (Φ '' Ioo 0 R) := by
    refine ⟨Real.exp (-Λ) - 1, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have h1 := (hF r hr).1
    have h2 : 0 ≤ F r * (r ^ n)⁻¹ * (μ (closedBall y r)).toReal :=
      mul_nonneg (mul_nonneg (hFpos r hr).le (inv_nonneg.2 (pow_nonneg hr.1.le n)))
        ENNReal.toReal_nonneg
    simp only [hΦ]
    linarith
  set L := sInf (Φ '' Ioo 0 R)
  have hΦL : Tendsto Φ (𝓝[>] 0) (𝓝 L) := hmono.tendsto_nhdsWithin_Ioo_right hne hbdd
  set g := fun r : ℝ => (r ^ n)⁻¹ * (μ (closedBall y r)).toReal with hg_def
  have hg : Tendsto g (𝓝[>] 0) (𝓝 L) := by
    have h := ((hΦL.add_const 1).div hF1 one_ne_zero).sub_const 1
    have heq : (fun r => (Φ r + 1) / F r - 1) =ᶠ[𝓝[>] 0] g := by
      filter_upwards [Ioo_mem_nhdsGT hR] with r hr
      have hFr : F r ≠ 0 := (hFpos r hr).ne'
      simp only [hΦ, hg_def]
      field_simp
      ring
    simpa using h.congr' heq
  have hL0 : 0 ≤ L := by
    apply ge_of_tendsto hg
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_nonneg (inv_nonneg.2 (pow_nonneg (le_of_lt hr) n)) ENNReal.toReal_nonneg
  have hω : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  refine ⟨L / euclideanUnitBallVolume n, div_nonneg hL0 hω.le, ?_, ?_⟩
  · have h := ENNReal.tendsto_ofReal (hg.div_const (euclideanUnitBallVolume n))
    apply h.congr'
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    have hr0 : 0 < euclideanUnitBallVolume n * r ^ n := mul_pos hω (pow_pos hr.1 n)
    rw [← ENNReal.ofReal_toReal (hmfin r hr), ← ENNReal.ofReal_div_of_pos hr0]
    congr 1
    simp only [hg_def]
    field_simp
  · intro r hr
    rw [mul_div_cancel₀ _ hω.ne']
    exact csInf_le hbdd ⟨r, hr, rfl⟩

private theorem center_density_bounds : ∀ (n : ℕ) (μ : Measure E) (g : E → ℝ) (F : ℝ → ℝ) (y : E) (ω R Λ M : ℝ), 0 < R → 0 < Λ → 0 ≤ M → g y = 0 → (∀ r ∈ Ioo 0 R, μ (closedBall y r) ≤ ENNReal.ofReal M) → (∀ r ∈ Ioo 0 R, Real.exp (-Λ) ≤ F r ∧ F r ≤ Real.exp Λ ∧ |F r - 1| ≤ Λ) → (∀ s r : ℝ, 0 < s → s ≤ r → r < R → F s * (s ^ n)⁻¹ * (μ (closedBall y s)).toReal + F s - 1 ≤ F r * (r ^ n)⁻¹ * (μ (closedBall y r)).toReal + F r - 1 ∧ ∫⁻ x in closedBall y r \ closedBall y s, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal (Real.exp Λ * ((F r * (r ^ n)⁻¹ * (μ (closedBall y r)).toReal + F r - 1) - (F s * (s ^ n)⁻¹ * (μ (closedBall y s)).toReal + F s - 1)))) → ∀ s : ℝ, 0 < s → s < R → μ (closedBall y s) ≤ ENNReal.ofReal ((Real.exp (2 * Λ) * (M / R ^ n) + 2 * Real.exp Λ * Λ) * s ^ n) ∧ ((∀ t ∈ Ioo 0 R, ω ≤ F t * (t ^ n)⁻¹ * (μ (closedBall y t)).toReal + F t - 1) → ENNReal.ofReal (Real.exp (-Λ) * (ω - Λ) * s ^ n) ≤ μ (closedBall y s) ∧ ∫⁻ x in closedBall y s, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal (Real.exp Λ * (Real.exp Λ * (M / R ^ n) + Λ - ω))) := by
  intro n μ g F y ω R Λ M hR _ hM hgy hμ hF hΦ s hs hsR
  have hsI : s ∈ Ioo 0 R := ⟨hs, hsR⟩
  have hexp_pos : 0 < Real.exp Λ := Real.exp_pos Λ
  have hexpn_pos : 0 < Real.exp (-Λ) := Real.exp_pos (-Λ)
  have hfin : ∀ r ∈ Ioo 0 R, μ (closedBall y r) ≠ ∞ := fun r hr =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hμ r hr)
  have hmM : ∀ r ∈ Ioo 0 R, (μ (closedBall y r)).toReal ≤ M := fun r hr =>
    ENNReal.toReal_le_of_le_ofReal hM (hμ r hr)
  have hm0 : ∀ r, 0 ≤ (μ (closedBall y r)).toReal := fun r => ENNReal.toReal_nonneg
  have hΦup : ∀ r ∈ Ioo 0 R, F r * (r ^ n)⁻¹ * (μ (closedBall y r)).toReal + F r - 1
      ≤ Real.exp Λ * (r ^ n)⁻¹ * M + Λ := by
    intro r hr
    obtain ⟨-, hF2, hF3⟩ := hF r hr
    have hrn : 0 < (r ^ n)⁻¹ := inv_pos.mpr (pow_pos hr.1 n)
    have h1 : F r * (r ^ n)⁻¹ * (μ (closedBall y r)).toReal ≤ Real.exp Λ * (r ^ n)⁻¹ * M :=
      calc F r * (r ^ n)⁻¹ * (μ (closedBall y r)).toReal
          ≤ Real.exp Λ * (r ^ n)⁻¹ * (μ (closedBall y r)).toReal :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF2 hrn.le) (hm0 r)
        _ ≤ Real.exp Λ * (r ^ n)⁻¹ * M :=
            mul_le_mul_of_nonneg_left (hmM r hr) (mul_pos hexp_pos hrn).le
    have h2 : F r - 1 ≤ Λ := le_trans (le_abs_self _) hF3
    linarith
  have hd : F s * (s ^ n)⁻¹ * (μ (closedBall y s)).toReal + F s - 1
      ≤ Real.exp Λ * (M / R ^ n) + Λ := by
    have hlim0 : Tendsto (fun r : ℝ => Real.exp Λ * (r ^ n)⁻¹ * M + Λ) (𝓝 R)
        (𝓝 (Real.exp Λ * (R ^ n)⁻¹ * M + Λ)) :=
      ((tendsto_const_nhds.mul (((continuous_pow n).tendsto R).inv₀
        (pow_ne_zero _ hR.ne'))).mul tendsto_const_nhds).add tendsto_const_nhds
    have hlim : Tendsto (fun r : ℝ => Real.exp Λ * (r ^ n)⁻¹ * M + Λ) (𝓝[<] R)
        (𝓝 (Real.exp Λ * (M / R ^ n) + Λ)) := by
      rw [show Real.exp Λ * (M / R ^ n) + Λ = Real.exp Λ * (R ^ n)⁻¹ * M + Λ by
        rw [div_eq_mul_inv]; ring]
      exact tendsto_nhdsWithin_of_tendsto_nhds hlim0
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hsR] with r hr
    exact le_trans (hΦ s r hs hr.1.le hr.2).1 (hΦup r ⟨lt_trans hs hr.1, hr.2⟩)
  obtain ⟨hF1, hF2, hF3⟩ := hF s hsI
  have hsn : 0 < s ^ n := pow_pos hs n
  have hx0 : 0 ≤ (s ^ n)⁻¹ * (μ (closedBall y s)).toReal :=
    mul_nonneg (inv_pos.mpr hsn).le (hm0 s)
  have hcancel : ((s ^ n)⁻¹ * (μ (closedBall y s)).toReal) * s ^ n
      = (μ (closedBall y s)).toReal := by
    field_simp
  refine ⟨?_, ?_⟩
  · have h1 : 1 - F s ≤ Λ := by
      have := neg_abs_le (F s - 1)
      linarith
    have hA : F s * ((s ^ n)⁻¹ * (μ (closedBall y s)).toReal)
        ≤ Real.exp Λ * (M / R ^ n) + 2 * Λ := by
      have : F s * (s ^ n)⁻¹ * (μ (closedBall y s)).toReal
          = F s * ((s ^ n)⁻¹ * (μ (closedBall y s)).toReal) := by ring
      linarith
    have hB : (s ^ n)⁻¹ * (μ (closedBall y s)).toReal
        ≤ Real.exp Λ * (Real.exp Λ * (M / R ^ n) + 2 * Λ) := by
      have hC : Real.exp (-Λ) * ((s ^ n)⁻¹ * (μ (closedBall y s)).toReal)
          ≤ Real.exp Λ * (M / R ^ n) + 2 * Λ :=
        le_trans (mul_le_mul_of_nonneg_right hF1 hx0) hA
      have hexpinv : Real.exp Λ * Real.exp (-Λ) = 1 := by
        rw [← Real.exp_add]; simp
      calc (s ^ n)⁻¹ * (μ (closedBall y s)).toReal
          = Real.exp Λ * (Real.exp (-Λ) * ((s ^ n)⁻¹ * (μ (closedBall y s)).toReal)) := by
            rw [← mul_assoc, hexpinv, one_mul]
        _ ≤ Real.exp Λ * (Real.exp Λ * (M / R ^ n) + 2 * Λ) :=
            mul_le_mul_of_nonneg_left hC hexp_pos.le
    have h2Λ : Real.exp (2 * Λ) = Real.exp Λ * Real.exp Λ := by
      rw [two_mul, Real.exp_add]
    have hmain : (μ (closedBall y s)).toReal
        ≤ (Real.exp (2 * Λ) * (M / R ^ n) + 2 * Real.exp Λ * Λ) * s ^ n := by
      calc (μ (closedBall y s)).toReal
          = ((s ^ n)⁻¹ * (μ (closedBall y s)).toReal) * s ^ n := hcancel.symm
        _ ≤ (Real.exp Λ * (Real.exp Λ * (M / R ^ n) + 2 * Λ)) * s ^ n :=
            mul_le_mul_of_nonneg_right hB hsn.le
        _ = (Real.exp (2 * Λ) * (M / R ^ n) + 2 * Real.exp Λ * Λ) * s ^ n := by
            rw [h2Λ]; ring
    exact (ENNReal.ofReal_toReal (hfin s hsI)).symm.trans_le (ENNReal.ofReal_le_ofReal hmain)
  · intro hω
    have hωs := hω s hsI
    refine ⟨?_, ?_⟩
    · have h2 : F s - 1 ≤ Λ := le_trans (le_abs_self _) hF3
      have hA : ω - Λ ≤ F s * ((s ^ n)⁻¹ * (μ (closedBall y s)).toReal) := by
        have : F s * (s ^ n)⁻¹ * (μ (closedBall y s)).toReal
            = F s * ((s ^ n)⁻¹ * (μ (closedBall y s)).toReal) := by ring
        linarith
      have hC : ω - Λ ≤ Real.exp Λ * ((s ^ n)⁻¹ * (μ (closedBall y s)).toReal) :=
        le_trans hA (mul_le_mul_of_nonneg_right hF2 hx0)
      have hexpinv : Real.exp (-Λ) * Real.exp Λ = 1 := by
        rw [← Real.exp_add]; simp
      have hB : Real.exp (-Λ) * (ω - Λ) ≤ (s ^ n)⁻¹ * (μ (closedBall y s)).toReal := by
        calc Real.exp (-Λ) * (ω - Λ)
            ≤ Real.exp (-Λ) * (Real.exp Λ * ((s ^ n)⁻¹ * (μ (closedBall y s)).toReal)) :=
              mul_le_mul_of_nonneg_left hC hexpn_pos.le
          _ = (s ^ n)⁻¹ * (μ (closedBall y s)).toReal := by
              rw [← mul_assoc, hexpinv, one_mul]
      have hmain : Real.exp (-Λ) * (ω - Λ) * s ^ n ≤ (μ (closedBall y s)).toReal := by
        calc Real.exp (-Λ) * (ω - Λ) * s ^ n
            ≤ ((s ^ n)⁻¹ * (μ (closedBall y s)).toReal) * s ^ n :=
              mul_le_mul_of_nonneg_right hB hsn.le
          _ = (μ (closedBall y s)).toReal := hcancel
      exact (ENNReal.ofReal_le_ofReal hmain).trans_eq (ENNReal.ofReal_toReal (hfin s hsI))
    · have hpiece : ∀ t : ℝ, 0 < t → t < s →
          ∫⁻ x in closedBall y s \ closedBall y t, ENNReal.ofReal (g x) ∂μ
            ≤ ENNReal.ofReal (Real.exp Λ * (Real.exp Λ * (M / R ^ n) + Λ - ω)) := by
        intro t ht hts
        refine le_trans (hΦ t s ht hts.le hsR).2 (ENNReal.ofReal_le_ofReal ?_)
        have hωt := hω t ⟨ht, lt_trans hts hsR⟩
        apply mul_le_mul_of_nonneg_left _ hexp_pos.le
        linarith
      have hmono : Monotone (fun k : ℕ => closedBall y s \ closedBall y (s / ((k : ℝ) + 2))) := by
        intro i j hij
        apply sdiff_subset_sdiff_right
        apply closedBall_subset_closedBall
        have hij' : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
        apply div_le_div_of_nonneg_left hs.le (by positivity)
        linarith
      have hUnion : (⋃ k : ℕ, closedBall y s \ closedBall y (s / ((k : ℝ) + 2)))
          = closedBall y s \ {y} := by
        ext x
        simp only [mem_iUnion, Set.mem_sdiff, mem_closedBall, mem_singleton_iff, not_le]
        constructor
        · rintro ⟨k, hx1, hx2⟩
          refine ⟨hx1, fun h => ?_⟩
          have : 0 < s / ((k : ℝ) + 2) := by positivity
          rw [h, dist_self] at hx2
          linarith
        · rintro ⟨hx1, hx2⟩
          have hpos : 0 < dist x y := dist_pos.mpr hx2
          obtain ⟨k, hk⟩ := exists_nat_gt (s / dist x y)
          refine ⟨k, hx1, ?_⟩
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ hpos] at hk
          nlinarith
      have hmain : ∫⁻ x in closedBall y s \ {y}, ENNReal.ofReal (g x) ∂μ
          ≤ ENNReal.ofReal (Real.exp Λ * (Real.exp Λ * (M / R ^ n) + Λ - ω)) := by
        rw [← hUnion, setLIntegral_iUnion_of_directed (fun x => ENNReal.ofReal (g x))
          hmono.directed_le]
        refine iSup_le fun k => hpiece _ (by positivity) (div_lt_self hs ?_)
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      have hsingle : ∫⁻ x in ({y} : Set E), ENNReal.ofReal (g x) ∂μ = 0 := by
        simp [hgy]
      calc ∫⁻ x in closedBall y s, ENNReal.ofReal (g x) ∂μ
          ≤ ∫⁻ x in (closedBall y s \ {y}) ∪ {y}, ENNReal.ofReal (g x) ∂μ := by
            apply lintegral_mono_set
            intro x hx
            by_cases h : x = y
            · exact Or.inr h
            · exact Or.inl ⟨hx, h⟩
        _ ≤ ∫⁻ x in closedBall y s \ {y}, ENNReal.ofReal (g x) ∂μ
            + ∫⁻ x in ({y} : Set E), ENNReal.ofReal (g x) ∂μ :=
            lintegral_union_le _ _ _
        _ ≤ ENNReal.ofReal (Real.exp Λ * (Real.exp Λ * (M / R ^ n) + Λ - ω)) := by
            rw [hsingle, add_zero]; exact hmain

private theorem allardHypotheses_subball : ∀ (n : ℕ) (p : ℝ), (n : ℝ) < p → ∀ (U : Set E) (V : Varifold n U) (H : E → E) (δ ρ : ℝ), V.allardHypotheses H p δ ρ → ∀ (z : E) (r : ℝ), 0 < r → r ≤ ρ → closedBall z r ⊆ closedBall 0 ρ → closedBall z r ⊆ U ∧ ∫⁻ x in closedBall z r, ‖H x‖ₑ ^ p ∂V.weight < ⊤ ∧ V.scaledLpNorm H p z r ≤ ENNReal.ofReal δ ∧ V.weight (closedBall z r) ≤ ENNReal.ofReal ((1 + δ) * (euclideanUnitBallVolume n * ρ ^ n)) := by
  intro n p hp U V H δ ρ hA z r hr hrρ hball
  obtain ⟨hρ, -, -, -, hU, hmass, hK⟩ := hA
  have hpn : 0 < p - n := sub_pos.mpr hp
  have hp' : 0 < 1 / p := one_div_pos.mpr ((Nat.cast_nonneg n).trans_lt hp)
  have hI : ∫⁻ x in closedBall z r, ‖H x‖ₑ ^ p ∂V.weight ≤
      ∫⁻ x in closedBall 0 ρ, ‖H x‖ₑ ^ p ∂V.weight := lintegral_mono_set hball
  have hK' : (ENNReal.ofReal (ρ ^ (p - n)) *
      ∫⁻ x in closedBall 0 ρ, ‖H x‖ₑ ^ p ∂V.weight) ^ (1 / p) ≤ ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_rpow_of_pos hρ]
    exact hK
  have hfin : ENNReal.ofReal (ρ ^ (p - n)) *
      ∫⁻ x in closedBall 0 ρ, ‖H x‖ₑ ^ p ∂V.weight < ⊤ :=
    (ENNReal.rpow_lt_top_iff_of_pos hp').mp (hK'.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hball.trans hU, ?_, ?_, (measure_mono hball).trans hmass⟩
  · exact hI.trans_lt (ENNReal.lt_top_of_mul_ne_top_right hfin.ne
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hρ _)).ne')
  · refine le_trans ?_ hK'
    rw [Varifold.scaledLpNorm, ENNReal.ofReal_rpow_of_pos hr]
    exact ENNReal.rpow_le_rpow (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow hr.le hrρ hpn.le)) hI) hp'.le

private theorem annular_monotonicity : ∀ (n : ℕ), 1 ≤ n → ∀ p : ℝ, (n : ℝ) < p → ∀ (U : Set E) (V : Varifold n U) (H : E → E), V.hasMeanCurvature H → ∀ (P : E → Grassmannian n E), AEMeasurable P V.weight → V.toMeasure = V.weight.map (fun x ↦ (x, P x)) → ∀ (y : E) (R S Λ : ℝ), 0 < R → R < S → closedBall y S ⊆ U → ∫⁻ x in closedBall y S, ‖H x‖ₑ ^ p ∂V.weight < ⊤ → 0 < Λ → Λ ≤ 1 → V.scaledLpNorm H p y R ≤ ENNReal.ofReal ((p - n) / (4 * p) * Λ) → ∃ F : ℝ → ℝ, (∀ r ∈ Ioo 0 R, Real.exp (-Λ) ≤ F r ∧ F r ≤ Real.exp Λ ∧ |F r - 1| ≤ Λ * (r / R) ^ (1 - (n : ℝ) / p)) ∧ (∀ s r : ℝ, 0 < s → s ≤ r → r < R → F s * (s ^ n)⁻¹ * (V.weight (closedBall y s)).toReal + F s - 1 ≤ F r * (r ^ n)⁻¹ * (V.weight (closedBall y r)).toReal + F r - 1 ∧ ∫⁻ x in closedBall y r \ closedBall y s, ENNReal.ofReal (‖(P x).normalProjection (x - y)‖ ^ 2 / ‖x - y‖ ^ (n + 2)) ∂V.weight ≤ ENNReal.ofReal (Real.exp Λ * ((F r * (r ^ n)⁻¹ * (V.weight (closedBall y r)).toReal + F r - 1) - (F s * (s ^ n)⁻¹ * (V.weight (closedBall y s)).toReal + F s - 1)))) ∧ ∃ t : ℝ, 0 ≤ t ∧ Tendsto (fun r : ℝ => V.weight (closedBall y r) / ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal t)) ∧ ∀ r ∈ Ioo 0 R, euclideanUnitBallVolume n * t ≤ F r * (r ^ n)⁻¹ * (V.weight (closedBall y r)).toReal + F r - 1 := by
  intro n hn p hp U V H hH P hP hVP y R S Λ hR hRS hBS hHp hΛ hΛ1 hsmall
  have hBR : closedBall y R ⊆ U := (closedBall_subset_closedBall hRS.le).trans hBS
  have hfin : V.weight (closedBall y R) < ⊤ :=
    lt_top_iff_ne_top.2 (V.weight_finite_on_compact _ (isCompact_closedBall y R) hBR)
  obtain ⟨F, G, hF, hG⟩ := Varifold.lp_monotonicity hP hVP hH hn hp hR hRS hΛ hBS hHp hsmall
  have hF' : ∀ r ∈ Ioo 0 R, Real.exp (-Λ) ≤ F r ∧ F r ≤ Real.exp Λ ∧
      |F r - 1| ≤ Λ * (r / R) ^ (1 - (n : ℝ) / p) := fun r hr ↦
    ⟨(hF r hr.1 hr.2.le).1, (hF r hr.1 hr.2.le).2.1, (hF r hr.1 hr.2.le).2.2.2 hΛ1⟩
  have hdiff : ∀ s r : ℝ, 0 < s → s ≤ r → r < R →
      Real.exp (-Λ) ≤ G s r ∧
      IntegrableOn (fun x ↦ ‖(P x).normalProjection (x - y)‖ ^ 2 / ‖x - y‖ ^ (n + 2))
        (closedBall y r \ closedBall y s) V.weight ∧
      G s r * ∫ x in closedBall y r \ closedBall y s,
          ‖(P x).normalProjection (x - y)‖ ^ 2 / ‖x - y‖ ^ (n + 2) ∂V.weight =
        (F r * (r ^ n)⁻¹ * (V.weight (closedBall y r)).toReal + F r - 1) -
          (F s * (s ^ n)⁻¹ * (V.weight (closedBall y s)).toReal + F s - 1) := by
    intro s r hs hsr hr
    obtain ⟨hG1, -, hint, hid⟩ := hG s r hs hsr hr.le
    have hA : MeasurableSet (closedBall y r \ closedBall y s) :=
      measurableSet_closedBall.diff measurableSet_closedBall
    refine ⟨hG1, (integrableOn_toMeasure_iff_of_eq_map hP hVP _ _).1 hint, ?_⟩
    have heq : ∫ z in (closedBall y r \ closedBall y s) ×ˢ (univ : Set (Grassmannian n E)),
          ‖z.2.normalProjection (z.1 - y)‖ ^ 2 / ‖z.1 - y‖ ^ (n + 2) ∂V.toMeasure =
        ∫ x in closedBall y r \ closedBall y s,
          ‖(P x).normalProjection (x - y)‖ ^ 2 / ‖x - y‖ ^ (n + 2) ∂V.weight :=
      setIntegral_toMeasure_eq_of_eq_map hP hVP _ hA
    rw [← heq, ← hid]
    ring
  have hmono : ∀ s r : ℝ, 0 < s → s ≤ r → r < R →
      F s * (s ^ n)⁻¹ * (V.weight (closedBall y s)).toReal + F s - 1 ≤
        F r * (r ^ n)⁻¹ * (V.weight (closedBall y r)).toReal + F r - 1 := by
    intro s r hs hsr hr
    obtain ⟨hG1, -, hid⟩ := hdiff s r hs hsr hr
    have hI : 0 ≤ ∫ x in closedBall y r \ closedBall y s,
        ‖(P x).normalProjection (x - y)‖ ^ 2 / ‖x - y‖ ^ (n + 2) ∂V.weight :=
      integral_nonneg fun x ↦ by positivity
    have hGI := mul_nonneg ((Real.exp_pos _).le.trans hG1) hI
    linarith
  have hα : 0 < 1 - (n : ℝ) / p := by
    have hp0 : 0 < p := (Nat.cast_nonneg n).trans_lt hp
    rw [sub_pos, div_lt_one hp0]
    exact hp
  obtain ⟨t, ht0, hdens, htΦ⟩ := exists_center_density n V.weight y F R Λ
    (1 - (n : ℝ) / p) hR hα hfin hF' hmono
  refine ⟨F, hF', fun s r hs hsr hr ↦ ⟨hmono s r hs hsr hr, ?_⟩, t, ht0, hdens, htΦ⟩
  obtain ⟨hG1, hint, hid⟩ := hdiff s r hs hsr hr
  have hI : 0 ≤ ∫ x in closedBall y r \ closedBall y s,
      ‖(P x).normalProjection (x - y)‖ ^ 2 / ‖x - y‖ ^ (n + 2) ∂V.weight :=
    integral_nonneg fun x ↦ by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← hid]
  calc ∫ x in closedBall y r \ closedBall y s,
        ‖(P x).normalProjection (x - y)‖ ^ 2 / ‖x - y‖ ^ (n + 2) ∂V.weight
      = Real.exp Λ * (Real.exp (-Λ) * ∫ x in closedBall y r \ closedBall y s,
          ‖(P x).normalProjection (x - y)‖ ^ 2 / ‖x - y‖ ^ (n + 2) ∂V.weight) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp Λ * (G s r * ∫ x in closedBall y r \ closedBall y s,
          ‖(P x).normalProjection (x - y)‖ ^ 2 / ‖x - y‖ ^ (n + 2) ∂V.weight) := by
        gcongr

private theorem one_le_density_of_mem_support : ∀ (n : ℕ), 1 ≤ n → ∀ p : ℝ, (n : ℝ) < p → ∀ (U : Set E) (V : Varifold n U) (H : E → E) (δ ρ : ℝ), 0 < δ → δ ≤ (p - n) / (4 * p) → V.allardHypotheses H p δ ρ → ∀ (P : E → Grassmannian n E), AEMeasurable P V.weight → V.toMeasure = V.weight.map (fun x ↦ (x, P x)) → ∀ m : E → ℝ, (∀ᵐ x ∂V.weight, Tendsto (fun r : ℝ => V.weight (closedBall x r) / ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (m x))) ∧ 1 ≤ m x) → ∀ y ∈ V.supportInDomain ∩ ball (0 : E) ρ, ∀ t : ℝ, Tendsto (fun r : ℝ => V.weight (closedBall y r) / ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal t)) → 1 ≤ t := by
  intro n hn p hp U V H δ ρ hδ hδκ hA P hP hVP m hdens y hy t ht
  have hunique : ∀ (x : E) (a b : ℝ), Tendsto (fun r : ℝ => V.weight (closedBall x r) / ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal a)) → Tendsto (fun r : ℝ => V.weight (closedBall x r) / ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal b)) →
      ENNReal.ofReal a = ENNReal.ofReal b :=
    fun _ _ _ ha hb => tendsto_nhds_unique ha hb
  have hdeq : ∀ (x : E) (a b : ℝ), Tendsto (fun r : ℝ => V.weight (closedBall x r) / ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal a)) → Tendsto (fun r : ℝ => V.weight (closedBall x r) / ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal b)) → 0 ≤ a → 0 ≤ b →
      a = b :=
    fun x a b ha hb ha0 hb0 => (ENNReal.ofReal_eq_ofReal_iff ha0 hb0).1 (hunique x a b ha hb)
  have hω : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg n) hp
  have hκ : 0 < (p - n) / (4 * p) := div_pos (by linarith) (by linarith)
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = δ / ((p - n) / (4 * p)) := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ := by
    rw [hΛdef]
    exact div_pos hδ hκ
  have hΛ1 : Λ ≤ 1 := by
    rw [hΛdef]
    exact (div_le_one hκ).2 hδκ
  have hκΛ : (p - n) / (4 * p) * Λ = δ := by
    rw [hΛdef]
    exact mul_div_cancel₀ δ hκ.ne'
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = 1 - (n : ℝ) / p := ⟨_, rfl⟩
  have hα : 0 < α := by
    rw [hαdef, sub_pos, div_lt_one hp0]
    exact hp
  have hfin : V.weight (closedBall 0 ρ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA.2.2.2.2.2.1
  have hmono : ∀ (x : E) (R : ℝ), 0 < R → R < ρ - ‖x‖ →
      ∃ θ : ℝ, 0 ≤ θ ∧ Tendsto (fun r : ℝ => V.weight (closedBall x r) / ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal θ)) ∧ ∀ r ∈ Ioo 0 R, euclideanUnitBallVolume n * θ ≤
        (1 + Λ * (r / R) ^ α) * ((r ^ n)⁻¹ * (V.weight (closedBall x r)).toReal) +
          Λ * (r / R) ^ α := by
    intro x R hR hRx
    have hSρ : ρ - ‖x‖ ≤ ρ := by linarith [norm_nonneg x]
    have hsubS : closedBall x (ρ - ‖x‖) ⊆ closedBall 0 ρ := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [mem_closedBall_zero_iff]
      calc ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ ρ := by linarith
    obtain ⟨hU', hHS, -, -⟩ :=
      allardHypotheses_subball n p hp U V H δ ρ hA x (ρ - ‖x‖) (hR.trans hRx) hSρ hsubS
    obtain ⟨-, -, hLp, -⟩ :=
      allardHypotheses_subball n p hp U V H δ ρ hA x R hR (by linarith)
        ((closedBall_subset_closedBall hRx.le).trans hsubS)
    obtain ⟨F, hF, -, θ, hθ0, hθd, hθ⟩ :=
      annular_monotonicity n hn p hp U V H hA.2.1 P hP hVP x R (ρ - ‖x‖) Λ hR hRx hU' hHS
        hΛ0 hΛ1 (by rw [hκΛ]; exact hLp)
    rw [← hαdef] at hF
    refine ⟨θ, hθ0, hθd, fun r hr => ?_⟩
    obtain ⟨-, -, hFr⟩ := hF r hr
    have hm : 0 ≤ (r ^ n)⁻¹ * (V.weight (closedBall x r)).toReal := by
      have := hr.1
      positivity
    have hFle : F r ≤ 1 + Λ * (r / R) ^ α := by
      linarith [le_abs_self (F r - 1)]
    calc euclideanUnitBallVolume n * θ
        ≤ F r * (r ^ n)⁻¹ * (V.weight (closedBall x r)).toReal + F r - 1 := hθ r hr
      _ = F r * ((r ^ n)⁻¹ * (V.weight (closedBall x r)).toReal) + (F r - 1) := by ring
      _ ≤ (1 + Λ * (r / R) ^ α) * ((r ^ n)⁻¹ * (V.weight (closedBall x r)).toReal) +
            Λ * (r / R) ^ α :=
          add_le_add (mul_le_mul_of_nonneg_right hFle hm) (by linarith [le_abs_self (F r - 1)])
  have hex : ∀ x : E, x ∈ ball (0 : E) ρ → ∃ θ : ℝ, 0 ≤ θ ∧ Tendsto (fun r : ℝ => V.weight (closedBall x r) / ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal θ)) := by
    intro x hx
    have hxρ : ‖x‖ < ρ := mem_ball_zero_iff.1 hx
    obtain ⟨θ, hθ0, hθ, -⟩ := hmono x ((ρ - ‖x‖) / 2) (by linarith) (by linarith)
    exact ⟨θ, hθ0, hθ⟩
  have hineq : ∀ (x : E) (R : ℝ), 0 < R → R < ρ - ‖x‖ → ∀ θ : ℝ, 0 ≤ θ →
      Tendsto (fun r : ℝ => V.weight (closedBall x r) / ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal θ)) → ∀ r ∈ Ioo 0 R, euclideanUnitBallVolume n * θ ≤
        (1 + Λ * (r / R) ^ α) * ((r ^ n)⁻¹ * (V.weight (closedBall x r)).toReal) +
          Λ * (r / R) ^ α := by
    intro x R hR hRx θ hθ0 hθ r hr
    obtain ⟨θ₁, hθ₁0, hθ₁, hθ₁ineq⟩ := hmono x R hR hRx
    rw [hdeq x θ θ₁ hθ hθ₁ hθ0 hθ₁0]
    exact hθ₁ineq r hr
  have husc : ∀ x : E, x ∈ ball (0 : E) ρ → ∀ θ : ℝ, 0 ≤ θ → Tendsto (fun r : ℝ => V.weight (closedBall x r) / ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal θ)) →
      ∀ η : ℝ, 0 < η → ∃ d > 0, ∀ x' ∈ ball x d, x' ∈ ball (0 : E) ρ ∧
        ∀ θ' : ℝ, 0 ≤ θ' → Tendsto (fun r : ℝ => V.weight (closedBall x' r) / ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal θ')) → θ' < θ + η := by
    intro x hx θ hθ0 hθ η hη
    have hxρ : ‖x‖ < ρ := mem_ball_zero_iff.1 hx
    set R₀ := (ρ - ‖x‖) / 3 with hR₀def
    have hR₀ : 0 < R₀ := by rw [hR₀def]; linarith
    have hfin' : ∀ s, s ≤ 2 * R₀ → V.weight (closedBall x s) ≠ ⊤ := by
      intro s hs
      refine ne_top_of_le_ne_top hfin (measure_mono ?_)
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [mem_closedBall_zero_iff]
      calc ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ ρ := by rw [hR₀def] at hs; linarith
    have hc : Tendsto (fun r : ℝ => Λ * (r / R₀) ^ α) (𝓝[>] 0) (𝓝 0) := by
      have h2 : ContinuousAt (fun r : ℝ => Λ * (r / R₀) ^ α) 0 := by
        apply ContinuousAt.mul continuousAt_const
        exact ContinuousAt.rpow_const (continuousAt_id.div_const R₀) (Or.inr hα.le)
      have h3 := h2.tendsto
      simp only [zero_div, Real.zero_rpow hα.ne', mul_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have hlimm : Tendsto (fun r : ℝ => (r ^ n)⁻¹ * (V.weight (closedBall x r)).toReal)
        (𝓝[>] 0) (𝓝 (euclideanUnitBallVolume n * θ)) := by
      have hθ' : Tendsto (fun r : ℝ => V.weight (closedBall x r) /
          ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal θ)) := hθ
      have h1 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hθ'
      rw [ENNReal.toReal_ofReal hθ0] at h1
      have h2 := h1.const_mul (euclideanUnitBallVolume n)
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : 0 < r := hr
      have hrn : 0 < r ^ n := pow_pos hr' n
      simp only [Function.comp_apply, ENNReal.toReal_div]
      rw [ENNReal.toReal_ofReal (mul_pos hω hrn).le]
      field_simp
    have hE : Tendsto (fun r : ℝ => (1 + Λ * (r / R₀) ^ α) *
        ((r ^ n)⁻¹ * (V.weight (closedBall x r)).toReal) + Λ * (r / R₀) ^ α) (𝓝[>] 0)
        (𝓝 (euclideanUnitBallVolume n * θ)) := by
      have h := (((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 1)).add
        hc).mul hlimm).add hc
      simp only [add_zero, one_mul] at h
      exact h
    have hlt : euclideanUnitBallVolume n * θ < euclideanUnitBallVolume n * θ + euclideanUnitBallVolume n * η / 2 := by
      have := mul_pos hω hη
      linarith
    obtain ⟨r, hrE, hr⟩ :=
      ((hE.eventually (gt_mem_nhds hlt)).and
        (Ioo_mem_nhdsGT hR₀ : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 R₀)).exists
    have hcont : Tendsto (fun s => V.weight (closedBall x s)) (𝓝[>] r)
        (𝓝 (V.weight (closedBall x r))) := by
      have h := tendsto_measure_biInter_gt (μ := V.weight) (s := closedBall x) (a := r)
        (fun _ _ => measurableSet_closedBall.nullMeasurableSet)
        (fun _ _ _ hij => closedBall_subset_closedBall hij)
        ⟨2 * R₀, by linarith [hr.2], hfin' _ le_rfl⟩
      rw [biInter_gt_closedBall] at h
      exact h
    have hcont' : Tendsto (fun s => (V.weight (closedBall x s)).toReal) (𝓝[>] r)
        (𝓝 (V.weight (closedBall x r)).toReal) :=
      (ENNReal.tendsto_toReal (hfin' r (by linarith [hr.2]))).comp hcont
    have hE2 : Tendsto (fun s => (1 + Λ * (r / R₀) ^ α) *
        ((r ^ n)⁻¹ * (V.weight (closedBall x s)).toReal) + Λ * (r / R₀) ^ α) (𝓝[>] r)
        (𝓝 ((1 + Λ * (r / R₀) ^ α) * ((r ^ n)⁻¹ * (V.weight (closedBall x r)).toReal) +
          Λ * (r / R₀) ^ α)) :=
      ((hcont'.const_mul _).const_mul _).add_const _
    have hlt2 : (1 + Λ * (r / R₀) ^ α) * ((r ^ n)⁻¹ * (V.weight (closedBall x r)).toReal) +
        Λ * (r / R₀) ^ α < euclideanUnitBallVolume n * θ + euclideanUnitBallVolume n * η := by
      have := mul_pos hω hη
      linarith
    obtain ⟨r', hr'E, hr'⟩ :=
      ((hE2.eventually (gt_mem_nhds hlt2)).and
        (Ioo_mem_nhdsGT (show r < 2 * R₀ by linarith [hr.2]) :
          ∀ᶠ s in 𝓝[>] r, s ∈ Ioo r (2 * R₀))).exists
    refine ⟨min R₀ (r' - r), lt_min hR₀ (by linarith [hr'.1]), fun x' hx' => ?_⟩
    have hd1 : dist x' x < R₀ := lt_of_lt_of_le hx' (min_le_left _ _)
    have hd2 : dist x' x < r' - r := lt_of_lt_of_le hx' (min_le_right _ _)
    have hnx' : ‖x'‖ < ‖x‖ + R₀ := by
      rw [dist_eq_norm] at hd1
      calc ‖x'‖ = ‖(x' - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖x' - x‖ + ‖x‖ := norm_add_le _ _
        _ < ‖x‖ + R₀ := by linarith
    refine ⟨mem_ball_zero_iff.2 (by rw [hR₀def] at hnx'; linarith), fun θ' hθ'0 hθ' => ?_⟩
    have key := hineq x' R₀ hR₀ (by rw [hR₀def] at hnx' ⊢; linarith) θ' hθ'0 hθ' r hr
    have hball : closedBall x' r ⊆ closedBall x r' := by
      intro z hz
      rw [mem_closedBall] at hz ⊢
      calc dist z x ≤ dist z x' + dist x' x := dist_triangle _ _ _
        _ ≤ r' := by linarith
    have hmono' : (V.weight (closedBall x' r)).toReal ≤ (V.weight (closedBall x r')).toReal :=
      ENNReal.toReal_mono (hfin' r' hr'.2.le) (measure_mono hball)
    have hr0 : 0 < r := hr.1
    have hc0 : 0 ≤ Λ * (r / R₀) ^ α := by
      have := hΛ0.le
      positivity
    have h3 : (1 + Λ * (r / R₀) ^ α) * ((r ^ n)⁻¹ * (V.weight (closedBall x' r)).toReal) ≤
        (1 + Λ * (r / R₀) ^ α) * ((r ^ n)⁻¹ * (V.weight (closedBall x r')).toReal) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact mul_le_mul_of_nonneg_left hmono' (by positivity)
    have h4 : euclideanUnitBallVolume n * θ' < euclideanUnitBallVolume n * (θ + η) := by
      rw [mul_add]
      linarith
    exact lt_of_mul_lt_mul_left h4 hω.le
  have hae : ∀ᵐ x ∂V.weight, ∀ θ' : ℝ, Tendsto (fun r : ℝ => V.weight (closedBall x r) / ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal θ')) → 1 ≤ θ' := by
    filter_upwards [hdens] with x ⟨hx1, hx2⟩ θ' hθ'
    have h1 : 1 ≤ ENNReal.ofReal θ' := by
      rw [hunique x θ' (m x) hθ' hx1]
      exact ENNReal.one_le_ofReal.2 hx2
    exact ENNReal.one_le_ofReal.1 h1
  have hysupp : y ∈ V.weight.support := (show y ∈ U ∩ V.weight.support from hy.1).2
  obtain ⟨θ, hθ0, hθ⟩ := hex y hy.2
  have hθ1 : 1 ≤ θ := by
    by_contra hlt
    have hlt : θ < 1 := not_le.1 hlt
    obtain ⟨d, hd, hball⟩ := husc y hy.2 θ hθ0 hθ ((1 - θ) / 2) (by linarith)
    have hzero : V.weight (ball y d) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with x hx hxb
      obtain ⟨hxW, hlt'⟩ := hball x hxb
      obtain ⟨θ', hθ'0, hθ'⟩ := hex x hxW
      have h1 := hx θ' hθ'
      have h2 := hlt' θ' hθ'0 hθ'
      linarith
    have hpos := (Measure.mem_support_iff_forall y).1 hysupp (ball y d) (ball_mem_nhds y hd)
    rw [hzero] at hpos
    exact lt_irrefl _ hpos
  have h1 : 1 ≤ ENNReal.ofReal t := by
    rw [hunique y t θ ht hθ]
    exact ENNReal.one_le_ofReal.2 hθ1
  exact ENNReal.one_le_ofReal.1 h1

theorem exists_density_bounds_of_allardHypotheses {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : (n : ℝ) < p) :
    ∃ δP CP : ℝ, 0 < δP ∧ δP ≤ 1 / 8 ∧ 0 < CP ∧ CP * δP ≤ 1 / 2 ∧
      ∀ (ℓ : ℕ) (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U)
        (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (δ ρ : ℝ),
        0 < δ → δ ≤ δP → V.allardHypotheses H p δ ρ →
        ∀ y : EuclideanSpace ℝ (Fin (n + ℓ)), ‖y‖ ≤ 3 * δ * ρ → ∀ s : ℝ, 0 < s → s ≤ ρ / 2 →
          V.weight (closedBall y s) ≤
              ENNReal.ofReal ((1 + CP * δ) * (euclideanUnitBallVolume n * s ^ n)) ∧
            (y ∈ V.supportInDomain →
              ENNReal.ofReal ((1 - CP * δ) * (euclideanUnitBallVolume n * s ^ n)) ≤
                V.weight (closedBall y s) ∧
              ∫⁻ z in closedBall y s ×ˢ
                  (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))),
                ENNReal.ofReal (‖z.2.normalProjection (z.1 - y)‖ ^ 2 / ‖z.1 - y‖ ^ (n + 2))
                  ∂V.toMeasure ≤ ENNReal.ofReal (CP * euclideanUnitBallVolume n * δ)) := by
  have hp0 : 0 < p := (Nat.cast_nonneg n).trans_lt hp
  have hκ : 0 < (p - n) / (4 * p) := div_pos (sub_pos.2 hp) (by positivity)
  have hω : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  obtain ⟨δP, CP, hδP0, hδP16, hδPκ, hCP0, hCPδP, hineq⟩ :=
    exists_density_bound_constants n ((p - n) / (4 * p)) (euclideanUnitBallVolume n) hκ hω
  refine ⟨δP, CP, hδP0, hδP16.trans (by norm_num), hCP0, hCPδP, ?_⟩
  intro ℓ U V H δ ρ hδ hδδP hA y hy s hs hsρ
  have hρ : 0 < ρ := hA.1
  have hδ16 : δ ≤ 1 / 16 := hδδP.trans hδP16
  have hδκ : δ ≤ (p - n) / (4 * p) := hδδP.trans hδPκ
  obtain ⟨hia, hib, hic⟩ := hineq δ hδ hδδP
  set Λ := δ / ((p - n) / (4 * p))
  have hΛ0 : 0 < Λ := div_pos hδ hκ
  have hΛ1 : Λ ≤ 1 := (div_le_one hκ).2 hδκ
  have hκΛ : (p - n) / (4 * p) * Λ = δ := mul_div_cancel₀ δ hκ.ne'
  set R := (1 - 4 * δ) * ρ with hR
  set S := (1 - 3 * δ) * ρ with hS
  have hR0 : 0 < R := mul_pos (by linarith) hρ
  have hsR : s < R := by rw [hR]; nlinarith
  have hRS : R < S := by rw [hR, hS]; nlinarith
  have hSρ : S ≤ ρ := by rw [hS]; nlinarith
  have hball : closedBall y S ⊆ closedBall 0 ρ := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_closedBall_zero_iff]
    calc ‖z‖ = ‖(z - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ S + 3 * δ * ρ := add_le_add hz hy
      _ = ρ := by rw [hS]; ring
  obtain ⟨hSU, hHS, -, -⟩ :=
    allardHypotheses_subball n p hp U V H δ ρ hA y S (hR0.trans hRS) hSρ hball
  obtain ⟨-, -, hK, -⟩ := allardHypotheses_subball n p hp U V H δ ρ hA y R hR0
    (hRS.le.trans hSρ) ((closedBall_subset_closedBall hRS.le).trans hball)
  set M := (1 + δ) * (euclideanUnitBallVolume n * ρ ^ n) with hM
  have hM0 : 0 ≤ M := mul_nonneg (by linarith) (mul_nonneg hω.le (pow_nonneg hρ.le n))
  have hμ : ∀ r ∈ Ioo 0 R, V.weight (closedBall y r) ≤ ENNReal.ofReal M := fun r hr =>
    (measure_mono ((closedBall_subset_closedBall (hr.2.trans hRS).le).trans hball)).trans
      hA.2.2.2.2.2.1
  obtain ⟨M', m, hVM, hm1⟩ := hA.2.2.1
  obtain ⟨P, hP, -, hVP⟩ := hVM.exists_aemeasurable_toMeasure_eq_map
  obtain ⟨F, hF, hΦ, t, -, htd, htΦ⟩ :=
    annular_monotonicity n hn p hp U V H hA.2.1 P hP hVP y R S Λ hR0 hRS hSU hHS hΛ0 hΛ1
      (by rw [hκΛ]; exact hK)
  have hα : 0 ≤ 1 - (n : ℝ) / p := sub_nonneg.2 ((div_le_one hp0).2 hp.le)
  have hF' : ∀ r ∈ Ioo 0 R, Real.exp (-Λ) ≤ F r ∧ F r ≤ Real.exp Λ ∧ |F r - 1| ≤ Λ := by
    intro r hr
    obtain ⟨h1, h2, h3⟩ := hF r hr
    exact ⟨h1, h2, h3.trans (mul_le_of_le_one_right hΛ0.le
      (Real.rpow_le_one (div_nonneg hr.1.le hR0.le) ((div_le_one hR0).2 hr.2.le) hα))⟩
  obtain ⟨hi, hii⟩ := center_density_bounds n V.weight
    (fun x => ‖(P x).normalProjection (x - y)‖ ^ 2 / ‖x - y‖ ^ (n + 2)) F y
    (euclideanUnitBallVolume n) R Λ M hR0 hΛ0 hM0 (by simp) hμ hF' hΦ s hs hsR
  have hMR : M / R ^ n = (1 + δ) / (1 - 4 * δ) ^ n * euclideanUnitBallVolume n := by
    have h1 : (1 - 4 * δ) ^ n ≠ 0 := pow_ne_zero n (by linarith)
    have h2 : ρ ^ n ≠ 0 := pow_ne_zero n hρ.ne'
    rw [hM, hR, mul_pow]
    field_simp
  rw [hMR] at hi hii
  have hsn : 0 ≤ s ^ n := pow_nonneg hs.le n
  refine ⟨hi.trans (ENNReal.ofReal_le_ofReal ?_), fun hys => ?_⟩
  · calc (Real.exp (2 * Λ) * ((1 + δ) / (1 - 4 * δ) ^ n * euclideanUnitBallVolume n) +
          2 * Real.exp Λ * Λ) * s ^ n
        ≤ (1 + CP * δ) * euclideanUnitBallVolume n * s ^ n := mul_le_mul_of_nonneg_right hia hsn
      _ = (1 + CP * δ) * (euclideanUnitBallVolume n * s ^ n) := mul_assoc _ _ _
  have hyρ : ‖y‖ < ρ := by nlinarith
  have hdens : ∀ᵐ x ∂V.weight, Tendsto (fun r : ℝ => V.weight (closedBall x r) /
      ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (m x))) ∧
      1 ≤ m x := by
    refine hVM.ae_of_ae_restrict ?_
    filter_upwards [hVM.ae_hasDimensionalDensityAt (by omega), hm1] with x hxd hx1
    exact ⟨tendsto_measure_closedBall_div_of_hasDimensionalDensityAt hxd, hx1⟩
  have ht1 : 1 ≤ t := one_le_density_of_mem_support n hn p hp U V H δ ρ hδ hδκ hA P hP hVP m
    hdens y ⟨hys, mem_ball_zero_iff.2 hyρ⟩ t htd
  obtain ⟨hii1, hii2⟩ := hii fun r hr => (le_mul_of_one_le_right hω.le ht1).trans (htΦ r hr)
  refine ⟨le_trans (ENNReal.ofReal_le_ofReal ?_) hii1, ?_⟩
  · calc (1 - CP * δ) * (euclideanUnitBallVolume n * s ^ n) =
          (1 - CP * δ) * euclideanUnitBallVolume n * s ^ n := (mul_assoc _ _ _).symm
      _ ≤ Real.exp (-Λ) * (euclideanUnitBallVolume n - Λ) * s ^ n :=
          mul_le_mul_of_nonneg_right hib hsn
  rw [Varifold.setLIntegral_toMeasure_eq_of_eq_map hP hVP]
  exact hii2.trans (ENNReal.ofReal_le_ofReal hic)

end DifferentialGeometry.Analysis.GeometricMeasure
