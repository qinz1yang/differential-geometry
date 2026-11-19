/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.CanonicalRepresentative
public import Mathlib.MeasureTheory.Integral.Layercake

@[expose] public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal ContDiff

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold
open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

noncomputable section

variable {n ℓ : ℕ}

private theorem backward_integral_gronwall_Ioc : ∀ (a b Λ C : ℝ) (f : ℝ → ℝ), a ≤ b → 0 ≤ Λ → IntegrableOn f (Icc a b) → (∀ s ∈ Icc a b, f s ≤ C + Λ * ∫ τ in Ioc s b, f τ) → ∀ s ∈ Icc a b, f s ≤ C * Real.exp (Λ * (b - s)) := by
  intro a b Λ C f hab hΛ hf hineq
  have hsub : ∀ s ∈ Icc a b, uIcc s b ⊆ Icc a b := fun s hs ↦ by
    rw [uIcc_of_le hs.2]
    exact Icc_subset_Icc hs.1 le_rfl
  set F : ℝ → ℝ := fun s ↦ C + Λ * ∫ τ in s..b, f τ
  have hfF : ∀ s ∈ Icc a b, f s ≤ F s := fun s hs ↦ by
    have h := hineq s hs
    rwa [← intervalIntegral.integral_of_le hs.2] at h
  have hFcont : ContinuousOn F (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval_left (μ := volume) (f := f)
      (a := a) (b := b) (by rwa [uIcc_of_le hab])
    rw [uIcc_of_le hab] at h
    exact continuousOn_const.add (continuousOn_const.mul h)
  have hFint : IntegrableOn F (Icc a b) := hFcont.integrableOn_Icc
  set G : ℝ → ℝ := fun s ↦ C + Λ * ∫ τ in s..b, F τ with hG
  have hFG : ∀ s ∈ Icc a b, F s ≤ G s := by
    intro s hs
    have hmono : ∫ τ in s..b, f τ ≤ ∫ τ in s..b, F τ :=
      intervalIntegral.integral_mono_on hs.2 (hf.mono_set (hsub s hs)).intervalIntegrable
        (hFint.mono_set (hsub s hs)).intervalIntegrable
        fun x hx ↦ hfF x (Icc_subset_Icc hs.1 le_rfl hx)
    change C + Λ * ∫ τ in s..b, f τ ≤ C + Λ * ∫ τ in s..b, F τ
    gcongr
  have hGcont : ContinuousOn G (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval_left (μ := volume) (f := F)
      (a := a) (b := b) (by rwa [uIcc_of_le hab])
    rw [uIcc_of_le hab] at h
    exact continuousOn_const.add (continuousOn_const.mul h)
  have hGderiv : ∀ s ∈ Ioo a b, HasDerivAt G (Λ * -F s) s := by
    intro s hs
    have hFi : IntervalIntegrable F volume s b :=
      (hFint.mono_set (hsub s (Ioo_subset_Icc_self hs))).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter F (𝓝 s) :=
      (hFcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
    have hcont : ContinuousAt F s := hFcont.continuousAt (Icc_mem_nhds hs.1 hs.2)
    exact ((intervalIntegral.integral_hasDerivAt_left hFi hmeas hcont).const_mul Λ).const_add C
  set Φ : ℝ → ℝ := fun s ↦ Real.exp (Λ * s) * G s with hΦ
  have hΦderiv : ∀ s ∈ Ioo a b,
      HasDerivAt Φ (Real.exp (Λ * s) * Λ * G s + Real.exp (Λ * s) * (Λ * -F s)) s := by
    intro s hs
    have hexp : HasDerivAt (fun y ↦ Real.exp (Λ * y)) (Real.exp (Λ * s) * Λ) s := by
      simpa using ((hasDerivAt_id s).const_mul Λ).exp
    exact hexp.mul (hGderiv s hs)
  have hΦmono : MonotoneOn Φ (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        hGcont
    · rw [interior_Icc]
      exact fun s hs ↦ (hΦderiv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hΦderiv s hs).deriv]
      have hFGs := hFG s (Ioo_subset_Icc_self hs)
      have hexp := Real.exp_pos (Λ * s)
      have h : Real.exp (Λ * s) * Λ * G s + Real.exp (Λ * s) * (Λ * -F s) =
          Real.exp (Λ * s) * Λ * (G s - F s) := by ring
      rw [h]
      exact mul_nonneg (mul_nonneg hexp.le hΛ) (by linarith)
  intro s hs
  have hGb : G b = C := by simp [hG]
  have h1 : Real.exp (Λ * s) * G s ≤ Real.exp (Λ * b) * C := by
    simpa [hΦ, hGb] using hΦmono hs (right_mem_Icc.2 hab) hs.2
  have h2 : G s ≤ C * Real.exp (Λ * (b - s)) := by
    have h : Real.exp (Λ * b) = Real.exp (Λ * s) * Real.exp (Λ * (b - s)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h, mul_assoc, mul_comm (Real.exp (Λ * (b - s)))] at h1
    exact le_of_mul_le_mul_left h1 (Real.exp_pos (Λ * s))
  exact (hfF s hs).trans ((hFG s hs).trans h2)

private theorem smooth_step_truncation_exists : ∀ ε : ℝ, 0 < ε → ∃ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∀ x, x ≤ 0 → ψ x = 0) ∧ (∀ x, ε ≤ x → ψ x = 1) ∧ (∀ x, 0 ≤ deriv ψ x) ∧ (∃ M : ℝ, ∀ x, deriv ψ x ≤ M) ∧ ∀ a : ℝ, ∫⁻ t in Ioi 0, ENNReal.ofReal (deriv ψ (a - t)) ≤ 1 := by
  intro ε hε
  set ψ : ℝ → ℝ := fun x ↦ Real.smoothTransition (x / ε) with hψdef
  have hψC : ContDiff ℝ 1 ψ :=
    (Real.smoothTransition.contDiff (n := 1)).comp (contDiff_id.div_const ε)
  have hψmono : Monotone ψ := fun x y hxy ↦
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right hxy hε.le)
  have hψ0 : ∀ x, x ≤ 0 → ψ x = 0 := fun x hx ↦
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx hε.le)
  have hψ1 : ∀ x, ε ≤ x → ψ x = 1 := fun x hx ↦
    Real.smoothTransition.one_of_one_le ((one_le_div hε).2 hx)
  have hd0 : ∀ x, x < 0 → deriv ψ x = 0 := by
    intro x hx
    have : ψ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      (eventually_lt_nhds hx).mono fun y hy ↦ hψ0 y hy.le
    rw [this.deriv_eq, deriv_const]
  have hd1 : ∀ x, ε < x → deriv ψ x = 0 := by
    intro x hx
    have : ψ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      (eventually_gt_nhds hx).mono fun y hy ↦ hψ1 y hy.le
    rw [this.deriv_eq, deriv_const]
  have hdcont : Continuous (deriv ψ) := hψC.continuous_deriv le_rfl
  have hdsupp : HasCompactSupport (deriv ψ) := by
    refine HasCompactSupport.of_support_subset_isCompact (K := Icc 0 ε) isCompact_Icc ?_
    intro x hx
    by_contra hxI
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hxI
    rcases hxI with h | h
    · exact hx (hd0 x h)
    · exact hx (hd1 x h)
  have hdnn : ∀ x, 0 ≤ deriv ψ x := fun x ↦ hψmono.deriv_nonneg
  refine ⟨ψ, hψC, fun x ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    hψ0, hψ1, hdnn, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hdcont.bddAbove_range_of_hasCompactSupport hdsupp
    exact ⟨M, fun x ↦ hM ⟨x, rfl⟩⟩
  · intro a
    set T := max a 0 with hT
    have hT0 : 0 ≤ T := le_max_right _ _
    have hsplit : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hT0).symm
    rw [hsplit, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have h2 : ∫⁻ t in Ioi T, ENNReal.ofReal (deriv ψ (a - t)) = 0 := by
      refine setLIntegral_eq_zero_iff' measurableSet_Ioi ?_ |>.2 ?_
      · exact (ENNReal.measurable_ofReal.comp ((measurable_deriv ψ).comp
          (measurable_const.sub measurable_id))).aemeasurable
      · refine Eventually.of_forall fun t ht ↦ ?_
        have : a - t < 0 := by
          have := le_max_left a 0
          rw [Set.mem_Ioi] at ht
          linarith
        rw [hd0 _ this, ENNReal.ofReal_zero]
    rw [h2, add_zero]
    have hint : IntegrableOn (fun t ↦ deriv ψ (a - t)) (Ioc 0 T) :=
      ((hdcont.comp (continuous_const.sub continuous_id)).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun t ↦ hdnn _),
      ← intervalIntegral.integral_of_le hT0, intervalIntegral.integral_comp_sub_left,
      intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ (hψC.differentiable one_ne_zero) x)
        (hdcont.intervalIntegrable _ _)]
    have : a - T ≤ 0 := by have := le_max_left a 0; linarith
    rw [sub_zero, hψ0 _ this, sub_zero]
    exact ENNReal.ofReal_le_one.2 (Real.smoothTransition.le_one _)

private theorem closedBall_rpow_kernel_lintegral_le_of_growth : ∀ {X : Type} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (n : ℕ) (y : X) (ρ K : ℝ), 0 < n → (∀ s : ℝ, 0 < s → s ≤ ρ → μ (closedBall y s) ≤ ENNReal.ofReal (K * s ^ n)) → ∀ s : ℝ, 0 < s → s ≤ ρ → ∫⁻ x in closedBall y s, ENNReal.ofReal (‖x - y‖ ^ (1 - (n : ℝ))) ∂μ ≤ ENNReal.ofReal (n * K * s) := by
  intro X _ _ _ μ n y ρ K hn hgrowth s hs hsρ
  rcases lt_or_ge K 0 with hK | hK
  · have h0 : μ (closedBall y s) = 0 := by
      have := hgrowth s hs hsρ
      rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hK.le (pow_pos hs n).le)] at this
      exact le_antisymm this bot_le
    rw [Measure.restrict_eq_zero.2 h0, lintegral_zero_measure]
    exact bot_le
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · have hn1 : n = 1 := by omega
    subst hn1
    simp only [Nat.cast_one, sub_self, Real.rpow_zero, ENNReal.ofReal_one, lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul]
    simpa using hgrowth s hs hsρ
  set z : ℝ := 1 - (n : ℝ) with hz
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hz0 : z < 0 := by linarith
  set F : X → ℝ := fun x => ‖x - y‖ ^ z with hF
  have hFmeas : Measurable F := (measurable_id.sub_const y).norm.pow_const z
  have hF0 : ∀ x, 0 ≤ F x := fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hLC := lintegral_eq_lintegral_meas_lt (μ.restrict (closedBall y s))
    (Eventually.of_forall hF0) hFmeas.aemeasurable
  rw [hLC]
  set T : ℝ := s ^ z with hT
  have hTpos : 0 < T := Real.rpow_pos_of_pos hs z
  have hlev1 : ∀ t : ℝ, (μ.restrict (closedBall y s)) {x | t < F x} ≤
      ENNReal.ofReal (K * s ^ n) := by
    intro t
    calc (μ.restrict (closedBall y s)) {x | t < F x} ≤ (μ.restrict (closedBall y s)) univ :=
          measure_mono (subset_univ _)
      _ = μ (closedBall y s) := by rw [Measure.restrict_apply_univ]
      _ ≤ _ := hgrowth s hs hsρ
  have hlev2 : ∀ t : ℝ, T < t →
      (μ.restrict (closedBall y s)) {x | t < F x} ≤ ENNReal.ofReal (K * t ^ ((n : ℝ) / z)) := by
    intro t ht
    have htpos : 0 < t := hTpos.trans ht
    have hr : t ^ z⁻¹ < s := (Real.rpow_inv_lt_iff_of_neg htpos hs hz0).2 ht
    have hrpos : 0 < t ^ z⁻¹ := Real.rpow_pos_of_pos htpos _
    have hpow : (t ^ z⁻¹) ^ n = t ^ ((n : ℝ) / z) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le, inv_mul_eq_div]
    calc (μ.restrict (closedBall y s)) {x | t < F x} ≤ μ {x | t < F x} :=
          Measure.restrict_le_self _
      _ ≤ μ (closedBall y (t ^ z⁻¹)) := by
          apply measure_mono
          intro x hx
          simp only [Set.mem_ofPred_eq, hF] at hx
          rw [mem_closedBall, dist_eq_norm]
          by_cases hxy : ‖x - y‖ = 0
          · rw [hxy, Real.zero_rpow hz0.ne] at hx; linarith
          · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
            exact ((Real.lt_rpow_inv_iff_of_neg hpos htpos hz0).2 hx).le
      _ ≤ ENNReal.ofReal (K * (t ^ z⁻¹) ^ n) := hgrowth _ hrpos (hr.le.trans hsρ)
      _ = ENNReal.ofReal (K * t ^ ((n : ℝ) / z)) := by rw [hpow]
  have hsplit : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hTpos.le).symm
  rw [hsplit, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  have hI1 : ∫⁻ t in Ioc 0 T, (μ.restrict (closedBall y s)) {x | t < F x} ≤
      ENNReal.ofReal (K * s) := by
    calc ∫⁻ t in Ioc 0 T, (μ.restrict (closedBall y s)) {x | t < F x}
        ≤ ∫⁻ t in Ioc 0 T, ENNReal.ofReal (K * s ^ n) :=
          setLIntegral_mono' measurableSet_Ioc fun t _ => hlev1 t
      _ = ENNReal.ofReal (K * s ^ n) * ENNReal.ofReal T := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
      _ = ENNReal.ofReal (K * s) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hT, hz, mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hs]
          norm_num
  have h1 : (n : ℝ) / z + 1 = z⁻¹ := by
    have hzne : (1 : ℝ) - n ≠ 0 := by linarith
    rw [hz]; field_simp; ring
  have hexp : (n : ℝ) / z < -1 := by
    have h2 : z⁻¹ < 0 := inv_lt_zero.2 hz0
    linarith
  have hI2 : ∫⁻ t in Ioi T, (μ.restrict (closedBall y s)) {x | t < F x} ≤
      ENNReal.ofReal (K * ((n : ℝ) - 1) * s) := by
    calc ∫⁻ t in Ioi T, (μ.restrict (closedBall y s)) {x | t < F x}
        ≤ ∫⁻ t in Ioi T, ENNReal.ofReal (K * t ^ ((n : ℝ) / z)) :=
          setLIntegral_mono' measurableSet_Ioi fun t ht => hlev2 t ht
      _ = ENNReal.ofReal (∫ t in Ioi T, K * t ^ ((n : ℝ) / z)) := by
          rw [ofReal_integral_eq_lintegral_ofReal]
          · exact (integrableOn_Ioi_rpow_of_lt hexp hTpos).const_mul K
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact mul_nonneg hK (Real.rpow_nonneg (hTpos.trans ht).le _)
      _ = ENNReal.ofReal (K * ((n : ℝ) - 1) * s) := by
          congr 1
          rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp hTpos, h1, hT,
            Real.rpow_rpow_inv hs.le hz0.ne, hz]
          field_simp
          ring
  calc _ ≤ ENNReal.ofReal (K * s) + ENNReal.ofReal (K * ((n : ℝ) - 1) * s) := add_le_add hI1 hI2
    _ = ENNReal.ofReal (n * K * s) := by
        have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

private theorem layer_cake_tonelli_truncation_bound : ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [SFinite μ] (A B : Set X) (h : X → ℝ) (φ : ℝ → X → ℝ≥0∞) (G : X → ℝ≥0∞) (k : X → X → ℝ≥0∞) (κ L : ℝ≥0∞) (ε : ℝ), MeasurableSet A → MeasurableSet B → Measurable h → Measurable (Function.uncurry φ) → Measurable G → Measurable (Function.uncurry k) → (∀ x ∈ B, ∫⁻ t in Ioi 0, φ t x ≤ 1) → (∀ x ∈ B, ∫⁻ ζ in A, k x ζ ∂μ ≤ L) → (∀ t : ℝ, 0 < t → ∀ᵐ ζ ∂μ, ζ ∈ A → t + ε < h ζ → κ ≤ ∫⁻ x in B, φ t x * G x * k x ζ ∂μ) → κ * ∫⁻ ζ in A, ENNReal.ofReal (h ζ - ε) ∂μ ≤ L * ∫⁻ x in B, G x ∂μ := by
  intro X _ μ _ A B h φ G k κ L ε hA hB hh hφ hG hk hi hii hiii
  set f : X → ℝ := fun ζ ↦ max (h ζ - ε) 0 with hf
  have hfmeas : Measurable f := (hh.sub measurable_const).max measurable_const
  have hofReal : ∀ ζ, ENNReal.ofReal (h ζ - ε) = ENNReal.ofReal (f ζ) := fun ζ ↦ by
    change ENNReal.ofReal (h ζ - ε) = ENNReal.ofReal (max (h ζ - ε) 0)
    rcases le_total 0 (h ζ - ε) with hp | hn
    · rw [max_eq_left hp]
    · rw [max_eq_right hn, ENNReal.ofReal_of_nonpos hn, ENNReal.ofReal_zero]
  have hLC := lintegral_eq_lintegral_meas_lt (μ.restrict A)
    (Eventually.of_forall fun ζ ↦ (le_max_right _ _ : (0 : ℝ) ≤ f ζ)) hfmeas.aemeasurable
  simp_rw [hofReal]
  rw [hLC]
  have hSmeas : ∀ t : ℝ, MeasurableSet {ζ | t < f ζ} := fun t ↦
    measurableSet_lt measurable_const hfmeas
  have hset : ∀ t : ℝ, 0 < t → (μ.restrict A) {ζ | t < f ζ} = μ ({ζ | t + ε < h ζ} ∩ A) := by
    intro t ht
    rw [Measure.restrict_apply (hSmeas t)]
    congr 1
    ext ζ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hf, lt_max_iff]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact ⟨by linarith, h2⟩
      · exact absurd h1 (not_lt.2 ht.le)
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inl (by linarith), h2⟩
  have hFmeas : ∀ t : ℝ, Measurable fun ζ ↦ ∫⁻ x in B, φ t x * G x * k x ζ ∂μ := by
    intro t
    have : Measurable fun p : X × X ↦ φ t p.2 * G p.2 * k p.2 p.1 :=
      ((hφ.comp (measurable_const.prodMk measurable_snd)).mul (hG.comp measurable_snd)).mul
        (hk.comp (measurable_snd.prodMk measurable_fst))
    exact this.lintegral_prod_right'
  have hinner : ∀ t : ℝ, 0 < t →
      κ * (μ.restrict A) {ζ | t < f ζ} ≤ L * ∫⁻ x in B, φ t x * G x ∂μ := by
    intro t ht
    rw [hset t ht]
    calc κ * μ ({ζ | t + ε < h ζ} ∩ A) = ∫⁻ ζ in {ζ | t + ε < h ζ} ∩ A, κ ∂μ := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ ζ in {ζ | t + ε < h ζ} ∩ A, ∫⁻ x in B, φ t x * G x * k x ζ ∂μ ∂μ := by
          refine setLIntegral_mono_ae (hFmeas t).aemeasurable ?_
          filter_upwards [hiii t ht] with ζ hζ hmem
          exact hζ hmem.2 hmem.1
      _ ≤ ∫⁻ ζ in A, ∫⁻ x in B, φ t x * G x * k x ζ ∂μ ∂μ :=
          lintegral_mono_set Set.inter_subset_right
      _ = ∫⁻ x in B, ∫⁻ ζ in A, φ t x * G x * k x ζ ∂μ ∂μ := by
          rw [lintegral_lintegral_swap]
          exact (((hφ.comp (measurable_const.prodMk measurable_snd)).mul
            (hG.comp measurable_snd)).mul (hk.comp (measurable_snd.prodMk measurable_fst))).aemeasurable
      _ = ∫⁻ x in B, φ t x * G x * ∫⁻ ζ in A, k x ζ ∂μ ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          rw [lintegral_const_mul]
          exact hk.comp (measurable_const.prodMk measurable_id)
      _ ≤ ∫⁻ x in B, φ t x * G x * L ∂μ := by
          refine setLIntegral_mono' hB fun x hx ↦ ?_
          gcongr
          exact hii x hx
      _ = L * ∫⁻ x in B, φ t x * G x ∂μ := by
          rw [lintegral_mul_const, mul_comm]
          exact (hφ.comp (measurable_const.prodMk measurable_id)).mul hG
  have hanti : Antitone fun t : ℝ ↦ (μ.restrict A) {ζ | t < f ζ} := by
    intro s t hst
    exact measure_mono fun ζ hζ ↦ lt_of_le_of_lt hst hζ
  have hPmeas : Measurable fun t : ℝ ↦ ∫⁻ x in B, φ t x * G x ∂μ := by
    have : Measurable fun p : ℝ × X ↦ φ p.1 p.2 * G p.2 := hφ.mul (hG.comp measurable_snd)
    exact this.lintegral_prod_right'
  calc κ * ∫⁻ t in Ioi 0, (μ.restrict A) {ζ | t < f ζ}
      = ∫⁻ t in Ioi 0, κ * (μ.restrict A) {ζ | t < f ζ} := by
        rw [lintegral_const_mul _ hanti.measurable]
    _ ≤ ∫⁻ t in Ioi 0, L * ∫⁻ x in B, φ t x * G x ∂μ :=
        setLIntegral_mono' measurableSet_Ioi fun t ht ↦ hinner t ht
    _ = L * ∫⁻ t in Ioi 0, ∫⁻ x in B, φ t x * G x ∂μ := by
        rw [lintegral_const_mul _ hPmeas]
    _ = L * ∫⁻ x in B, (∫⁻ t in Ioi 0, φ t x * G x) ∂μ := by
        rw [lintegral_lintegral_swap]
        exact (hφ.mul (hG.comp measurable_snd)).aemeasurable
    _ = L * ∫⁻ x in B, (∫⁻ t in Ioi 0, φ t x) * G x ∂μ := by
        congr 1
        refine lintegral_congr fun x ↦ ?_
        rw [lintegral_mul_const]
        exact hφ.comp (measurable_id.prodMk measurable_const)
    _ ≤ L * ∫⁻ x in B, G x ∂μ := by
        gcongr L * ?_
        refine setLIntegral_mono' hB fun x hx ↦ ?_
        calc (∫⁻ t in Ioi 0, φ t x) * G x ≤ 1 * G x := by gcongr; exact hi x hx
          _ = G x := one_mul _

private theorem bounded_curvature_ball_average_estimate
    (V : RectifiableVarifold (E := EuclideanSpace ℝ (Fin (n + ℓ))) n) {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {Pv : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hPv : V.HasAETangentPlane M Pv) :
    ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (Λ : ℝ) (g : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) (y : EuclideanSpace ℝ (Fin (n + ℓ))) (r s : ℝ), 0 < n → IsOpen U → V.toVarifold.hasGeneralizedMeanCurvatureIn U H → 0 ≤ Λ → (∀ᵐ x ∂V.weight, x ∈ U → ‖H x‖ ≤ Λ) → ContDiffOn ℝ 1 g U → (∀ x ∈ U, 0 ≤ g x) → closedBall y r ⊆ U → 0 < s → s ≤ r → IntegrableOn (fun x ↦ ‖(Pv x).starProjection (gradient g x)‖ * ‖x - y‖ ^ (1 - (n : ℝ))) (closedBall y r) V.weight → (∫ x in closedBall y s, g x ∂V.weight) / s ^ n ≤ Real.exp (Λ * (r - s)) * ((∫ x in closedBall y r, g x ∂V.weight) / r ^ n + (n : ℝ)⁻¹ * ∫ x in closedBall y r, ‖(Pv x).starProjection (gradient g x)‖ * ‖x - y‖ ^ (1 - (n : ℝ)) ∂V.weight) := by
  intro U H Λ g y r s hn hU hH hΛ hHΛ hg hg0 hball hs hsr hint
  have hFV1 : IsFiniteMeasureOnCompacts V.weight := inferInstance
  have hFV3 : AEStronglyMeasurable (fun x ↦ (Pv x).starProjection) V.weight :=
    Grassmannian.continuous_starProjection.comp_aestronglyMeasurable hPv.1.aestronglyMeasurable
  have := hFV1
  set μ := V.weight with hμ
  have hr : 0 < r := hs.trans_le hsr
  have hgcont : ContinuousOn g U := hg.continuousOn
  obtain ⟨Cg0, hCg0⟩ : ∃ C, ∀ x ∈ closedBall y r, ‖g x‖ ≤ C :=
    (isCompact_closedBall y r).exists_bound_of_continuousOn (hgcont.mono hball)
  have hgradcont : ContinuousOn (gradient g) U :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))).symm.continuous.comp_continuousOn
      (hg.continuousOn_fderiv_of_isOpen hU le_rfl)
  obtain ⟨Cg1, hCg1⟩ : ∃ C, ∀ x ∈ closedBall y r, ‖gradient g x‖ ≤ C :=
    (isCompact_closedBall y r).exists_bound_of_continuousOn (hgradcont.mono hball)
  have hTGbound : ∀ x ∈ closedBall y r, ‖(Pv x).starProjection (gradient g x)‖ ≤ Cg1 := fun x hx =>
    (Submodule.norm_starProjection_apply_le _ _).trans (hCg1 x hx)
  have hTGmeas : AEStronglyMeasurable (fun x ↦ (Pv x).starProjection (gradient g x)) μ := by
    have hgm : Measurable (gradient g) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))).symm.continuous.measurable.comp
        (measurable_fderiv ℝ g)
    exact (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))).aestronglyMeasurable_comp₂
      hFV3 hgm.aestronglyMeasurable
  have hfinB : ∀ τ : ℝ, IsFiniteMeasure (μ.restrict (closedBall y τ)) := fun τ => ⟨by
    rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall y τ).measure_lt_top⟩
  have hsubB : ∀ τ ≤ r, closedBall y τ ⊆ closedBall y r := fun τ hτ =>
    closedBall_subset_closedBall hτ
  have hgint : ∀ τ ≤ r, IntegrableOn g (closedBall y τ) μ := fun τ hτ =>
    (hgcont.mono ((hsubB τ hτ).trans hball)).integrableOn_compact (isCompact_closedBall y τ)
  have hFint : ∀ τ ≤ r,
      IntegrableOn (fun x => ‖x - y‖ * ‖(Pv x).starProjection (gradient g x)‖) (closedBall y τ) μ := by
    intro τ hτ
    have := hfinB τ
    refine Integrable.of_bound (C := r * Cg1)
      (((continuous_id.sub continuous_const).norm.aestronglyMeasurable).mul
        hTGmeas.norm).restrict ?_
    refine (ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : ‖x - y‖ ≤ r := by rw [← dist_eq_norm]; exact (mem_closedBall.1 hx).trans hτ
    exact mul_le_mul h1 (hTGbound x (hsubB τ hτ hx)) (norm_nonneg _) hr.le
  have hHint : IntegrableOn H (closedBall y r) μ :=
    hH.1.integrableOn_compact_subset hball (isCompact_closedBall y r)
  have hsubm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin (n + ℓ)) => x - y) μ :=
    (continuous_sub_right y).aestronglyMeasurable
  have hQint : ∀ τ ≤ r, IntegrableOn
      (fun x => inner ℝ (x - y) ((Pv x).starProjection (gradient g x) + g x • H x)) (closedBall y τ) μ := by
    intro τ hτ
    have := hfinB τ
    have h1 : IntegrableOn (fun x => inner ℝ (x - y) ((Pv x).starProjection (gradient g x)))
        (closedBall y τ) μ := by
      refine Integrable.of_bound (C := r * Cg1) ?_ ?_
      · exact (continuous_inner.comp_aestronglyMeasurable₂ hsubm hTGmeas).restrict
      · refine (ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall fun x hx => ?_)
        refine (norm_inner_le_norm _ _).trans ?_
        have h1 : ‖x - y‖ ≤ r := by rw [← dist_eq_norm]; exact (mem_closedBall.1 hx).trans hτ
        exact mul_le_mul h1 (hTGbound x (hsubB τ hτ hx)) (norm_nonneg _) hr.le
    have hHτ : IntegrableOn (fun x => inner ℝ (x - y) (H x)) (closedBall y τ) μ := by
      have hH' := hHint.mono_set (hsubB τ hτ)
      refine (hH'.norm.const_mul r).mono'
        (continuous_inner.comp_aestronglyMeasurable₂ hsubm.restrict hH'.aestronglyMeasurable) ?_
      refine (ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall fun x hx => ?_)
      refine (norm_inner_le_norm _ _).trans ?_
      have h1 : ‖x - y‖ ≤ r := by rw [← dist_eq_norm]; exact (mem_closedBall.1 hx).trans hτ
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have h2 : IntegrableOn (fun x => g x * inner ℝ (x - y) (H x)) (closedBall y τ) μ := by
      refine Integrable.bdd_mul (c := Cg0) hHτ ?_ ?_
      · exact (hgcont.mono ((hsubB τ hτ).trans hball)).aestronglyMeasurable
          measurableSet_closedBall
      · exact (ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall fun x hx =>
          hCg0 x (hsubB τ hτ hx))
    refine (h1.add h2).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, inner_add_right, inner_smul_right]
  set f : ℝ → ℝ := fun τ => (∫ x in closedBall y τ, g x ∂μ) / τ ^ n with hf
  set R : ℝ → ℝ := fun τ =>
    (∫ x in closedBall y τ, ‖x - y‖ * ‖(Pv x).starProjection (gradient g x)‖ ∂μ) / τ ^ (n + 1) with hR
  have hg0B : ∀ x ∈ closedBall y r, 0 ≤ g x := fun x hx => hg0 x (hball hx)
  have hmonog : MonotoneOn (fun τ => ∫ x in closedBall y τ, g x ∂μ) (Icc s r) := by
    intro a ha b hb hab
    exact setIntegral_mono_set (hgint b hb.2)
      ((ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall fun x hx =>
        hg0B x (hsubB b hb.2 hx)))
      (Eventually.of_forall (closedBall_subset_closedBall hab))
  have hmonoF : MonotoneOn
      (fun τ => ∫ x in closedBall y τ, ‖x - y‖ * ‖(Pv x).starProjection (gradient g x)‖ ∂μ) (Icc s r) := by
    intro a ha b hb hab
    exact setIntegral_mono_set (hFint b hb.2)
      (Eventually.of_forall fun x => by positivity)
      (Eventually.of_forall (closedBall_subset_closedBall hab))
  have : IsFiniteMeasure (volume.restrict (Icc s r)) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hfint : IntegrableOn f (Icc s r) := by
    refine Integrable.of_bound (C := (∫ x in closedBall y r, g x ∂μ) / s ^ n) ?_ ?_
    · exact ((aemeasurable_restrict_of_monotoneOn measurableSet_Icc hmonog).div
        (continuous_pow n).aemeasurable).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun τ hτ => ?_)
      have hτ0 : 0 < τ := hs.trans_le hτ.1
      have hI0 : 0 ≤ ∫ x in closedBall y τ, g x ∂μ :=
        setIntegral_nonneg measurableSet_closedBall fun x hx => hg0B x (hsubB τ hτ.2 hx)
      rw [Real.norm_of_nonneg (div_nonneg hI0 (pow_pos hτ0 n).le)]
      calc (∫ x in closedBall y τ, g x ∂μ) / τ ^ n ≤ (∫ x in closedBall y r, g x ∂μ) / τ ^ n :=
            div_le_div_of_nonneg_right (hmonog hτ ⟨hsr, le_rfl⟩ hτ.2) (pow_pos hτ0 n).le
        _ ≤ (∫ x in closedBall y r, g x ∂μ) / s ^ n :=
            div_le_div_of_nonneg_left (setIntegral_nonneg measurableSet_closedBall hg0B)
              (pow_pos hs n) (pow_le_pow_left₀ hs.le hτ.1 n)
  have hRint : IntegrableOn R (Icc s r) := by
    refine Integrable.of_bound
      (C := (∫ x in closedBall y r, ‖x - y‖ * ‖(Pv x).starProjection (gradient g x)‖ ∂μ) / s ^ (n + 1)) ?_ ?_
    · exact ((aemeasurable_restrict_of_monotoneOn measurableSet_Icc hmonoF).div
        (continuous_pow (n + 1)).aemeasurable).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun τ hτ => ?_)
      have hτ0 : 0 < τ := hs.trans_le hτ.1
      have hI0 : 0 ≤ ∫ x in closedBall y τ, ‖x - y‖ * ‖(Pv x).starProjection (gradient g x)‖ ∂μ :=
        setIntegral_nonneg measurableSet_closedBall fun x _ => by positivity
      rw [Real.norm_of_nonneg (div_nonneg hI0 (pow_pos hτ0 _).le)]
      calc (∫ x in closedBall y τ, ‖x - y‖ * ‖(Pv x).starProjection (gradient g x)‖ ∂μ) / τ ^ (n + 1)
          ≤ (∫ x in closedBall y r, ‖x - y‖ * ‖(Pv x).starProjection (gradient g x)‖ ∂μ) / τ ^ (n + 1) :=
            div_le_div_of_nonneg_right (hmonoF hτ ⟨hsr, le_rfl⟩ hτ.2) (pow_pos hτ0 _).le
        _ ≤ (∫ x in closedBall y r, ‖x - y‖ * ‖(Pv x).starProjection (gradient g x)‖ ∂μ) / s ^ (n + 1) :=
            div_le_div_of_nonneg_left
              (setIntegral_nonneg measurableSet_closedBall fun x _ => by positivity)
              (pow_pos hs _) (pow_le_pow_left₀ hs.le hτ.1 _)
  have hR0 : ∀ τ, 0 < τ → 0 ≤ R τ := fun τ hτ =>
    div_nonneg (integral_nonneg fun x => by positivity) (pow_pos hτ _).le
  set P := ∫ τ in Ioc s r, R τ with hP
  have hstepA : ∀ σ ∈ Icc s r, f σ ≤ (f r + P) + Λ * ∫ τ in Ioc σ r, f τ := by
    intro σ hσ
    have hσ0 : 0 < σ := hs.trans_le hσ.1
    obtain ⟨hQi, -, hid⟩ := V.weighted_monotonicity_identity (h := g) (ξ := y) (σ := σ) (ρ := r) hPv hU hH hg
      (fun x hx => hball hx.2) hσ0 hσ.2
    have hW0 : 0 ≤ ∫ x in closedBall y r \ closedBall y σ,
        g x * ((‖(Pv x).normalProjection (x - y)‖ ^ 2 / ‖x - y‖ ^ 2) / ‖x - y‖ ^ n) ∂μ := by
      refine setIntegral_nonneg (measurableSet_closedBall.diff measurableSet_closedBall)
        fun x hx => ?_
      have : 0 ≤ (‖(Pv x).normalProjection (x - y)‖ ^ 2 / ‖x - y‖ ^ 2) := by positivity
      exact mul_nonneg (hg0B x hx.1) (div_nonneg this (by positivity))
    have hQlow : ∀ τ ∈ Ioc σ r, -R τ - Λ * f τ ≤
        (∫ x in closedBall y τ, inner ℝ (x - y) ((Pv x).starProjection (gradient g x) + g x • H x) ∂μ) /
          τ ^ (n + 1) := by
      intro τ hτ
      have hτ0 : 0 < τ := hσ0.trans hτ.1
      have hτr : τ ≤ r := hτ.2
      have hint1 : ∫ x in closedBall y τ,
            (-(‖x - y‖ * ‖(Pv x).starProjection (gradient g x)‖) - τ * Λ * g x) ∂μ ≤
          ∫ x in closedBall y τ, inner ℝ (x - y) ((Pv x).starProjection (gradient g x) + g x • H x) ∂μ := by
        refine integral_mono_ae ((hFint τ hτr).neg.sub ((hgint τ hτr).const_mul (τ * Λ)))
          (hQint τ hτr) ?_
        filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_restrict_of_ae hHΛ]
          with x hx hHx
        have hxU : x ∈ U := hball (hsubB τ hτr hx)
        have hgx : 0 ≤ g x := hg0 x hxU
        have hxy : ‖x - y‖ ≤ τ := by rw [← dist_eq_norm]; exact mem_closedBall.1 hx
        have hH1 : ‖H x‖ ≤ Λ := hHx hxU
        have i1 : -(‖x - y‖ * ‖(Pv x).starProjection (gradient g x)‖) ≤
            inner ℝ (x - y) ((Pv x).starProjection (gradient g x)) :=
          neg_le_of_abs_le (abs_real_inner_le_norm _ _)
        have i2 : -(‖x - y‖ * ‖H x‖) ≤ inner ℝ (x - y) (H x) :=
          neg_le_of_abs_le (abs_real_inner_le_norm _ _)
        have i3 : ‖x - y‖ * ‖H x‖ ≤ τ * Λ := mul_le_mul hxy hH1 (norm_nonneg _) hτ0.le
        simp only [inner_add_right, inner_smul_right]
        nlinarith [mul_le_mul_of_nonneg_left i3 hgx, mul_le_mul_of_nonneg_left i2 hgx]
      have heq : ∫ x in closedBall y τ,
            (-(‖x - y‖ * ‖(Pv x).starProjection (gradient g x)‖) - τ * Λ * g x) ∂μ =
          -(∫ x in closedBall y τ, ‖x - y‖ * ‖(Pv x).starProjection (gradient g x)‖ ∂μ) -
            τ * Λ * ∫ x in closedBall y τ, g x ∂μ := by
        rw [integral_sub (f := fun x => -(‖x - y‖ * ‖(Pv x).starProjection (gradient g x)‖))
          (g := fun x => τ * Λ * g x) (hFint τ hτr).neg ((hgint τ hτr).const_mul (τ * Λ)),
          integral_neg, integral_const_mul]
      rw [heq] at hint1
      have hpos : (0 : ℝ) < τ ^ (n + 1) := pow_pos hτ0 _
      have hfτ : f τ = (∫ x in closedBall y τ, g x ∂μ) / τ ^ n := rfl
      have hRτ : R τ =
          (∫ x in closedBall y τ, ‖x - y‖ * ‖(Pv x).starProjection (gradient g x)‖ ∂μ) / τ ^ (n + 1) := rfl
      rw [hfτ, hRτ, le_div_iff₀ hpos]
      have hexp : τ ^ (n + 1) = τ ^ n * τ := pow_succ τ n
      have hτn : (0 : ℝ) < τ ^ n := pow_pos hτ0 n
      calc (-((∫ x in closedBall y τ, ‖x - y‖ * ‖(Pv x).starProjection (gradient g x)‖ ∂μ) / τ ^ (n + 1)) -
            Λ * ((∫ x in closedBall y τ, g x ∂μ) / τ ^ n)) * τ ^ (n + 1)
          = -(∫ x in closedBall y τ, ‖x - y‖ * ‖(Pv x).starProjection (gradient g x)‖ ∂μ) -
            τ * Λ * ∫ x in closedBall y τ, g x ∂μ := by
            rw [hexp]; field_simp
        _ ≤ _ := hint1
    have hT : -(∫ τ in Ioc σ r, R τ) - Λ * ∫ τ in Ioc σ r, f τ ≤
        ∫ τ in Ioc σ r, (∫ x in closedBall y τ,
          inner ℝ (x - y) ((Pv x).starProjection (gradient g x) + g x • H x) ∂μ) / τ ^ (n + 1) := by
      have hsubI : Ioc σ r ⊆ Icc s r := fun τ hτ => ⟨hσ.1.trans hτ.1.le, hτ.2⟩
      have hRi := hRint.mono_set hsubI
      have hfi := hfint.mono_set hsubI
      rw [← integral_neg, ← integral_const_mul, ← integral_sub (f := fun τ => -R τ)
        (g := fun τ => Λ * f τ) hRi.neg (hfi.const_mul Λ)]
      exact setIntegral_mono_on (hRi.neg.sub (hfi.const_mul Λ)) hQi measurableSet_Ioc hQlow
    have hRle : ∫ τ in Ioc σ r, R τ ≤ P := by
      refine setIntegral_mono_set (hRint.mono_set Ioc_subset_Icc_self) ?_ ?_
      · exact (ae_restrict_iff' measurableSet_Ioc).2
          (Eventually.of_forall fun τ hτ => hR0 τ (hs.trans hτ.1))
      · exact Eventually.of_forall (Ioc_subset_Ioc_left hσ.1)
    have hfr : f r = (∫ x in closedBall y r, g x ∂μ) / r ^ n := rfl
    have hfσ : f σ = (∫ x in closedBall y σ, g x ∂μ) / σ ^ n := rfl
    rw [hfσ, hfr]
    rw [hfr] at *
    linarith
  have hB := backward_integral_gronwall_Ioc s r Λ (f r + P) f hsr hΛ hfint hstepA s
    ⟨le_rfl, hsr⟩
  set Kg := ∫ x in closedBall y r, ‖(Pv x).starProjection (gradient g x)‖ * ‖x - y‖ ^ (1 - (n : ℝ)) ∂μ
    with hKg
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hKg0 : 0 ≤ Kg := setIntegral_nonneg measurableSet_closedBall fun x _ => by positivity
  have hstepC : P ≤ (n : ℝ)⁻¹ * Kg := by
    set Fe : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ≥0∞ := fun x => ENNReal.ofReal (‖x - y‖ * ‖(Pv x).starProjection (gradient g x)‖)
      with hFe
    have hFeae : AEMeasurable Fe μ :=
      ENNReal.measurable_ofReal.comp_aemeasurable ((hsubm.norm.mul hTGmeas.norm).aemeasurable)
    have h1 : ENNReal.ofReal P = ∫⁻ τ in Ioc s r, ENNReal.ofReal (R τ) :=
      ofReal_integral_eq_lintegral_ofReal (hRint.mono_set Ioc_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioc).2
          (Eventually.of_forall fun τ hτ => hR0 τ (hs.trans hτ.1)))
    have h2 : ∀ τ ∈ Ioc s r, ENNReal.ofReal (R τ) = ∫⁻ x in closedBall y r,
        ENNReal.ofReal (τ ^ (-(n : ℝ) - 1)) * (closedBall y τ).indicator Fe x ∂μ := by
      intro τ hτ
      have hτ0 : 0 < τ := hs.trans hτ.1
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_indicator measurableSet_closedBall,
        Measure.restrict_restrict measurableSet_closedBall, Set.inter_eq_left.2 (hsubB τ hτ.2),
        ← ofReal_integral_eq_lintegral_ofReal (hFint τ hτ.2)
          (Eventually.of_forall fun x => by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have : τ ^ (-(n : ℝ) - 1) = (τ ^ (n + 1))⁻¹ := by
        rw [show -(n : ℝ) - 1 = -((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg hτ0.le,
          Real.rpow_natCast]
      rw [this, hR]
      simp only
      rw [div_eq_inv_mul]
    have hmeasP : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin (n + ℓ)) | dist p.2 y ≤ p.1} :=
      measurableSet_le (by fun_prop) measurable_fst
    have h3 : ∫⁻ τ in Ioc s r, ∫⁻ x in closedBall y r,
        ENNReal.ofReal (τ ^ (-(n : ℝ) - 1)) * (closedBall y τ).indicator Fe x ∂μ =
        ∫⁻ x in closedBall y r, (∫⁻ τ in Ioc s r,
          ENNReal.ofReal (τ ^ (-(n : ℝ) - 1)) * (closedBall y τ).indicator Fe x) ∂μ := by
      refine lintegral_lintegral_swap ?_
      have heq : Function.uncurry (fun (τ : ℝ) (x : EuclideanSpace ℝ (Fin (n + ℓ))) =>
          ENNReal.ofReal (τ ^ (-(n : ℝ) - 1)) * (closedBall y τ).indicator Fe x) =
          fun p : ℝ × EuclideanSpace ℝ (Fin (n + ℓ)) => ENNReal.ofReal (p.1 ^ (-(n : ℝ) - 1)) *
            {p : ℝ × EuclideanSpace ℝ (Fin (n + ℓ)) | dist p.2 y ≤ p.1}.indicator (fun p => Fe p.2) p := by
        ext ⟨τ, x⟩
        simp only [Function.uncurry_apply_pair, Set.indicator, mem_closedBall, Set.mem_ofPred_eq]
      rw [heq]
      refine (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _)).aemeasurable.mul ?_
      exact (hFeae.restrict.comp_snd).indicator hmeasP
    have h4 : ∀ x ∈ closedBall y r, (∫⁻ τ in Ioc s r,
        ENNReal.ofReal (τ ^ (-(n : ℝ) - 1)) * (closedBall y τ).indicator Fe x) ≤
        ENNReal.ofReal ((n : ℝ)⁻¹ * (‖(Pv x).starProjection (gradient g x)‖ * ‖x - y‖ ^ (1 - (n : ℝ)))) := by
      intro x hx
      by_cases hd : ‖x - y‖ = 0
      · have hFe0 : Fe x = 0 := by simp only [hFe, hd, zero_mul, ENNReal.ofReal_zero]
        have : ∀ τ, ENNReal.ofReal (τ ^ (-(n : ℝ) - 1)) * (closedBall y τ).indicator Fe x = 0 := by
          intro τ
          by_cases hm : x ∈ closedBall y τ
          · rw [Set.indicator_of_mem hm, hFe0, mul_zero]
          · rw [Set.indicator_of_notMem hm, mul_zero]
        simp only [this, lintegral_zero]
        exact bot_le
      · have hdpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
        have hpt : ∀ τ, ENNReal.ofReal (τ ^ (-(n : ℝ) - 1)) * (closedBall y τ).indicator Fe x =
            (Ici ‖x - y‖).indicator (fun τ => ENNReal.ofReal (τ ^ (-(n : ℝ) - 1)) * Fe x) τ := by
          intro τ
          by_cases hm : x ∈ closedBall y τ
          · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (by
              rw [mem_closedBall, dist_eq_norm] at hm; exact hm)]
          · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (by
              rw [mem_closedBall, dist_eq_norm] at hm; simpa using hm), mul_zero]
        have hexp : -(n : ℝ) - 1 < -1 := by linarith
        calc ∫⁻ τ in Ioc s r, ENNReal.ofReal (τ ^ (-(n : ℝ) - 1)) * (closedBall y τ).indicator Fe x
            ≤ ∫⁻ τ, ENNReal.ofReal (τ ^ (-(n : ℝ) - 1)) * (closedBall y τ).indicator Fe x :=
              setLIntegral_le_lintegral _ _
          _ = ∫⁻ τ in Ici ‖x - y‖, ENNReal.ofReal (τ ^ (-(n : ℝ) - 1)) * Fe x := by
              simp_rw [hpt]
              rw [lintegral_indicator measurableSet_Ici]
          _ = ∫⁻ τ in Ioi ‖x - y‖, ENNReal.ofReal (τ ^ (-(n : ℝ) - 1)) * Fe x :=
              setLIntegral_congr Ioi_ae_eq_Ici.symm
          _ = ENNReal.ofReal (∫ τ in Ioi ‖x - y‖, τ ^ (-(n : ℝ) - 1)) * Fe x := by
              rw [lintegral_mul_const' _ _ (by simp only [hFe]; exact ENNReal.ofReal_ne_top),
                ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hexp hdpos)]
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
              exact Real.rpow_nonneg (hdpos.trans hτ).le _
          _ = ENNReal.ofReal
                ((n : ℝ)⁻¹ * (‖(Pv x).starProjection (gradient g x)‖ * ‖x - y‖ ^ (1 - (n : ℝ)))) := by
              rw [integral_Ioi_rpow_of_lt hexp hdpos, hFe]
              simp only
              rw [← ENNReal.ofReal_mul (by
                have : -(n : ℝ) - 1 + 1 = -(n : ℝ) := by ring
                rw [this, neg_div_neg_eq]
                positivity)]
              congr 1
              have h1 : -(n : ℝ) - 1 + 1 = -(n : ℝ) := by ring
              rw [h1]
              have h2 : ‖x - y‖ ^ (1 - (n : ℝ)) = ‖x - y‖ * ‖x - y‖ ^ (-(n : ℝ)) := by
                rw [show (1 : ℝ) - n = 1 + (-(n : ℝ)) by ring, Real.rpow_add hdpos, Real.rpow_one]
              rw [h2]
              field_simp
    have h5 : ∫⁻ x in closedBall y r,
        ENNReal.ofReal ((n : ℝ)⁻¹ * (‖(Pv x).starProjection (gradient g x)‖ * ‖x - y‖ ^ (1 - (n : ℝ)))) ∂μ =
        ENNReal.ofReal ((n : ℝ)⁻¹ * Kg) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
        (Eventually.of_forall fun x => by positivity), integral_const_mul]
    have hfinal : ENNReal.ofReal P ≤ ENNReal.ofReal ((n : ℝ)⁻¹ * Kg) := by
      rw [h1, setLIntegral_congr_fun measurableSet_Ioc h2, h3, ← h5]
      exact setLIntegral_mono' measurableSet_closedBall h4
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfinal
  have hfs : f s = (∫ x in closedBall y s, g x ∂μ) / s ^ n := rfl
  have hfr : f r = (∫ x in closedBall y r, g x ∂μ) / r ^ n := rfl
  rw [← hfs, ← hfr]
  calc f s ≤ (f r + P) * Real.exp (Λ * (r - s)) := hB
    _ ≤ (f r + (n : ℝ)⁻¹ * Kg) * Real.exp (Λ * (r - s)) := by gcongr
    _ = Real.exp (Λ * (r - s)) * (f r + (n : ℝ)⁻¹ * Kg) := mul_comm _ _

private theorem density_point_mean_value_estimate
    (V : RectifiableVarifold (E := EuclideanSpace ℝ (Fin (n + ℓ))) n) {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {Pv : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hPv : V.HasAETangentPlane M Pv) :
    ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (Λ : ℝ) (g : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) (ζ : EuclideanSpace ℝ (Fin (n + ℓ))) (r θ₀ : ℝ), 0 < n → IsOpen U → V.toVarifold.hasGeneralizedMeanCurvatureIn U H → 0 ≤ Λ → (∀ᵐ x ∂V.weight, x ∈ U → ‖H x‖ ≤ Λ) → ContDiffOn ℝ 1 g U → (∀ x ∈ U, 0 ≤ g x) → 0 < r → closedBall ζ r ⊆ U → Tendsto (fun ρ ↦ V.weight.real (closedBall ζ ρ) / (euclideanUnitBallVolume n * ρ ^ n)) (𝓝[>] 0) (𝓝 θ₀) → 1 ≤ θ₀ → IntegrableOn (fun x ↦ ‖(Pv x).starProjection (gradient g x)‖ * ‖x - ζ‖ ^ (1 - (n : ℝ))) (closedBall ζ r) V.weight → euclideanUnitBallVolume n * g ζ ≤ Real.exp (Λ * r) * ((∫ x in closedBall ζ r, g x ∂V.weight) / r ^ n + (n : ℝ)⁻¹ * ∫ x in closedBall ζ r, ‖(Pv x).starProjection (gradient g x)‖ * ‖x - ζ‖ ^ (1 - (n : ℝ)) ∂V.weight) := by
  intro U H Λ g ζ r θ₀ hn hU hH hΛ hHΛ hg hg0 hr hball hdens hθ hint
  have hFV1 : IsFiniteMeasureOnCompacts V.weight := inferInstance
  have hFV3 : AEStronglyMeasurable (fun x ↦ (Pv x).starProjection) V.weight :=
    Grassmannian.continuous_starProjection.comp_aestronglyMeasurable hPv.1.aestronglyMeasurable
  set μ := V.weight
  set Q := (∫ x in closedBall ζ r, g x ∂μ) / r ^ n + (n : ℝ)⁻¹ *
    ∫ x in closedBall ζ r, ‖(Pv x).starProjection (gradient g x)‖ * ‖x - ζ‖ ^ (1 - (n : ℝ)) ∂μ
  have hζU : ζ ∈ U := hball (mem_closedBall_self hr.le)
  have hω : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  have hF : ∀ s : ℝ, 0 < s → s ≤ r →
      (∫ x in closedBall ζ s, g x ∂μ) / s ^ n ≤ Real.exp (Λ * (r - s)) * Q := fun s hs hsr =>
    bounded_curvature_ball_average_estimate V hPv U H Λ g ζ r s hn
      hU hH hΛ hHΛ hg hg0 hball hs hsr hint
  set D : ℝ → ℝ := fun s => μ.real (closedBall ζ s) / (euclideanUnitBallVolume n * s ^ n) with hD
  have hDlim : Tendsto D (𝓝[>] 0) (𝓝 θ₀) := hdens
  have hgcont : ContinuousAt g ζ := hg.continuousOn.continuousAt (hU.mem_nhds hζU)
  set E : ℝ → ℝ := fun s => (∫ x in closedBall ζ s, (g x - g ζ) ∂μ) / s ^ n with hE
  have hElim : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    set K := euclideanUnitBallVolume n * (θ₀ + 1) with hK
    have hKpos : 0 < K := by
      have : (0:ℝ) < θ₀ + 1 := by linarith
      positivity
    obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1 hgcont (η / (2 * K)) (by positivity)
    have hD1 : ∀ᶠ s in 𝓝[>] (0:ℝ), D s < θ₀ + 1 := hDlim (Iio_mem_nhds (by linarith))
    have hsmall : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 (min δ r) :=
      Ioo_mem_nhdsGT (lt_min hδ hr)
    filter_upwards [hD1, hsmall] with s hDs hs
    have hs0 : 0 < s := hs.1
    have hsδ : s < δ := hs.2.trans_le (min_le_left _ _)
    have hsn : 0 < s ^ n := pow_pos hs0 n
    have hfin : μ (closedBall ζ s) < ⊤ := (isCompact_closedBall ζ s).measure_lt_top
    have hbound :
        ‖∫ x in closedBall ζ s, (g x - g ζ) ∂μ‖ ≤ η / (2 * K) * μ.real (closedBall ζ s) := by
      have := norm_setIntegral_le_of_norm_le_const hfin (C := η / (2 * K)) (f := fun x => g x - g ζ)
        (fun x hx => by
          have hxζ : dist x ζ < δ := lt_of_le_of_lt (mem_closedBall.1 hx) hsδ
          exact (le_of_lt (by simpa [Real.dist_eq] using hδg hxζ)))
      linarith [this]
    have hμs : μ.real (closedBall ζ s) = D s * (euclideanUnitBallVolume n * s ^ n) := by
      rw [hD]; field_simp
    rw [dist_zero_right, hE]
    simp only
    rw [norm_div, Real.norm_of_nonneg hsn.le, div_lt_iff₀ hsn]
    calc ‖∫ x in closedBall ζ s, (g x - g ζ) ∂μ‖
        ≤ η / (2 * K) * μ.real (closedBall ζ s) := hbound
      _ = η / (2 * K) * (D s * (euclideanUnitBallVolume n * s ^ n)) := by rw [hμs]
      _ ≤ η / (2 * K) * ((θ₀ + 1) * (euclideanUnitBallVolume n * s ^ n)) := by gcongr
      _ = η / 2 * s ^ n := by rw [hK]; field_simp
      _ < η * s ^ n := by nlinarith
  have hFlim : Tendsto (fun s => (∫ x in closedBall ζ s, g x ∂μ) / s ^ n) (𝓝[>] 0)
      (𝓝 (g ζ * (euclideanUnitBallVolume n * θ₀) + 0)) := by
    have h1 : Tendsto (fun s => g ζ * (euclideanUnitBallVolume n * D s) + E s) (𝓝[>] 0)
        (𝓝 (g ζ * (euclideanUnitBallVolume n * θ₀) + 0)) :=
      ((hDlim.const_mul (euclideanUnitBallVolume n)).const_mul (g ζ)).add hElim
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs
    have hsn : 0 < s ^ n := pow_pos hs.1 n
    have hsub : closedBall ζ s ⊆ U := (closedBall_subset_closedBall hs.2.le).trans hball
    have hgint : IntegrableOn g (closedBall ζ s) μ :=
      (hg.continuousOn.mono hsub).integrableOn_compact (isCompact_closedBall ζ s)
    have hfin : μ (closedBall ζ s) ≠ ⊤ := (isCompact_closedBall ζ s).measure_lt_top.ne
    simp only [hD, hE]
    rw [integral_sub hgint (integrableOn_const hfin), setIntegral_const, smul_eq_mul]
    field_simp
    ring
  have hQlim : Tendsto (fun s => Real.exp (Λ * (r - s)) * Q) (𝓝[>] 0)
      (𝓝 (Real.exp (Λ * r) * Q)) := by
    have : Continuous fun s : ℝ => Real.exp (Λ * (r - s)) * Q := by fun_prop
    have h := this.tendsto 0
    simp only [sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hle : g ζ * (euclideanUnitBallVolume n * θ₀) + 0 ≤ Real.exp (Λ * r) * Q := by
    refine le_of_tendsto_of_tendsto hFlim hQlim ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs
    exact hF s hs.1 hs.2.le
  have hgζ : 0 ≤ g ζ := hg0 ζ hζU
  calc euclideanUnitBallVolume n * g ζ ≤ g ζ * (euclideanUnitBallVolume n * θ₀) + 0 := by
        nlinarith [mul_nonneg (mul_nonneg hω.le hgζ) (sub_nonneg.2 hθ)]
    _ ≤ _ := hle

private theorem tangentialGradient_comp_of_differentiableAt : ∀ (P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))) (h : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) (ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin (n + ℓ))), DifferentiableAt ℝ h x → DifferentiableAt ℝ ψ (h x) → (P x).starProjection (gradient (fun y ↦ ψ (h y)) x) = deriv ψ (h x) • (P x).starProjection (gradient h x) := by
  intro P h ψ x hh hψ
  have hcomp : fderiv ℝ (fun y ↦ ψ (h y)) x = deriv ψ (h x) • fderiv ℝ h x :=
    (hψ.hasDerivAt.comp_hasFDerivAt x hh.hasFDerivAt).fderiv
  simp only [gradient, hcomp, map_smul]

namespace Varifold

theorem RectifiableVarifold.poincare_inequality (hn : 0 < n) {α Γ : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hΓ : 0 < Γ) :
    ∃ β c : ℝ, 0 < β ∧ β < 1 / 2 ∧ 0 < c ∧
      ∀ (ℓ : ℕ) (V : RectifiableVarifold (E := EuclideanSpace ℝ (Fin (n + ℓ))) n)
        (U : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
        (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (Λ : ℝ)
        (h : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) (ξ : EuclideanSpace ℝ (Fin (n + ℓ))) (ρ : ℝ)
        (hU : IsOpen U),
        V.toVarifold.hasGeneralizedMeanCurvatureIn U H → (∀ᵐ x ∂V.weight, x ∈ U → ‖H x‖ ≤ Λ) →
        (V.restrictOpen hU).hasMultiplicityGE 1 →
        ContDiffOn ℝ 1 h U → (∀ x ∈ U, 0 ≤ h x) → 0 < ρ → closedBall ξ (2 * ρ) ⊆ U →
        V.weight.real {x | x ∈ closedBall ξ ρ ∧ 0 < h x} ≤
          (1 - α) * euclideanUnitBallVolume n * ρ ^ n →
        Real.exp (Λ * ρ) ≤ 1 + α → V.weight.real (closedBall ξ (2 * ρ)) ≤ Γ * ρ ^ n →
        ∫ x in closedBall ξ (β * ρ), h x ∂V.weight ≤
          c * ρ * ∫ z in closedBall ξ ρ ×ˢ (univ : Set (Grassmannian n
            (EuclideanSpace ℝ (Fin (n + ℓ))))), ‖z.2.starProjection (gradient h z.1)‖ ∂V.toMeasure := by
  have hω : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨β, hβ0, hβ1, hβkey⟩ : ∃ β : ℝ, 0 < β ∧ β < 1 / 2 ∧
      (1 - α ^ 2) * ((1 - β) ^ n)⁻¹ ≤ 1 - α ^ 2 / 2 := by
    refine ⟨min (1 / 4) (α ^ 2 / (4 * n)), lt_min (by norm_num) (by positivity),
      (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    set β := min (1 / 4 : ℝ) (α ^ 2 / (4 * n)) with hβ
    have hβ14 : β ≤ 1 / 4 := min_le_left _ _
    have hb : (1 : ℝ) - α ^ 2 / 4 ≤ (1 - β) ^ n := by
      have h1 := one_add_mul_le_pow (a := -β) (by linarith) n
      have h2 : (n : ℝ) * β ≤ α ^ 2 / 4 := by
        have : β ≤ α ^ 2 / (4 * n) := min_le_right _ _
        calc (n : ℝ) * β ≤ n * (α ^ 2 / (4 * n)) := by gcongr
          _ = α ^ 2 / 4 := by field_simp
      calc (1 : ℝ) - α ^ 2 / 4 ≤ 1 + n * (-β) := by linarith
        _ ≤ (1 + -β) ^ n := h1
        _ = (1 - β) ^ n := by ring
    have hα2 : α ^ 2 < 1 := pow_lt_one₀ hα0.le hα1 two_ne_zero
    have hpos : (0 : ℝ) < 1 - α ^ 2 / 4 := by linarith
    have hpos' : (0 : ℝ) < (1 - β) ^ n := hpos.trans_le hb
    rw [← div_eq_mul_inv, div_le_iff₀ hpos']
    calc 1 - α ^ 2 ≤ (1 - α ^ 2 / 2) * (1 - α ^ 2 / 4) := by
          linarith [sq_nonneg α, sq_nonneg (α ^ 2)]
      _ ≤ (1 - α ^ 2 / 2) * (1 - β) ^ n := mul_le_mul_of_nonneg_left hb (by linarith)
  refine ⟨β, 8 * Γ / (α ^ 2 * euclideanUnitBallVolume n), hβ0, hβ1, by positivity, ?_⟩
  intro ℓ V U H Λ h ξ ρ hU hH hHΛ hmult hh hh0 hρ hball hmeas hexp hΓρ
  classical
  obtain ⟨M, θ, Pv, hM, hθ', hPm, hPt, hVeq, -⟩ :=
    V.exists_representation_of_hasMultiplicityGE hU hmult
  have hFV1 : IsFiniteMeasureOnCompacts V.weight := inferInstance
  have hPv : V.HasAETangentPlane M Pv := by
    rw [hVeq]
    exact RectifiableVarifold.ofTangentField_hasAETangentPlane hM hθ' hPm hPt
  have hFV3 : AEStronglyMeasurable (fun x ↦ (Pv x).starProjection) V.weight :=
    Grassmannian.continuous_starProjection.comp_aestronglyMeasurable hPv.1.aestronglyMeasurable
  rw [hPv.setIntegral_toMeasure _ measurableSet_closedBall]
  set μ := V.weight with hμ
  set Λ' := max Λ 0 with hΛ'
  have hΛ'0 : 0 ≤ Λ' := le_max_right _ _
  have hHΛ' : ∀ᵐ x ∂μ, x ∈ U → ‖H x‖ ≤ Λ' :=
    hHΛ.mono fun x hx hxU => (hx hxU).trans (le_max_left _ _)
  have hexp' : Real.exp (Λ' * ρ) ≤ 1 + α := by
    rcases le_total 0 Λ with hΛ0 | hΛ0
    · rw [hΛ', max_eq_left hΛ0]; exact hexp
    · rw [hΛ', max_eq_right hΛ0, zero_mul, Real.exp_zero]; linarith
  have hLp : ∀ K, IsCompact K → K ⊆ U →
      MemLp H (ENNReal.ofReal ((n : ℝ) + 1)) (V.weight.restrict K) := by
    intro K hK hKU
    have : IsFiniteMeasure (μ.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    have hint : IntegrableOn H K μ := hH.1.integrableOn_compact_subset hKU hK
    refine MemLp.of_bound hint.aestronglyMeasurable Λ' ?_
    rw [ae_restrict_iff' hK.measurableSet]
    exact hHΛ'.mono fun x hx hxK => hx (hKU hxK)
  have hn1 : (n : ℝ) < (n : ℝ) + 1 := by linarith
  obtain ⟨Θ, hDens, -, hΘ, -⟩ :=
    V.lp_support_representation hn hU hH hn1 hLp hmult
  have hBU : closedBall ξ ρ ⊆ U :=
    (closedBall_subset_closedBall (by linarith : ρ ≤ 2 * ρ)).trans hball
  have hgrowth : ∀ y ∈ closedBall ξ ρ, ∀ s : ℝ, 0 < s → s ≤ ρ →
      μ (closedBall y s) ≤ ENNReal.ofReal (2 * Γ * s ^ n) := by
    intro y hy s hs hsρ
    have hyξ : dist y ξ ≤ ρ := mem_closedBall.1 hy
    have hy2 : closedBall y ρ ⊆ closedBall ξ (2 * ρ) := closedBall_subset_closedBall' (by linarith)
    have hyball : closedBall y ρ ⊆ U := hy2.trans hball
    have hzero : ∀ x, (Pv x).starProjection (gradient (fun _ => (1 : ℝ)) x) = 0 := by
      intro x
      simp [gradient_fun_const]
    have key := bounded_curvature_ball_average_estimate V hPv U H Λ'
      (fun _ => 1) y ρ s hn hU hH hΛ'0 hHΛ' contDiffOn_const
      (fun _ _ => zero_le_one) hyball hs hsρ (by simp)
    simp only [hzero, norm_zero, zero_mul, integral_zero, mul_zero, add_zero,
      setIntegral_const, smul_eq_mul, mul_one] at key
    have hfin : μ (closedBall y s) ≠ ⊤ := (isCompact_closedBall y s).measure_lt_top.ne
    have hfin2 : μ (closedBall ξ (2 * ρ)) ≠ ⊤ := (isCompact_closedBall ξ (2 * ρ)).measure_lt_top.ne
    have h1 : μ.real (closedBall y ρ) ≤ Γ * ρ ^ n :=
      (measureReal_mono hy2 hfin2).trans hΓρ
    have h2 : Real.exp (Λ' * (ρ - s)) ≤ 1 + α :=
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hΛ'0)).trans hexp'
    have hsn : (0 : ℝ) < s ^ n := pow_pos hs n
    have hρn : (0 : ℝ) < ρ ^ n := pow_pos hρ n
    have h3 : μ.real (closedBall y s) ≤ Real.exp (Λ' * (ρ - s)) * (μ.real (closedBall y ρ) / ρ ^ n) * s ^ n := by
      rwa [div_le_iff₀ hsn] at key
    have h4 : μ.real (closedBall y ρ) / ρ ^ n ≤ Γ := by rwa [div_le_iff₀ hρn]
    have h5 : 0 ≤ μ.real (closedBall y ρ) / ρ ^ n := by positivity
    rw [← ENNReal.ofReal_toReal hfin]
    apply ENNReal.ofReal_le_ofReal
    change μ.real (closedBall y s) ≤ 2 * Γ * s ^ n
    calc μ.real (closedBall y s) ≤ Real.exp (Λ' * (ρ - s)) * (μ.real (closedBall y ρ) / ρ ^ n) * s ^ n := h3
      _ ≤ (1 + α) * Γ * s ^ n := by gcongr
      _ ≤ 2 * Γ * s ^ n := by gcongr; linarith
  have hkernel : ∀ x ∈ closedBall ξ ρ, ∀ s : ℝ, 0 < s → s ≤ ρ →
      ∫⁻ z in closedBall x s, ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℝ))) ∂μ ≤
        ENNReal.ofReal (n * (2 * Γ) * s) := fun x hx =>
    closedBall_rpow_kernel_lintegral_le_of_growth μ n x ρ (2 * Γ) hn (hgrowth x hx)
  set c := 8 * Γ / (α ^ 2 * euclideanUnitBallVolume n) with hc
  set A := closedBall ξ (β * ρ) with hA
  set B := closedBall ξ ρ with hB
  set r₀ := (1 - β) * ρ with hr₀
  have hr₀pos : 0 < r₀ := mul_pos (by linarith) hρ
  have hr₀ρ : r₀ ≤ ρ := by rw [hr₀]; exact mul_le_of_le_one_left hρ.le (by linarith)
  have hAB : A ⊆ B := closedBall_subset_closedBall (mul_le_of_le_one_left hρ.le (by linarith))
  have hball₀ : ∀ ζ ∈ A, closedBall ζ r₀ ⊆ B := fun ζ hζ =>
    closedBall_subset_closedBall' (by rw [mem_closedBall] at hζ; linarith)
  have hTGmeas_of : ∀ f : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ, AEStronglyMeasurable (fun x ↦ (Pv x).starProjection (gradient f x)) μ := by
    intro f
    have hgm : Measurable (gradient f) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))).symm.continuous.measurable.comp (measurable_fderiv ℝ f)
    exact (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))).aestronglyMeasurable_comp₂
      hFV3 hgm.aestronglyMeasurable
  have hgradcont : ContinuousOn (gradient h) U :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))).symm.continuous.comp_continuousOn
      (hh.continuousOn_fderiv_of_isOpen hU le_rfl)
  obtain ⟨Cg, hCg⟩ : ∃ C, ∀ x ∈ B, ‖gradient h x‖ ≤ C :=
    (isCompact_closedBall ξ ρ).exists_bound_of_continuousOn (hgradcont.mono hBU)
  have hTGbound : ∀ x ∈ B, ‖(Pv x).starProjection (gradient h x)‖ ≤ Cg := fun x hx =>
    (Submodule.norm_starProjection_apply_le _ _).trans (hCg x hx)
  have : IsFiniteMeasure (μ.restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall ξ ρ).measure_lt_top⟩
  have hTGint : IntegrableOn (fun x => ‖(Pv x).starProjection (gradient h x)‖) B μ :=
    Integrable.of_bound (hTGmeas_of h).norm.restrict Cg
      ((ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall fun x hx => by
        rw [norm_norm]; exact hTGbound x hx))
  have hSmeas : MeasurableSet {x | x ∈ closedBall ξ ρ ∧ 0 < h x} := by
    have : {x | x ∈ closedBall ξ ρ ∧ 0 < h x} = closedBall ξ ρ ∩ (U ∩ h ⁻¹' Ioi 0) := by
      ext x; constructor
      · rintro ⟨hx1, hx2⟩; exact ⟨hx1, hBU hx1, hx2⟩
      · rintro ⟨hx1, -, hx2⟩; exact ⟨hx1, hx2⟩
    rw [this]
    exact measurableSet_closedBall.inter
      (hh.continuousOn.isOpen_inter_preimage hU isOpen_Ioi).measurableSet
  have main : ∀ ε : ℝ, 0 < ε → ∫ x in A, h x ∂μ ≤
      c * ρ * ∫ x in B, ‖(Pv x).starProjection (gradient h x)‖ ∂μ + ε * μ.real A := by
    intro ε hε
    obtain ⟨ψ, hψC, hψ01, hψ0, hψ1, hψ'0, ⟨M, hM⟩, hψint⟩ :=
      smooth_step_truncation_exists ε hε
    set h' : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ := U.piecewise h 0 with hh'
    have hh'meas : Measurable h' :=
      hh.continuousOn.measurable_piecewise continuousOn_const hU.measurableSet
    have hh'eq : ∀ x ∈ U, h' x = h x := fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
    set G0 : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ≥0∞ := fun x => ENNReal.ofReal ‖(Pv x).starProjection (gradient h x)‖ with hG0
    have hG0meas : AEMeasurable G0 (μ.restrict B) :=
      (ENNReal.measurable_ofReal.comp_aemeasurable (hTGmeas_of h).norm.aemeasurable).restrict
    set G' := hG0meas.mk G0 with hG'
    have hG'meas : Measurable G' := hG0meas.measurable_mk
    have hG'eq : G0 =ᵐ[μ.restrict B] G' := hG0meas.ae_eq_mk
    set φ : ℝ → EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ≥0∞ := fun t x => ENNReal.ofReal (deriv ψ (h' x - t)) with hφ
    have hφmeas : Measurable (Function.uncurry φ) :=
      ENNReal.measurable_ofReal.comp ((measurable_deriv ψ).comp
        ((hh'meas.comp measurable_snd).sub measurable_fst))
    set k : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ≥0∞ := fun x ζ =>
      (closedBall x r₀).indicator (fun z => ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℝ)))) ζ with hk
    have hkmeas : Measurable (Function.uncurry k) := by
      have : Function.uncurry k = {p : EuclideanSpace ℝ (Fin (n + ℓ)) × EuclideanSpace ℝ (Fin (n + ℓ)) | dist p.2 p.1 ≤ r₀}.indicator
          (fun p => ENNReal.ofReal (‖p.2 - p.1‖ ^ (1 - (n : ℝ)))) := by
        ext ⟨x, ζ⟩
        simp only [Function.uncurry_apply_pair, hk, Set.indicator, mem_closedBall, Set.mem_ofPred_eq]
      rw [this]
      refine Measurable.indicator ?_ (measurableSet_le (by fun_prop) measurable_const)
      exact ENNReal.measurable_ofReal.comp ((measurable_snd.sub measurable_fst).norm.pow_const _)
    set κ : ℝ≥0∞ := ENNReal.ofReal (α ^ 2 * n * euclideanUnitBallVolume n / 4) with hκ
    set L : ℝ≥0∞ := ENNReal.ofReal (n * (2 * Γ) * ρ) with hL
    have hi : ∀ x ∈ B, ∫⁻ t in Ioi 0, φ t x ≤ 1 := fun x _ => hψint (h' x)
    have hii : ∀ x ∈ B, ∫⁻ ζ in A, k x ζ ∂μ ≤ L := by
      intro x hx
      calc ∫⁻ ζ in A, k x ζ ∂μ
          = ∫⁻ ζ in A ∩ closedBall x r₀, ENNReal.ofReal (‖ζ - x‖ ^ (1 - (n : ℝ))) ∂μ := by
            simp only [hk]
            rw [lintegral_indicator measurableSet_closedBall, Measure.restrict_restrict measurableSet_closedBall,
              Set.inter_comm]
        _ ≤ ∫⁻ ζ in closedBall x r₀, ENNReal.ofReal (‖ζ - x‖ ^ (1 - (n : ℝ))) ∂μ :=
            lintegral_mono_set Set.inter_subset_right
        _ ≤ ENNReal.ofReal (n * (2 * Γ) * r₀) := hkernel x hx r₀ hr₀pos hr₀ρ
        _ ≤ L := ENNReal.ofReal_le_ofReal (by gcongr)
    have hiii : ∀ t : ℝ, 0 < t → ∀ᵐ ζ ∂μ, ζ ∈ A → t + ε < h' ζ →
        κ ≤ ∫⁻ x in B, φ t x * G' x * k x ζ ∂μ := by
      intro t ht
      filter_upwards [Measure.support_mem_ae (μ := μ)] with ζ hζsupp hζA hζh
      have hζB : ζ ∈ B := hAB hζA
      have hζU : ζ ∈ U := hBU hζB
      rw [hh'eq ζ hζU] at hζh
      have hb0 : closedBall ζ r₀ ⊆ B := hball₀ ζ hζA
      have hb0U : closedBall ζ r₀ ⊆ U := hb0.trans hBU
      set g : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ := fun y => ψ (h y - t) with hg
      have hgC : ContDiffOn ℝ 1 g U := hψC.comp_contDiffOn (hh.sub contDiffOn_const)
      have hg0 : ∀ x ∈ U, 0 ≤ g x := fun x _ => (hψ01 _).1
      have hchain : ∀ x ∈ U, (Pv x).starProjection (gradient g x) =
          deriv ψ (h x - t) • (Pv x).starProjection (gradient h x) := by
        intro x hx
        have hdx : DifferentiableAt ℝ h x :=
          (hh.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
        have := tangentialGradient_comp_of_differentiableAt Pv (fun y => h y - t) ψ x
          (hdx.sub_const t) (hψC.differentiable one_ne_zero _)
        rw [this]
        congr 1
        simp only [gradient, fderiv_sub_const]
      have hnormchain : ∀ x ∈ U, ‖(Pv x).starProjection (gradient g x)‖ =
          deriv ψ (h x - t) * ‖(Pv x).starProjection (gradient h x)‖ := by
        intro x hx
        rw [hchain x hx, norm_smul, Real.norm_of_nonneg (hψ'0 _)]
      have hkerfin := hkernel ζ hζB r₀ hr₀pos hr₀ρ
      have hkermeas : AEStronglyMeasurable (fun x => ‖x - ζ‖ ^ (1 - (n : ℝ))) (μ.restrict (closedBall ζ r₀)) :=
        ((measurable_id.sub measurable_const).norm.pow_const _).aestronglyMeasurable
      have hkerint : IntegrableOn (fun x => ‖x - ζ‖ ^ (1 - (n : ℝ))) (closedBall ζ r₀) μ := by
        refine (lintegral_ofReal_ne_top_iff_integrable hkermeas
          (Eventually.of_forall fun x => by positivity)).1 ?_
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkerfin
      have hgint : IntegrableOn (fun x => ‖(Pv x).starProjection (gradient g x)‖ * ‖x - ζ‖ ^ (1 - (n : ℝ)))
          (closedBall ζ r₀) μ := by
        refine Integrable.bdd_mul (c := M * Cg) hkerint (hTGmeas_of g).norm.restrict ?_
        refine (ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall fun x hx => ?_)
        rw [norm_norm, hnormchain x (hb0U hx)]
        have hM0 : 0 ≤ M := (hψ'0 0).trans (hM 0)
        exact mul_le_mul (hM _) (hTGbound x (hb0 hx)) (norm_nonneg _) hM0
      have hmv := density_point_mean_value_estimate V hPv U H Λ' g ζ r₀
        (Θ ζ) hn hU hH hΛ'0 hHΛ' hgC hg0 hr₀pos hb0U (hDens ζ hζU)
        (hΘ ζ ⟨hζsupp, hζU⟩) hgint
      have hgζ : g ζ = 1 := hψ1 _ (by linarith)
      rw [hgζ, mul_one] at hmv
      have hgcont : ContinuousOn g U := hgC.continuousOn
      have : IsFiniteMeasure (μ.restrict (closedBall ζ r₀)) := ⟨by
        rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall ζ r₀).measure_lt_top⟩
      have hgintB : IntegrableOn g (closedBall ζ r₀) μ := by
        refine Integrable.of_bound ((hgcont.mono hb0U).aestronglyMeasurable measurableSet_closedBall) 1
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (hψ01 _).1]; exact (hψ01 _).2
      set S := {x | x ∈ closedBall ξ ρ ∧ 0 < h x} with hS
      have hSfin : μ S ≠ ⊤ := ne_top_of_le_ne_top (isCompact_closedBall ξ ρ).measure_lt_top.ne
        (measure_mono fun x hx => hx.1)
      have hX : ∫ x in closedBall ζ r₀, g x ∂μ ≤ (1 - α) * euclideanUnitBallVolume n * ρ ^ n := by
        have hind : IntegrableOn (S.indicator (fun _ => (1 : ℝ))) (closedBall ζ r₀) μ :=
          (integrable_const (1 : ℝ)).indicator hSmeas
        calc ∫ x in closedBall ζ r₀, g x ∂μ
            ≤ ∫ x in closedBall ζ r₀, S.indicator (fun _ => (1 : ℝ)) x ∂μ := by
              refine setIntegral_mono_on hgintB hind measurableSet_closedBall fun x hx => ?_
              by_cases hxS : x ∈ S
              · rw [Set.indicator_of_mem hxS]; exact (hψ01 _).2
              · rw [Set.indicator_of_notMem hxS]
                have hxB : x ∈ closedBall ξ ρ := hb0 hx
                have : ¬ 0 < h x := fun hpos => hxS ⟨hxB, hpos⟩
                exact (hψ0 _ (by linarith [not_lt.1 this])).le
          _ = μ.real (closedBall ζ r₀ ∩ S) := by
              rw [setIntegral_indicator hSmeas, setIntegral_const, smul_eq_mul, mul_one]
          _ ≤ μ.real S := measureReal_mono Set.inter_subset_right hSfin
          _ ≤ (1 - α) * euclideanUnitBallVolume n * ρ ^ n := hmeas
      set I := ∫ x in closedBall ζ r₀, ‖(Pv x).starProjection (gradient g x)‖ * ‖x - ζ‖ ^ (1 - (n : ℝ)) ∂μ with hI
      have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_closedBall fun x _ => by positivity
      have hX0 : 0 ≤ ∫ x in closedBall ζ r₀, g x ∂μ :=
        setIntegral_nonneg measurableSet_closedBall fun x hx => hg0 x (hb0U hx)
      have hE : Real.exp (Λ' * r₀) ≤ 1 + α :=
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hr₀ρ hΛ'0)).trans hexp'
      have hr₀n : r₀ ^ n = (1 - β) ^ n * ρ ^ n := by rw [hr₀, mul_pow]
      have h1β : (0 : ℝ) < (1 - β) ^ n := pow_pos (by linarith) n
      have hρn : (0 : ℝ) < ρ ^ n := pow_pos hρ n
      have hXr : (∫ x in closedBall ζ r₀, g x ∂μ) / r₀ ^ n ≤ (1 - α) * euclideanUnitBallVolume n * ((1 - β) ^ n)⁻¹ := by
        rw [div_le_iff₀ (by rw [hr₀n]; positivity), hr₀n]
        calc ∫ x in closedBall ζ r₀, g x ∂μ ≤ (1 - α) * euclideanUnitBallVolume n * ρ ^ n := hX
          _ = (1 - α) * euclideanUnitBallVolume n * ((1 - β) ^ n)⁻¹ * ((1 - β) ^ n * ρ ^ n) := by
            field_simp
      have hIn : 0 ≤ (n : ℝ)⁻¹ * I := by positivity
      have hbr0 : 0 ≤ (∫ x in closedBall ζ r₀, g x ∂μ) / r₀ ^ n + (n : ℝ)⁻¹ * I := by positivity
      have hstep : euclideanUnitBallVolume n ≤ (1 + α) * ((1 - α) * euclideanUnitBallVolume n * ((1 - β) ^ n)⁻¹ + (n : ℝ)⁻¹ * I) :=
        calc euclideanUnitBallVolume n ≤ Real.exp (Λ' * r₀) * ((∫ x in closedBall ζ r₀, g x ∂μ) / r₀ ^ n + (n : ℝ)⁻¹ * I) := hmv
          _ ≤ (1 + α) * ((∫ x in closedBall ζ r₀, g x ∂μ) / r₀ ^ n + (n : ℝ)⁻¹ * I) :=
            mul_le_mul_of_nonneg_right hE hbr0
          _ ≤ (1 + α) * ((1 - α) * euclideanUnitBallVolume n * ((1 - β) ^ n)⁻¹ + (n : ℝ)⁻¹ * I) := by
            gcongr
      have hkeyω : (1 + α) * ((1 - α) * euclideanUnitBallVolume n * ((1 - β) ^ n)⁻¹) ≤ (1 - α ^ 2 / 2) * euclideanUnitBallVolume n := by
        have : (1 + α) * ((1 - α) * euclideanUnitBallVolume n * ((1 - β) ^ n)⁻¹) =
            ((1 - α ^ 2) * ((1 - β) ^ n)⁻¹) * euclideanUnitBallVolume n := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hβkey hω.le
      have hIbound : α ^ 2 * n * euclideanUnitBallVolume n / 4 ≤ I := by
        have h2 : α ^ 2 / 2 * euclideanUnitBallVolume n ≤ (1 + α) * ((n : ℝ)⁻¹ * I) := by
          rw [mul_add] at hstep
          linarith
        have h3 : (1 + α) * ((n : ℝ)⁻¹ * I) ≤ 2 * ((n : ℝ)⁻¹ * I) :=
          mul_le_mul_of_nonneg_right (by linarith) hIn
        have h4 : α ^ 2 / 2 * euclideanUnitBallVolume n ≤ 2 * ((n : ℝ)⁻¹ * I) := h2.trans h3
        have h5 : α ^ 2 / 2 * euclideanUnitBallVolume n * n ≤ 2 * I := by
          have := mul_le_mul_of_nonneg_right h4 hn'.le
          calc α ^ 2 / 2 * euclideanUnitBallVolume n * n ≤ 2 * ((n : ℝ)⁻¹ * I) * n := this
            _ = 2 * I := by field_simp
        linarith
      have hconv : ∫⁻ x in B, φ t x * G' x * k x ζ ∂μ = ENNReal.ofReal I := by
        calc ∫⁻ x in B, φ t x * G' x * k x ζ ∂μ = ∫⁻ x in B, φ t x * G0 x * k x ζ ∂μ := by
              refine lintegral_congr_ae ?_
              filter_upwards [hG'eq] with x hx
              rw [hx]
          _ = ∫⁻ x in B, (closedBall ζ r₀).indicator
                (fun x => ENNReal.ofReal (‖(Pv x).starProjection (gradient g x)‖ * ‖x - ζ‖ ^ (1 - (n : ℝ)))) x ∂μ := by
              refine setLIntegral_congr_fun measurableSet_closedBall fun x hxB => ?_
              by_cases hx : x ∈ closedBall ζ r₀
              · have hζx : ζ ∈ closedBall x r₀ := mem_closedBall_comm.1 hx
                have hxU : x ∈ U := hb0U hx
                rw [Set.indicator_of_mem hx]
                simp only [hk, hφ, hG0, Set.indicator_of_mem hζx, hh'eq x hxU, norm_sub_rev ζ x,
                  hnormchain x hxU]
                rw [← ENNReal.ofReal_mul (hψ'0 _), ← ENNReal.ofReal_mul (mul_nonneg (hψ'0 _) (norm_nonneg _))]
              · have hζx : ζ ∉ closedBall x r₀ := fun h' => hx (mem_closedBall_comm.1 h')
                rw [Set.indicator_of_notMem hx]
                simp only [hk, Set.indicator_of_notMem hζx, mul_zero]
          _ = ∫⁻ x in closedBall ζ r₀, ENNReal.ofReal (‖(Pv x).starProjection (gradient g x)‖ * ‖x - ζ‖ ^ (1 - (n : ℝ))) ∂μ := by
              rw [lintegral_indicator measurableSet_closedBall, Measure.restrict_restrict measurableSet_closedBall,
                Set.inter_eq_left.2 hb0]
          _ = ENNReal.ofReal I := by
              rw [hI, ofReal_integral_eq_lintegral_ofReal hgint
                (Eventually.of_forall fun x => by positivity)]
      rw [hconv]
      exact ENNReal.ofReal_le_ofReal hIbound
    have hK4 := layer_cake_tonelli_truncation_bound μ A B h' φ G' k κ L ε
      measurableSet_closedBall measurableSet_closedBall hh'meas hφmeas hG'meas hkmeas hi hii hiii
    have hAU : A ⊆ U := hAB.trans hBU
    have hhintA : IntegrableOn h A μ :=
      (hh.continuousOn.mono hAU).integrableOn_compact (isCompact_closedBall ξ (β * ρ))
    have hposint : IntegrableOn (fun x => max (h x - ε) 0) A μ :=
      (hhintA.sub (integrableOn_const (isCompact_closedBall ξ (β * ρ)).measure_lt_top.ne)).pos_part
    have hYeq : ∫⁻ x in B, G' x ∂μ = ENNReal.ofReal (∫ x in B, ‖(Pv x).starProjection (gradient h x)‖ ∂μ) := by
      rw [lintegral_congr_ae hG'eq.symm, ofReal_integral_eq_lintegral_ofReal hTGint
        (Eventually.of_forall fun x => norm_nonneg _)]
    have hXeq : ∫⁻ ζ in A, ENNReal.ofReal (h' ζ - ε) ∂μ = ENNReal.ofReal (∫ x in A, max (h x - ε) 0 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hposint (Eventually.of_forall fun x => le_max_right _ _)]
      refine setLIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
      rw [hh'eq x (hAU hx)]
      rcases le_total 0 (h x - ε) with hpos | hneg
      · rw [max_eq_left hpos]
      · rw [max_eq_right hneg, ENNReal.ofReal_of_nonpos hneg, ENNReal.ofReal_zero]
    rw [hXeq, hYeq, hκ, hL, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at hK4
    have hK4' := (ENNReal.ofReal_le_ofReal_iff (by
      have := setIntegral_nonneg (μ := μ) measurableSet_closedBall
        (fun x (_ : x ∈ B) => norm_nonneg ((Pv x).starProjection (gradient h x)))
      positivity)).1 hK4
    set X := ∫ x in A, max (h x - ε) 0 ∂μ with hXdef
    set Y := ∫ x in B, ‖(Pv x).starProjection (gradient h x)‖ ∂μ with hYdef
    have hκpos : 0 < α ^ 2 * n * euclideanUnitBallVolume n / 4 := by positivity
    have hXY : X ≤ c * ρ * Y := by
      have : X = (α ^ 2 * n * euclideanUnitBallVolume n / 4 * X) / (α ^ 2 * n * euclideanUnitBallVolume n / 4) := by
        field_simp
      rw [this, div_le_iff₀ hκpos]
      calc α ^ 2 * n * euclideanUnitBallVolume n / 4 * X ≤ n * (2 * Γ) * ρ * Y := hK4'
        _ = c * ρ * Y * (α ^ 2 * n * euclideanUnitBallVolume n / 4) := by
          rw [hc]; field_simp; ring
    have hAle : ∫ x in A, h x ∂μ ≤ X + ε * μ.real A := by
      have h1 : ∫ x in A, h x ∂μ ≤ ∫ x in A, (max (h x - ε) 0 + ε) ∂μ :=
        setIntegral_mono_on hhintA (hposint.add (integrableOn_const
          (isCompact_closedBall ξ (β * ρ)).measure_lt_top.ne)) measurableSet_closedBall
          fun x _ => by linarith [le_max_left (h x - ε) 0]
      rw [integral_add hposint (integrableOn_const (isCompact_closedBall ξ (β * ρ)).measure_lt_top.ne),
        setIntegral_const, smul_eq_mul, mul_comm (μ.real A)] at h1
      exact h1
    linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  have hA0 : 0 ≤ μ.real A := measureReal_nonneg
  have := main (ε / (μ.real A + 1)) (by positivity)
  calc ∫ x in A, h x ∂μ ≤ c * ρ * ∫ x in B, ‖(Pv x).starProjection (gradient h x)‖ ∂μ +
        ε / (μ.real A + 1) * μ.real A := this
    _ ≤ c * ρ * ∫ x in B, ‖(Pv x).starProjection (gradient h x)‖ ∂μ + ε := by
      have : ε / (μ.real A + 1) * μ.real A ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (by linarith) hε.le
      linarith

end Varifold

end

end DifferentialGeometry.Analysis.GeometricMeasure
