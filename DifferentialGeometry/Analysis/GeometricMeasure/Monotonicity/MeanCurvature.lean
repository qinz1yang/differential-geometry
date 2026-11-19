/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Monotonicity.Weighted
public import DifferentialGeometry.Geometry.Comparison.Volume.Model
public import DifferentialGeometry.Analysis.GeometricMeasure.Density.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

@[expose] public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal ContDiff

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem integral_primitive_radial_swap : ∀ (X : Type*) [MeasurableSpace X] (ν : Measure X) (S : Set X) (r g : X → ℝ) (F F' : ℝ → ℝ) (σ ρ : ℝ), SFinite ν → MeasurableSet S → Measurable r → (∀ x ∈ S, r x ∈ Ioc σ ρ) → IntegrableOn g S ν → IntegrableOn F' (Ioc σ ρ) → (∀ t ∈ Icc σ ρ, F t = F σ + ∫ τ in Ioc σ t, F' τ) → IntegrableOn (fun x ↦ g x * (F (r x) - F σ)) S ν ∧ IntegrableOn (fun t ↦ F' t * ∫ x in S ∩ {x | t < r x}, g x ∂ν) (Ioc σ ρ) ∧ ∫ t in Ioc σ ρ, F' t * ∫ x in S ∩ {x | t < r x}, g x ∂ν = ∫ x in S, g x * (F (r x) - F σ) ∂ν := by
  intro X _ ν S r g F F' σ ρ hν hS hr hrS hg hF' hF
  obtain ⟨Φ, hΦ_def⟩ : ∃ Φ : ℝ × X → ℝ,
      Φ = {z : ℝ × X | z.1 < r z.2}.indicator fun z ↦ F' z.1 * g z.2 := ⟨_, rfl⟩
  have hT : MeasurableSet {z : ℝ × X | z.1 < r z.2} :=
    measurableSet_lt measurable_fst (hr.comp measurable_snd)
  have hΦ : Integrable Φ ((volume.restrict (Ioc σ ρ)).prod (ν.restrict S)) := by
    rw [hΦ_def]
    exact (Integrable.mul_prod hF' hg).indicator hT
  have ht : ∀ t : ℝ,
      ∫ x, Φ (t, x) ∂ν.restrict S = F' t * ∫ x in S ∩ {x | t < r x}, g x ∂ν := by
    intro t
    have h : ∀ x, Φ (t, x) = F' t * {x | t < r x}.indicator g x := by
      intro x
      rw [hΦ_def]
      by_cases htx : t < r x
      · simp [htx]
      · simp [htx]
    simp_rw [h]
    rw [integral_const_mul, setIntegral_indicator (measurableSet_lt measurable_const hr)]
  have hx : ∀ x ∈ S,
      ∫ t, Φ (t, x) ∂volume.restrict (Ioc σ ρ) = g x * (F (r x) - F σ) := by
    intro x hxS
    obtain ⟨h1, h2⟩ := hrS x hxS
    have h : ∀ t, Φ (t, x) = (Iio (r x)).indicator F' t * g x := by
      intro t
      rw [hΦ_def]
      by_cases htx : t < r x
      · simp [htx]
      · simp [htx]
    simp_rw [h]
    have hset : Ioc σ ρ ∩ Iio (r x) = Ioo σ (r x) := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
      constructor
      · rintro ⟨⟨h3, -⟩, h4⟩
        exact ⟨h3, h4⟩
      · rintro ⟨h3, h4⟩
        exact ⟨⟨h3, (h4.trans_le h2).le⟩, h4⟩
    rw [integral_mul_const, setIntegral_indicator measurableSet_Iio, hset,
      ← integral_Ioc_eq_integral_Ioo, hF (r x) ⟨h1.le, h2⟩]
    ring
  refine ⟨?_, ?_, ?_⟩
  · refine hΦ.integral_prod_right.congr ?_
    filter_upwards [ae_restrict_mem hS] with x hxS
    exact hx x hxS
  · have h := hΦ.integral_prod_left
    simp only [ht] at h
    exact h
  · calc ∫ t in Ioc σ ρ, F' t * ∫ x in S ∩ {x | t < r x}, g x ∂ν
        = ∫ t in Ioc σ ρ, ∫ x in S, Φ (t, x) ∂ν := by simp only [ht]
      _ = ∫ x in S, (∫ t in Ioc σ ρ, Φ (t, x)) ∂ν :=
          integral_integral_swap (f := fun t x ↦ Φ (t, x)) hΦ
      _ = ∫ x in S, g x * (F (r x) - F σ) ∂ν := setIntegral_congr_fun hS hx

private theorem exp_neg_integral_eq_add_integral : ∀ (g : ℝ → ℝ) (R : ℝ), IntegrableOn g (Ioc 0 R) → IntegrableOn (fun τ ↦ -(g τ * Real.exp (-∫ s in Ioc 0 τ, g s))) (Ioc 0 R) ∧ ∀ σ t : ℝ, 0 ≤ σ → σ ≤ t → t ≤ R → Real.exp (-∫ s in Ioc 0 t, g s) = Real.exp (-∫ s in Ioc 0 σ, g s) + ∫ τ in Ioc σ t, -(g τ * Real.exp (-∫ s in Ioc 0 τ, g s)) := by
  intro g R hg
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ, Φ = fun τ ↦ ∫ s in Ioc 0 τ, g s := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun τ ↦ Real.exp (-Φ τ) := ⟨_, rfl⟩
  have hFτ : ∀ τ, Real.exp (-∫ s in Ioc 0 τ, g s) = F τ := fun τ ↦ by rw [hF, hΦ]
  simp only [hFτ]
  have hgIcc : IntegrableOn g (Icc 0 R) :=
    (integrableOn_Icc_iff_integrableOn_Ioc (f := g) (a := 0) (b := R) (μ := volume)).2 hg
  have hΦc : ContinuousOn Φ (Icc 0 R) := by
    rw [hΦ]
    exact intervalIntegral.continuousOn_primitive hgIcc
  have hFc : ContinuousOn F (Icc 0 R) := by
    rw [hF]
    exact Real.continuous_exp.comp_continuousOn hΦc.neg
  have hgF : IntegrableOn (fun τ ↦ g τ * F τ) (Icc 0 R) :=
    hgIcc.mul_continuousOn hFc isCompact_Icc
  refine ⟨(hgF.mono_set Ioc_subset_Icc_self).fun_neg, ?_⟩
  intro σ t hσ hσt htR
  have hag : IntegrableOn (fun τ ↦ |g τ|) (Icc 0 R) := Integrable.abs hgIcc
  have hII : ∀ f : ℝ → ℝ, IntegrableOn f (Icc 0 R) → ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ R →
      IntervalIntegrable f volume u v := fun f hf u v hu huv hv ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le huv).2 (hf.mono_set (Icc_subset_Icc hu hv))
  have hΦi : ∀ x, 0 ≤ x → Φ x = ∫ s in (0)..x, g s := fun x hx ↦ by
    rw [hΦ, intervalIntegral.integral_of_le hx]
  have hconv : ∀ a : ℝ, |Real.exp (-a) - 1 + a| ≤ |a| * |1 - Real.exp (-a)| := by
    intro a
    have h1 := Real.add_one_le_exp (-a)
    have h2 := Real.add_one_le_exp a
    have h3 : Real.exp (-a) * Real.exp a = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-a)).le
    rw [abs_of_nonneg (show (0 : ℝ) ≤ Real.exp (-a) - 1 + a by linarith)]
    calc Real.exp (-a) - 1 + a ≤ a * (1 - Real.exp (-a)) := by nlinarith
      _ ≤ |a * (1 - Real.exp (-a))| := le_abs_self _
      _ = |a| * |1 - Real.exp (-a)| := abs_mul _ _
  have hstep : ∀ c : ℝ, 0 < c → ∀ x z : ℝ, σ ≤ x → x ≤ z → z ≤ t →
      (∀ τ ∈ Icc x z, |F τ - F x| ≤ c) →
      |F z - F x + ∫ τ in x..z, g τ * F τ| ≤ 2 * c * ∫ τ in x..z, |g τ| := by
    intro c hc x z hσx hxz hzt hFxz
    have hx0 : 0 ≤ x := hσ.trans hσx
    have hzR : z ≤ R := hzt.trans htR
    have hgxz := hII g hgIcc x z hx0 hxz hzR
    have hgFxz := hII _ hgF x z hx0 hxz hzR
    have hagxz := hII _ hag x z hx0 hxz hzR
    set a := ∫ τ in x..z, g τ with ha
    have hFz : F z = F x * Real.exp (-a) := by
      have h1 : Φ z = Φ x + a := by
        rw [hΦi z (hx0.trans hxz), hΦi x hx0, ha,
          intervalIntegral.integral_add_adjacent_intervals
            (hII g hgIcc 0 x le_rfl hx0 (hxz.trans hzR)) hgxz]
      simp only [hF]
      rw [h1, neg_add, Real.exp_add]
    have hsplit : ∫ τ in x..z, g τ * F τ = (∫ τ in x..z, g τ * (F τ - F x)) + F x * a := by
      have h : ∫ τ in x..z, g τ * (F τ - F x) = (∫ τ in x..z, g τ * F τ) - a * F x := by
        simp_rw [mul_sub]
        rw [intervalIntegral.integral_sub hgFxz (hgxz.mul_const _),
          intervalIntegral.integral_mul_const]
      rw [h]
      ring
    have hbound1 : |∫ τ in x..z, g τ * (F τ - F x)| ≤ c * ∫ τ in x..z, |g τ| := by
      rw [← intervalIntegral.integral_const_mul]
      change ‖∫ τ in x..z, g τ * (F τ - F x)‖ ≤ ∫ τ in x..z, c * |g τ|
      refine intervalIntegral.norm_integral_le_of_norm_le hxz
        (ae_of_all _ fun τ hτ ↦ ?_) (hagxz.const_mul c)
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hFxz τ (Ioc_subset_Icc_self hτ)) (abs_nonneg _)
    have hbound2 : |a| ≤ ∫ τ in x..z, |g τ| := by
      have h := intervalIntegral.norm_integral_le_integral_norm (f := g) (μ := volume) hxz
      simpa only [Real.norm_eq_abs] using h
    have hFx : 0 < F x := by
      rw [hF]
      exact Real.exp_pos _
    have hbound3 : |F z - F x + F x * a| ≤ |a| * c := by
      have hFzx : |F x - F z| ≤ c := by
        rw [abs_sub_comm]
        exact hFxz z ⟨hxz, le_rfl⟩
      calc |F z - F x + F x * a| = F x * |Real.exp (-a) - 1 + a| := by
            rw [hFz, show F x * Real.exp (-a) - F x + F x * a
                = F x * (Real.exp (-a) - 1 + a) by ring, abs_mul, abs_of_pos hFx]
        _ ≤ F x * (|a| * |1 - Real.exp (-a)|) := mul_le_mul_of_nonneg_left (hconv a) hFx.le
        _ = |a| * |F x - F z| := by
            rw [hFz, show F x - F x * Real.exp (-a) = F x * (1 - Real.exp (-a)) by ring, abs_mul,
              abs_of_pos hFx]
            ring
        _ ≤ |a| * c := mul_le_mul_of_nonneg_left hFzx (abs_nonneg _)
    calc |F z - F x + ∫ τ in x..z, g τ * F τ|
        = |(F z - F x + F x * a) + ∫ τ in x..z, g τ * (F τ - F x)| := by
          rw [hsplit]
          congr 1
          ring
      _ ≤ |F z - F x + F x * a| + |∫ τ in x..z, g τ * (F τ - F x)| := abs_add_le _ _
      _ ≤ |a| * c + c * ∫ τ in x..z, |g τ| := add_le_add hbound3 hbound1
      _ ≤ 2 * c * ∫ τ in x..z, |g τ| := by nlinarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ, D = fun x ↦ F x - F σ + ∫ τ in σ..x, g τ * F τ := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℝ → ℝ, J = fun x ↦ ∫ τ in σ..x, |g τ| := ⟨_, rfl⟩
  have hsub : Icc σ t ⊆ Icc 0 R := Icc_subset_Icc hσ htR
  have huIcc : uIcc σ t = Icc σ t := uIcc_of_le hσt
  have hDc : ContinuousOn D (Icc σ t) := by
    have h1 : IntegrableOn (fun τ ↦ g τ * F τ) (uIcc σ t) := by
      rw [huIcc]
      exact hgF.mono_set hsub
    have h := intervalIntegral.continuousOn_primitive_interval h1
    rw [huIcc] at h
    rw [hD]
    exact ((hFc.mono hsub).sub continuousOn_const).add h
  have hJc : ContinuousOn J (Icc σ t) := by
    have h1 : IntegrableOn (fun τ ↦ |g τ|) (uIcc σ t) := by
      rw [huIcc]
      exact hag.mono_set hsub
    have h := intervalIntegral.continuousOn_primitive_interval h1
    rw [huIcc] at h
    rw [hJ]
    exact h
  have hDσ : D σ = 0 := by
    rw [hD]
    simp
  have hJσ : J σ = 0 := by
    rw [hJ]
    simp
  have hmain : ∀ c : ℝ, 0 < c → |D t| ≤ 2 * c * J t := by
    intro c hc
    let s : Set ℝ := (fun x ↦ 2 * c * J x - |D x|) ⁻¹' Ici 0
    have hs : IsClosed (s ∩ Icc σ t) := by
      rw [inter_comm]
      exact ContinuousOn.preimage_isClosed_of_isClosed
        ((continuousOn_const.mul hJc).sub hDc.abs) isClosed_Icc isClosed_Ici
    have hmem : t ∈ s := by
      refine hs.mem_of_ge_of_forall_exists_gt ?_ hσt ?_
      · change 0 ≤ 2 * c * J σ - |D σ|
        rw [hDσ, hJσ]
        simp
      · rintro x ⟨hxs, hσx, hxt⟩
        have hxs' : |D x| ≤ 2 * c * J x := by
          have h : 0 ≤ 2 * c * J x - |D x| := hxs
          linarith
        have hx0 : 0 ≤ x := hσ.trans hσx
        obtain ⟨δ, hδ, hFδ⟩ :=
          Metric.continuousWithinAt_iff.1 (hFc x ⟨hx0, hxt.le.trans htR⟩) c hc
        obtain ⟨z, hz⟩ : ∃ z : ℝ, z = min t (x + δ / 2) := ⟨_, rfl⟩
        have hxz : x < z := by
          rw [hz]
          exact lt_min hxt (by linarith)
        have hzt : z ≤ t := by
          rw [hz]
          exact min_le_left _ _
        have hzδ : z ≤ x + δ / 2 := by
          rw [hz]
          exact min_le_right _ _
        refine ⟨z, ?_, hxz, hzt⟩
        have hloc := hstep c hc x z hσx hxz.le hzt (fun τ hτ ↦ by
          have hτR : τ ∈ Icc 0 R := ⟨hx0.trans hτ.1, hτ.2.trans (hzt.trans htR)⟩
          have hd : dist τ x < δ := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith [hτ.1])]
            linarith [hτ.2]
          have h := hFδ hτR hd
          rw [Real.dist_eq] at h
          exact h.le)
        have hDz : D z = D x + (F z - F x + ∫ τ in x..z, g τ * F τ) := by
          simp only [hD]
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hII _ hgF σ x hσ hσx (hxt.le.trans htR)) (hII _ hgF x z hx0 hxz.le (hzt.trans htR))]
          ring
        have hJz : J z = J x + ∫ τ in x..z, |g τ| := by
          simp only [hJ]
          rw [intervalIntegral.integral_add_adjacent_intervals
            (hII _ hag σ x hσ hσx (hxt.le.trans htR)) (hII _ hag x z hx0 hxz.le (hzt.trans htR))]
        change 0 ≤ 2 * c * J z - |D z|
        rw [hDz, hJz]
        have h := abs_add_le (D x) (F z - F x + ∫ τ in x..z, g τ * F τ)
        nlinarith
    have h : 0 ≤ 2 * c * J t - |D t| := hmem
    linarith
  have hJt : 0 ≤ J t := by
    rw [hJ]
    exact intervalIntegral.integral_nonneg hσt fun τ _ ↦ abs_nonneg _
  have hDt : D t = 0 := by
    by_contra hne
    have hpos : 0 < |D t| := abs_pos.2 hne
    have h4 : 0 < 4 * (J t + 1) := by linarith
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = |D t| / (4 * (J t + 1)) := ⟨_, rfl⟩
    have hc0 : 0 < c := by
      rw [hc]
      exact div_pos hpos h4
    have hcJ : c * (4 * (J t + 1)) = |D t| := by
      rw [hc]
      exact div_mul_cancel₀ _ h4.ne'
    have h := hmain c hc0
    nlinarith
  rw [← intervalIntegral.integral_of_le hσt, intervalIntegral.integral_neg]
  rw [hD] at hDt
  simp only at hDt
  linarith

private theorem exists_density_upperSemicontinuousOn_of_monotone (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] (U : Set E)
    (hU : ∀ ξ ∈ U, ∃ r : ℝ, 0 < r ∧ ∃ c : ℝ → ℝ, Tendsto c (𝓝[>] 0) (𝓝 0) ∧
      ∀ η ∈ ball ξ r, ∃ F Ec : ℝ → ℝ,
        (∀ ρ ∈ Ioo 0 r, F ρ ∈ Icc (Real.exp (-c ρ)) (Real.exp (c ρ)) ∧ |Ec ρ| ≤ c ρ) ∧
        MonotoneOn (fun ρ ↦ F ρ * (μ.real (closedBall η ρ) / ρ ^ n) + Ec ρ) (Ioo 0 r)) :
    ∃ Θ : E → ℝ, (∀ ξ ∈ U, Tendsto (fun ρ ↦ μ.real (closedBall ξ ρ) /
        (euclideanUnitBallVolume n * ρ ^ n)) (𝓝[>] 0) (𝓝 (Θ ξ))) ∧
      UpperSemicontinuousOn Θ U := by
  have hω : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  set Θ : E → ℝ := fun η ↦ limUnder (𝓝[>] (0 : ℝ))
    (fun ρ ↦ μ.real (closedBall η ρ) / (euclideanUnitBallVolume n * ρ ^ n)) with hΘ
  have key : ∀ (η : E) (r : ℝ) (c F Ec : ℝ → ℝ), 0 < r → Tendsto c (𝓝[>] 0) (𝓝 0) →
      (∀ ρ ∈ Ioo 0 r, F ρ ∈ Icc (Real.exp (-c ρ)) (Real.exp (c ρ)) ∧ |Ec ρ| ≤ c ρ) →
      MonotoneOn (fun ρ ↦ F ρ * (μ.real (closedBall η ρ) / ρ ^ n) + Ec ρ) (Ioo 0 r) →
      Tendsto (fun ρ ↦ μ.real (closedBall η ρ) / (euclideanUnitBallVolume n * ρ ^ n))
        (𝓝[>] 0) (𝓝 (Θ η)) ∧
      Tendsto (fun ρ ↦ μ.real (closedBall η ρ) / ρ ^ n) (𝓝[>] 0)
        (𝓝 (euclideanUnitBallVolume n * Θ η)) ∧
      ∀ ρ ∈ Ioo 0 r, euclideanUnitBallVolume n * Θ η ≤
        Real.exp (c ρ) * (μ.real (closedBall η ρ) / ρ ^ n) + c ρ := by
    intro η r c F Ec hr hc hFE hmono
    set a : ℝ → ℝ := fun ρ ↦ μ.real (closedBall η ρ) / ρ ^ n
    set Ψ : ℝ → ℝ := fun ρ ↦ F ρ * a ρ + Ec ρ
    have hΨm : MonotoneOn Ψ (Ioo 0 r) := hmono
    have ha0 : ∀ ρ, 0 < ρ → 0 ≤ a ρ := fun ρ hρ ↦
      div_nonneg measureReal_nonneg (pow_nonneg hρ.le n)
    have hIoo : Ioo 0 r ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hr
    have hΨc : ∀ ρ ∈ Ioo 0 r, -c ρ ≤ Ψ ρ := fun ρ hρ ↦ by
      have h1 : 0 ≤ F ρ * a ρ :=
        mul_nonneg ((Real.exp_pos _).le.trans (hFE ρ hρ).1.1) (ha0 ρ hρ.1)
      have h2 := neg_abs_le (Ec ρ)
      have h3 := (hFE ρ hρ).2
      change -c ρ ≤ F ρ * a ρ + Ec ρ
      linarith
    have hbdd : BddBelow (Ψ '' Ioo 0 r) := by
      refine ⟨-1, ?_⟩
      rintro _ ⟨ρ, hρ, rfl⟩
      obtain ⟨σ, hσc, hσ⟩ :=
        ((hc.eventually (Iic_mem_nhds zero_lt_one)).and (Ioo_mem_nhdsGT hρ.1)).exists
      have hσr : σ ∈ Ioo 0 r := ⟨hσ.1, hσ.2.trans hρ.2⟩
      calc (-1 : ℝ) ≤ -c σ := neg_le_neg hσc
        _ ≤ Ψ σ := hΨc σ hσr
        _ ≤ Ψ ρ := hΨm hσr hρ hσ.2.le
    have hΨlim := hΨm.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.2 hr) hbdd
    set L := sInf (Ψ '' Ioo 0 r)
    have hF1 : Tendsto F (𝓝[>] 0) (𝓝 1) := by
      have h1 : Tendsto (fun ρ ↦ Real.exp (-c ρ)) (𝓝[>] 0) (𝓝 1) := by
        simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp hc.neg
      have h2 : Tendsto (fun ρ ↦ Real.exp (c ρ)) (𝓝[>] 0) (𝓝 1) := by
        simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp hc
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
      · filter_upwards [hIoo] with ρ hρ using (hFE ρ hρ).1.1
      · filter_upwards [hIoo] with ρ hρ using (hFE ρ hρ).1.2
    have hE0 : Tendsto Ec (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hc
      filter_upwards [hIoo] with ρ hρ
      rw [Real.norm_eq_abs]
      exact (hFE ρ hρ).2
    have ha : Tendsto a (𝓝[>] 0) (𝓝 L) := by
      have h := (hΨlim.sub hE0).div hF1 one_ne_zero
      rw [sub_zero, div_one] at h
      refine h.congr' ?_
      filter_upwards [hIoo] with ρ hρ
      have hFpos : 0 < F ρ := (Real.exp_pos _).trans_le (hFE ρ hρ).1.1
      change (F ρ * a ρ + Ec ρ - Ec ρ) / F ρ = a ρ
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hFpos.ne']
    have hdens : Tendsto (fun ρ ↦ μ.real (closedBall η ρ) / (euclideanUnitBallVolume n * ρ ^ n))
        (𝓝[>] 0) (𝓝 (L / euclideanUnitBallVolume n)) := by
      refine (ha.div_const (euclideanUnitBallVolume n)).congr fun ρ ↦ ?_
      change μ.real (closedBall η ρ) / ρ ^ n / euclideanUnitBallVolume n =
        μ.real (closedBall η ρ) / (euclideanUnitBallVolume n * ρ ^ n)
      rw [div_mul_eq_div_div_swap]
    have hdeq : Θ η = L / euclideanUnitBallVolume n := hdens.limUnder_eq
    have hωd : euclideanUnitBallVolume n * Θ η = L := by rw [hdeq, mul_div_cancel₀ _ hω.ne']
    refine ⟨?_, ?_, ?_⟩
    · rw [hdeq]
      exact hdens
    · rw [hωd]
      exact ha
    · intro ρ hρ
      rw [hωd]
      have hLΨ : L ≤ Ψ ρ := by
        refine le_of_tendsto hΨlim ?_
        filter_upwards [Ioo_mem_nhdsGT hρ.1] with σ hσ
        exact hΨm ⟨hσ.1, hσ.2.trans hρ.2⟩ hρ hσ.2.le
      calc L ≤ Ψ ρ := hLΨ
        _ = F ρ * a ρ + Ec ρ := rfl
        _ ≤ Real.exp (c ρ) * a ρ + c ρ :=
          add_le_add (mul_le_mul_of_nonneg_right (hFE ρ hρ).1.2 (ha0 ρ hρ.1))
            ((le_abs_self _).trans (hFE ρ hρ).2)
  refine ⟨Θ, fun ξ hξ ↦ ?_, upperSemicontinuousOn_iff.2 fun ξ hξ ↦
    upperSemicontinuousWithinAt_iff.2 fun t ht ↦ ?_⟩
  · obtain ⟨r, hr, c, hc, hη⟩ := hU ξ hξ
    obtain ⟨F, Ec, hFE, hmono⟩ := hη ξ (mem_ball_self hr)
    exact (key ξ r c F Ec hr hc hFE hmono).1
  · obtain ⟨r, hr, c, hc, hη⟩ := hU ξ hξ
    obtain ⟨F, Ec, hFE, hmono⟩ := hη ξ (mem_ball_self hr)
    have ha := (key ξ r c F Ec hr hc hFE hmono).2.1
    have h1 : Tendsto (fun ρ ↦ Real.exp (c ρ) * (μ.real (closedBall ξ ρ) / ρ ^ n) + c ρ)
        (𝓝[>] 0) (𝓝 (euclideanUnitBallVolume n * Θ ξ)) := by
      simpa using (((Real.continuous_exp.tendsto 0).comp hc).mul ha).add hc
    obtain ⟨ρ, hρt, hρ⟩ := ((h1.eventually (gt_mem_nhds (mul_lt_mul_of_pos_left ht hω))).and
      (Ioo_mem_nhdsGT hr)).exists
    have h2 : Tendsto (fun δ ↦ μ.real (closedBall ξ (ρ + δ))) (𝓝[>] 0)
        (𝓝 (μ.real (closedBall ξ ρ))) := by
      have hinter : ⋂ δ > (0 : ℝ), closedBall ξ (ρ + δ) = closedBall ξ ρ := by
        ext x
        simp only [mem_iInter, mem_closedBall]
        exact ⟨fun h ↦ le_of_forall_pos_le_add h, fun hx δ hδ ↦ by linarith⟩
      have h := tendsto_measure_biInter_gt (μ := μ) (s := fun δ ↦ closedBall ξ (ρ + δ))
        (a := (0 : ℝ)) (fun _ _ ↦ measurableSet_closedBall.nullMeasurableSet)
        (fun _ _ _ hij ↦ closedBall_subset_closedBall (by linarith))
        ⟨1, one_pos, measure_closedBall_lt_top.ne⟩
      rw [hinter] at h
      exact (ENNReal.tendsto_toReal measure_closedBall_lt_top.ne).comp h
    have h3 : Tendsto (fun δ ↦ Real.exp (c ρ) * (μ.real (closedBall ξ (ρ + δ)) / ρ ^ n) +
        c ρ) (𝓝[>] 0) (𝓝 (Real.exp (c ρ) * (μ.real (closedBall ξ ρ) / ρ ^ n) + c ρ)) :=
      ((h2.div_const _).const_mul _).add_const _
    obtain ⟨δ, hδt, hδ⟩ := ((h3.eventually (gt_mem_nhds hρt)).and (Ioo_mem_nhdsGT hr)).exists
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds ξ hδ.1)] with η hηδ
    obtain ⟨F', Ec', hFE', hmono'⟩ := hη η (ball_subset_ball hδ.2.le hηδ)
    have hsub : closedBall η ρ ⊆ closedBall ξ (ρ + δ) :=
      closedBall_subset_closedBall' (by rw [mem_ball] at hηδ; linarith)
    have hlt : euclideanUnitBallVolume n * Θ η < euclideanUnitBallVolume n * t :=
      calc euclideanUnitBallVolume n * Θ η
          ≤ Real.exp (c ρ) * (μ.real (closedBall η ρ) / ρ ^ n) + c ρ :=
            (key η r c F' Ec' hr hc hFE' hmono').2.2 ρ hρ
        _ ≤ Real.exp (c ρ) * (μ.real (closedBall ξ (ρ + δ)) / ρ ^ n) + c ρ :=
            add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (measureReal_mono hsub measure_closedBall_lt_top.ne) (pow_nonneg hρ.1.le n))
              (Real.exp_pos _).le) le_rfl
        _ < euclideanUnitBallVolume n * t := hδt
    exact lt_of_mul_lt_mul_left hlt hω.le

private theorem realUnitBallVolume_nat_eq_ofReal (n : ℕ) :
    realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) =
      ENNReal.ofReal (euclideanUnitBallVolume n) := by
  have hpow : Real.pi ^ ((n : ℝ) / 2) = Real.sqrt Real.pi ^ n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    ring
  rw [realUnitBallVolume, hpow, euclideanUnitBallVolume]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem tendsto_ballMassQuotient_iff_hasDimensionalDensityAt (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] [ProperSpace E] (x : E) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun ρ ↦ μ.real (closedBall x ρ) / (euclideanUnitBallVolume n * ρ ^ n))
        (𝓝[>] 0) (𝓝 t) ↔
      HasDimensionalDensityAt μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x
        (ENNReal.ofReal t) := by
  have hω : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  have heq : (fun ρ ↦ dimensionalDensityQuotient μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n)
      univ x ρ) =ᶠ[𝓝[>] 0] fun ρ ↦ ENNReal.ofReal (μ.real (closedBall x ρ) /
        (euclideanUnitBallVolume n * ρ ^ n)) := by
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    have hfin : μ (closedBall x ρ) ≠ (⊤ : ℝ≥0∞) := measure_closedBall_lt_top.ne
    rw [dimensionalDensityQuotient, univ_inter, Measure.toOuterMeasure_apply,
      realUnitBallVolume_nat_eq_ofReal, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow hρ.le,
      ← ENNReal.ofReal_mul hω.le, ENNReal.ofReal_div_of_pos (mul_pos hω (pow_pos hρ n)),
      ofReal_measureReal hfin]
  rw [HasDimensionalDensityAt]
  constructor
  · intro h
    exact (ENNReal.tendsto_ofReal h).congr' heq.symm
  · intro h
    have h2 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp (h.congr' heq)
    rw [ENNReal.toReal_ofReal ht] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    exact ENNReal.toReal_ofReal
      (div_nonneg measureReal_nonneg (mul_pos hω (pow_pos hρ n)).le)

private theorem abs_radial_curvature_term_le_of_memLp : ∀ (n : ℕ) (μ : Measure (E)) (H : E → E) (p : ℝ) (ξ : E) (R τ : ℝ), 0 < n → IsFiniteMeasureOnCompacts μ → (n : ℝ) < p → MemLp H (ENNReal.ofReal p) (μ.restrict (closedBall ξ R)) → 0 < τ → τ ≤ R → |(∫ x in closedBall ξ τ, inner ℝ (x - ξ) (H x) ∂μ) / τ ^ (n + 1)| ≤ (R ^ (p - n) * ∫ x in closedBall ξ R, ‖H x‖ ^ p ∂μ) ^ (1 / p) / R * (τ / R) ^ (-(n : ℝ) / p) * (1 + μ.real (closedBall ξ τ) / τ ^ n) := by
  intro n μ H p ξ R τ hn hμ hp hH hτ hτR
  have hp1 : 1 < p := (show (1 : ℝ) ≤ n by exact_mod_cast hn).trans_lt hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hR : 0 < R := hτ.trans_le hτR
  have htn : 0 < τ ^ n := pow_pos hτ n
  have hpq := Real.HolderConjugate.conjExponent hp1
  set q := p.conjExponent
  have hq : 1 / q = 1 - 1 / p := by
    have := hpq.inv_add_inv_eq_one
    rw [one_div, one_div]
    linarith
  have hsub : closedBall ξ τ ⊆ closedBall ξ R := closedBall_subset_closedBall hτR
  have : IsFiniteMeasure (μ.restrict (closedBall ξ τ)) :=
    isFiniteMeasure_restrict.2 (isCompact_closedBall ξ τ).measure_lt_top.ne
  have hHτ : MemLp H (ENNReal.ofReal p) (μ.restrict (closedBall ξ τ)) :=
    hH.mono_measure (Measure.restrict_mono hsub le_rfl)
  set I := ∫ x in closedBall ξ R, ‖H x‖ ^ p ∂μ
  set m := μ.real (closedBall ξ τ)
  have hI : 0 ≤ I := setIntegral_nonneg measurableSet_closedBall fun x _ ↦ by positivity
  have hm : 0 ≤ m := measureReal_nonneg
  have h3 : |∫ x in closedBall ξ τ, inner ℝ (x - ξ) (H x) ∂μ| ≤
      τ * ∫ x in closedBall ξ τ, ‖H x‖ ∂μ := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le
      ((hHτ.integrable (ENNReal.one_le_ofReal.2 hp1.le)).norm.const_mul τ) ?_
    refine ae_restrict_of_forall_mem measurableSet_closedBall fun x hx ↦ ?_
    rw [mem_closedBall, dist_eq_norm] at hx
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have h4 : ∫ x in closedBall ξ τ, ‖H x‖ ∂μ ≤ I ^ (1 / p) * m ^ (1 / q) := by
    have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.restrict (closedBall ξ τ)) hpq
      (ae_of_all _ fun x ↦ norm_nonneg (H x)) (ae_of_all _ fun _ ↦ zero_le_one)
      hHτ.norm (memLp_const (1 : ℝ))
    simp only [mul_one, Real.one_rpow, integral_const, measureReal_restrict_apply_univ,
      smul_eq_mul] at hHolder
    refine hHolder.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hm _))
    refine Real.rpow_le_rpow
      (setIntegral_nonneg measurableSet_closedBall fun x _ ↦ by positivity) ?_ (by positivity)
    have hint := hH.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at hint
    exact setIntegral_mono_set hint (ae_of_all _ fun x ↦ by positivity) (ae_of_all _ hsub)
  have h5 : m ^ (1 / q) / τ ^ n ≤ τ ^ (-(n : ℝ) / p) * (1 + m / τ ^ n) := by
    have ha : 0 ≤ m / τ ^ n := div_nonneg hm htn.le
    have hs : 0 ≤ 1 / q := by rw [hq, sub_nonneg]; exact (div_le_one hp0).2 hp1.le
    have has : (m / τ ^ n) ^ (1 / q) ≤ 1 + m / τ ^ n := by
      rcases le_total (m / τ ^ n) 1 with h | h
      · linarith [Real.rpow_le_one ha h hs]
      · have := Real.rpow_le_rpow_of_exponent_le h
          (show 1 / q ≤ 1 by rw [hq]; linarith [one_div_pos.2 hp0])
        rw [Real.rpow_one] at this
        linarith
    have heq : m ^ (1 / q) / τ ^ n = (m / τ ^ n) ^ (1 / q) * τ ^ (-(n : ℝ) / p) := by
      have hτq : (τ ^ n) ^ (1 / q) = τ ^ n * τ ^ (-(n : ℝ) / p) := by
        rw [← Real.rpow_natCast_mul hτ.le, hq, ← Real.rpow_natCast τ n, ← Real.rpow_add hτ]
        congr 1
        ring
      have hτp : τ ^ (-(n : ℝ) / p) ≠ 0 := (Real.rpow_pos_of_pos hτ _).ne'
      rw [Real.div_rpow hm htn.le, hτq]
      field_simp
    rw [heq, mul_comm]
    exact mul_le_mul_of_nonneg_left has (Real.rpow_nonneg hτ.le _)
  have h6 : (R ^ (p - n) * I) ^ (1 / p) / R * (τ / R) ^ (-(n : ℝ) / p) =
      I ^ (1 / p) * τ ^ (-(n : ℝ) / p) := by
    have hRn : R ^ (-(n : ℝ) / p) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
    rw [Real.mul_rpow (Real.rpow_nonneg hR.le _) hI, ← Real.rpow_mul hR.le,
      show (p - n) * (1 / p) = 1 + -(n : ℝ) / p by field_simp; ring, Real.rpow_add hR,
      Real.rpow_one, Real.div_rpow hτ.le hR.le]
    field_simp
  rw [h6, abs_div, abs_of_pos (pow_pos hτ _), div_le_iff₀ (pow_pos hτ _)]
  calc |∫ x in closedBall ξ τ, inner ℝ (x - ξ) (H x) ∂μ|
      ≤ τ * (I ^ (1 / p) * m ^ (1 / q)) := h3.trans (mul_le_mul_of_nonneg_left h4 hτ.le)
    _ = I ^ (1 / p) * (m ^ (1 / q) / τ ^ n) * τ ^ (n + 1) := by
      rw [pow_succ]
      field_simp
    _ ≤ I ^ (1 / p) * (τ ^ (-(n : ℝ) / p) * (1 + m / τ ^ n)) * τ ^ (n + 1) := by
      gcongr
    _ = I ^ (1 / p) * τ ^ (-(n : ℝ) / p) * (1 + m / τ ^ n) * τ ^ (n + 1) := by ring

private theorem integral_annulus_primitive_swap : ∀ (μ : Measure (E)) (ξ : E) (w : E → ℝ) (F F' : ℝ → ℝ) (σ ρ : ℝ), IsFiniteMeasureOnCompacts μ → IntegrableOn w (closedBall ξ ρ \ closedBall ξ σ) μ → IntegrableOn F' (Ioc σ ρ) → (∀ t ∈ Icc σ ρ, F t = F σ + ∫ τ in Ioc σ t, F' τ) → IntegrableOn (fun x ↦ w x * (F ‖x - ξ‖ - F σ)) (closedBall ξ ρ \ closedBall ξ σ) μ ∧ IntegrableOn (fun t ↦ F' t * ∫ x in closedBall ξ ρ \ closedBall ξ t, w x ∂μ) (Ioc σ ρ) ∧ ∫ t in Ioc σ ρ, F' t * ∫ x in closedBall ξ ρ \ closedBall ξ t, w x ∂μ = ∫ x in closedBall ξ ρ \ closedBall ξ σ, w x * (F ‖x - ξ‖ - F σ) ∂μ := by
  intro μ ξ w F F' σ ρ hμ hw hF' hF
  have hμs : SFinite μ := inferInstance
  have hA : MeasurableSet (closedBall ξ ρ \ closedBall ξ σ) :=
    measurableSet_closedBall.diff measurableSet_closedBall
  have hr : Measurable fun x : E ↦ ‖x - ξ‖ :=
    (continuous_id.sub continuous_const).norm.measurable
  have hrA : ∀ x ∈ closedBall ξ ρ \ closedBall ξ σ, ‖x - ξ‖ ∈ Ioc σ ρ := by
    rintro x ⟨hxρ, hxσ⟩
    rw [mem_closedBall_iff_norm] at hxρ hxσ
    exact ⟨not_le.1 hxσ, hxρ⟩
  obtain ⟨ha, hb, hc⟩ := integral_primitive_radial_swap (E) μ
    (closedBall ξ ρ \ closedBall ξ σ) (fun x ↦ ‖x - ξ‖) w F F' σ ρ hμs hA hr hrA hw hF' hF
  have hAt : ∀ t ∈ Ioc σ ρ, (closedBall ξ ρ \ closedBall ξ σ) ∩ {x | t < ‖x - ξ‖} =
      closedBall ξ ρ \ closedBall ξ t := by
    intro t ht
    ext x
    simp only [mem_inter_iff, Set.mem_sdiff, mem_closedBall_iff_norm, mem_ofPred_eq, not_le]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, ht.1.trans h.2⟩, h.2⟩⟩
  have hEq : EqOn
      (fun t ↦ F' t * ∫ x in (closedBall ξ ρ \ closedBall ξ σ) ∩ {x | t < ‖x - ξ‖}, w x ∂μ)
      (fun t ↦ F' t * ∫ x in closedBall ξ ρ \ closedBall ξ t, w x ∂μ) (Ioc σ ρ) :=
    fun t ht ↦ by simp only [hAt t ht]
  exact ⟨ha, hb.congr_fun hEq measurableSet_Ioc,
    (setIntegral_congr_fun measurableSet_Ioc hEq).symm.trans hc⟩

private theorem integral_interval_primitive_swap : ∀ (e F F' : ℝ → ℝ) (σ ρ : ℝ), IntegrableOn e (Ioc σ ρ) → IntegrableOn F' (Ioc σ ρ) → (∀ t ∈ Icc σ ρ, F t = F σ + ∫ τ in Ioc σ t, F' τ) → IntegrableOn (fun s ↦ e s * (F s - F σ)) (Ioc σ ρ) ∧ IntegrableOn (fun t ↦ F' t * ∫ τ in Ioc t ρ, e τ) (Ioc σ ρ) ∧ ∫ t in Ioc σ ρ, F' t * ∫ τ in Ioc t ρ, e τ = ∫ s in Ioc σ ρ, e s * (F s - F σ) := by
  intro e F F' σ ρ he hF' hF
  obtain ⟨ha, hb, hc⟩ := integral_primitive_radial_swap ℝ volume (Ioc σ ρ) id e F F' σ ρ
    inferInstance measurableSet_Ioc measurable_id (fun _ hs ↦ hs) he hF' hF
  have hset : ∀ t ∈ Ioc σ ρ, Ioc σ ρ ∩ {s | t < id s} = Ioc t ρ := fun t ht ↦ by
    rw [show {s | t < id s} = Ioi t from rfl, Ioc_inter_Ioi, sup_eq_right.2 ht.1.le]
  have heq : EqOn (fun t ↦ F' t * ∫ s in Ioc σ ρ ∩ {s | t < id s}, e s)
      (fun t ↦ F' t * ∫ τ in Ioc t ρ, e τ) (Ioc σ ρ) := fun t ht ↦ by
    simp only [hset t ht]
  exact ⟨ha, hb.congr_fun heq measurableSet_Ioc,
    (setIntegral_congr_fun measurableSet_Ioc heq).symm.trans hc⟩

private theorem annulus_integration_by_parts : ∀ (μ : Measure (E)) (ξ : E) (w : E → ℝ) (a e F F' : ℝ → ℝ) (σ ρ : ℝ), IsFiniteMeasureOnCompacts μ → σ ≤ ρ → IntegrableOn w (closedBall ξ ρ \ closedBall ξ σ) μ → IntegrableOn e (Ioc σ ρ) → (∀ s t : ℝ, σ ≤ s → s ≤ t → t ≤ ρ → a t - a s = ∫ x in closedBall ξ t \ closedBall ξ s, w x ∂μ + ∫ τ in Ioc s t, e τ) → IntegrableOn F' (Ioc σ ρ) → (∀ t ∈ Icc σ ρ, F t = F σ + ∫ τ in Ioc σ t, F' τ) → IntegrableOn (fun x ↦ F ‖x - ξ‖ * w x) (closedBall ξ ρ \ closedBall ξ σ) μ ∧ F ρ * a ρ - F σ * a σ = ∫ x in closedBall ξ ρ \ closedBall ξ σ, F ‖x - ξ‖ * w x ∂μ + ∫ τ in Ioc σ ρ, (F τ * e τ + F' τ * a τ) := by
  intro μ ξ w a e F F' σ ρ hμ hσρ hw he ha hF' hF
  obtain ⟨hwF, hF'D, hD⟩ :=
    integral_annulus_primitive_swap μ ξ w F F' σ ρ hμ hw hF' hF
  obtain ⟨heF, hF'P, hP⟩ := integral_interval_primitive_swap e F F' σ ρ he hF' hF
  have haDP : ∀ t ∈ Ioc σ ρ, F' t * a ρ - F' t * (∫ x in closedBall ξ ρ \ closedBall ξ t, w x ∂μ) -
      F' t * (∫ τ in Ioc t ρ, e τ) = F' t * a t := fun t ht ↦ by
    linear_combination F' t * ha t ρ ht.1.le ht.2 le_rfl
  have hFw : IntegrableOn (fun x ↦ F ‖x - ξ‖ * w x) (closedBall ξ ρ \ closedBall ξ σ) μ := by
    have h : (fun x ↦ F ‖x - ξ‖ * w x) = fun x ↦ w x * (F ‖x - ξ‖ - F σ) + F σ * w x := by
      funext x
      ring
    rw [h]
    exact hwF.add (hw.const_mul (F σ))
  have hFe : IntegrableOn (fun τ ↦ F τ * e τ) (Ioc σ ρ) := by
    have h : (fun τ ↦ F τ * e τ) = fun τ ↦ e τ * (F τ - F σ) + F σ * e τ := by
      funext τ
      ring
    rw [h]
    exact heF.add (he.const_mul (F σ))
  have hF'aD : IntegrableOn
      (fun t ↦ F' t * a ρ - F' t * ∫ x in closedBall ξ ρ \ closedBall ξ t, w x ∂μ) (Ioc σ ρ) :=
    (hF'.mul_const (a ρ)).sub hF'D
  have hF'a : IntegrableOn (fun τ ↦ F' τ * a τ) (Ioc σ ρ) :=
    (hF'aD.sub hF'P).congr_fun haDP measurableSet_Ioc
  refine ⟨hFw, ?_⟩
  have h1 : ∫ x in closedBall ξ ρ \ closedBall ξ σ, F ‖x - ξ‖ * w x ∂μ =
      (∫ x in closedBall ξ ρ \ closedBall ξ σ, w x * (F ‖x - ξ‖ - F σ) ∂μ) +
        F σ * ∫ x in closedBall ξ ρ \ closedBall ξ σ, w x ∂μ := by
    rw [← integral_const_mul, ← integral_add hwF (hw.const_mul (F σ))]
    congr 1 with x
    ring
  have h2 : ∫ τ in Ioc σ ρ, F τ * e τ =
      (∫ s in Ioc σ ρ, e s * (F s - F σ)) + F σ * ∫ τ in Ioc σ ρ, e τ := by
    rw [← integral_const_mul, ← integral_add heF (he.const_mul (F σ))]
    congr 1 with τ
    ring
  have h3 : ∫ τ in Ioc σ ρ, F' τ * a τ =
      (∫ τ in Ioc σ ρ, F' τ) * a ρ -
        (∫ t in Ioc σ ρ, F' t * ∫ x in closedBall ξ ρ \ closedBall ξ t, w x ∂μ) -
          ∫ t in Ioc σ ρ, F' t * ∫ τ in Ioc t ρ, e τ := by
    rw [← setIntegral_congr_fun measurableSet_Ioc haDP, integral_sub hF'aD hF'P,
      integral_sub (hF'.mul_const (a ρ)) hF'D, integral_mul_const]
  rw [integral_add hFe hF'a]
  linear_combination -h1 - h2 - h3 + hD + hP + F σ * ha σ ρ le_rfl hσρ le_rfl +
    a ρ * hF ρ ⟨hσρ, le_rfl⟩

namespace Varifold

theorem RectifiableVarifold.monotonicity_identity
    (V : RectifiableVarifold (E := E) n) {M : Set E} {P : E → Grassmannian n E}
    (hP : V.HasAETangentPlane M P) {U : Set E} {H : E → E} {ξ : E} {σ ρ : ℝ}
    (hU : IsOpen U) (hH : V.toVarifold.hasGeneralizedMeanCurvatureIn U H)
    (hball : closedBall ξ ρ ⊆ U) (hσ : 0 < σ) (hσρ : σ ≤ ρ) :
    IntegrableOn (fun τ ↦ (∫ x in closedBall ξ τ, inner ℝ (x - ξ) (H x) ∂V.weight) /
      τ ^ (n + 1)) (Ioc σ ρ) ∧
    IntegrableOn (fun x ↦ ‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2 / ‖x - ξ‖ ^ n)
      (closedBall ξ ρ \ closedBall ξ σ) V.weight ∧
    V.weight.real (closedBall ξ ρ) / ρ ^ n - V.weight.real (closedBall ξ σ) / σ ^ n =
      ∫ x in closedBall ξ ρ \ closedBall ξ σ,
        ‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2 / ‖x - ξ‖ ^ n ∂V.weight +
      ∫ τ in Ioc σ ρ, (∫ x in closedBall ξ τ, inner ℝ (x - ξ) (H x) ∂V.weight) /
        τ ^ (n + 1) := by
  obtain ⟨h1, h2, h3⟩ := V.weighted_monotonicity_identity hP hU hH (h := fun _ ↦ (1 : ℝ))
    contDiffOn_const (fun x hx ↦ hball hx.2) hσ hσρ
  simp only [gradient_fun_const, map_zero, zero_add, one_smul, one_mul, setIntegral_const,
    smul_eq_mul, mul_one] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem RectifiableVarifold.abs_monotonicity_defect_le_log
    (V : RectifiableVarifold (E := E) n) {M : Set E} {P : E → Grassmannian n E}
    (hP : V.HasAETangentPlane M P) {U : Set E} {H : E → E} {ξ : E} {σ ρ δ : ℝ}
    (hU : IsOpen U) (hH : V.toVarifold.hasGeneralizedMeanCurvatureIn U H)
    (hρU : closedBall ξ ρ ⊆ U) (hσ : 0 < σ) (hσρ : σ < ρ)
    (hδ : ∀ τ ∈ Icc σ ρ, τ ^ (1 - (n : ℝ)) * ∫ x in closedBall ξ τ, ‖H x‖ ∂V.weight ≤ δ) :
    |V.weight.real (closedBall ξ ρ) / ρ ^ n - V.weight.real (closedBall ξ σ) / σ ^ n -
        ∫ x in closedBall ξ ρ \ closedBall ξ σ,
          ‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2 / ‖x - ξ‖ ^ n ∂V.weight| ≤
      δ * Real.log (ρ / σ) := by
  obtain ⟨-, -, hid⟩ := V.monotonicity_identity hP hU hH hρU hσ hσρ.le
  have key : V.weight.real (closedBall ξ ρ) / ρ ^ n - V.weight.real (closedBall ξ σ) / σ ^ n -
      ∫ x in closedBall ξ ρ \ closedBall ξ σ, (‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2) / ‖x - ξ‖ ^ n ∂V.weight =
      ∫ τ in Ioc σ ρ, (∫ x in closedBall ξ τ, inner ℝ (x - ξ) (H x) ∂V.weight) / τ ^ (n + 1) := by
    rw [hid]; ring
  rw [key]
  have hbound : ∀ τ ∈ Ioc σ ρ,
      ‖(∫ x in closedBall ξ τ, inner ℝ (x - ξ) (H x) ∂V.weight) / τ ^ (n + 1)‖ ≤ δ * τ⁻¹ := by
    intro τ hτ
    have hτpos : 0 < τ := hσ.trans hτ.1
    have hsub : closedBall ξ τ ⊆ U := (closedBall_subset_closedBall hτ.2).trans hρU
    have hHint : IntegrableOn H (closedBall ξ τ) V.weight :=
      hH.1.integrableOn_compact_subset hsub (isCompact_closedBall ξ τ)
    have h1 : ‖∫ x in closedBall ξ τ, inner ℝ (x - ξ) (H x) ∂V.weight‖ ≤
        τ * ∫ x in closedBall ξ τ, ‖H x‖ ∂V.weight := by
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le (hHint.norm.const_mul τ) ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
      calc ‖inner ℝ (x - ξ) (H x)‖ ≤ ‖x - ξ‖ * ‖H x‖ := norm_inner_le_norm _ _
        _ ≤ τ * ‖H x‖ := by
          gcongr
          exact mem_closedBall_iff_norm.1 hx
    have h2 := hδ τ ⟨hτ.1.le, hτ.2⟩
    rw [Real.rpow_sub hτpos, Real.rpow_one, Real.rpow_natCast] at h2
    have hτn : 0 < τ ^ n := pow_pos hτpos n
    rw [norm_div, norm_pow, Real.norm_of_nonneg hτpos.le]
    calc ‖∫ x in closedBall ξ τ, inner ℝ (x - ξ) (H x) ∂V.weight‖ / τ ^ (n + 1)
        ≤ (τ * ∫ x in closedBall ξ τ, ‖H x‖ ∂V.weight) / τ ^ (n + 1) := by gcongr
      _ = (τ / τ ^ n * ∫ x in closedBall ξ τ, ‖H x‖ ∂V.weight) * τ⁻¹ := by
          rw [pow_succ]; field_simp
      _ ≤ δ * τ⁻¹ := by gcongr
  have hint : IntegrableOn (fun τ : ℝ ↦ δ * τ⁻¹) (Ioc σ ρ) := by
    have hc : ContinuousOn (fun τ : ℝ ↦ δ * τ⁻¹) (Icc σ ρ) :=
      continuousOn_const.mul (continuousOn_inv₀.mono fun x hx ↦ (hσ.trans_le hx.1).ne')
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  calc |∫ τ in Ioc σ ρ, (∫ x in closedBall ξ τ, inner ℝ (x - ξ) (H x) ∂V.weight) / τ ^ (n + 1)|
      = ‖∫ τ in Ioc σ ρ, (∫ x in closedBall ξ τ, inner ℝ (x - ξ) (H x) ∂V.weight) / τ ^ (n + 1)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ τ in Ioc σ ρ, δ * τ⁻¹ :=
        norm_integral_le_of_norm_le hint (ae_restrict_of_forall_mem measurableSet_Ioc hbound)
    _ = δ * Real.log (ρ / σ) := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hσρ.le,
          integral_inv_of_pos hσ (hσ.trans hσρ)]

theorem RectifiableVarifold.bounded_curvature_monotonicity
    (V : RectifiableVarifold (E := E) n) {M : Set E} {P : E → Grassmannian n E}
    (hP : V.HasAETangentPlane M P) {U : Set E} {H : E → E} {Λ : ℝ}
    (hU : IsOpen U) (hHU : V.toVarifold.hasGeneralizedMeanCurvatureIn U H) (hΛ : 0 ≤ Λ)
    (hHb : ∀ᵐ x ∂V.weight, x ∈ U → ‖H x‖ ≤ Λ) {ξ : E} {R : ℝ} (hball : closedBall ξ R ⊆ U) :
    ∃ (F : ℝ → ℝ) (G : ℝ → ℝ → ℝ),
      (∀ ρ ∈ Ioo 0 R, F ρ ∈ Icc (Real.exp (-(Λ * ρ))) (Real.exp (Λ * ρ))) ∧
      ∀ σ ρ : ℝ, 0 < σ → σ ≤ ρ → ρ < R →
        G σ ρ ∈ Icc (Real.exp (-(Λ * R))) (Real.exp (Λ * R)) ∧
        F ρ * (V.weight.real (closedBall ξ ρ) / ρ ^ n) -
            F σ * (V.weight.real (closedBall ξ σ) / σ ^ n) =
          G σ ρ * ∫ x in closedBall ξ ρ \ closedBall ξ σ,
            ‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2 / ‖x - ξ‖ ^ n ∂V.weight := by
  have hfin : IsFiniteMeasureOnCompacts V.weight := inferInstance
  have hw0 : ∀ ξ x : E,
      0 ≤ ‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2 / ‖x - ξ‖ ^ n := by
    intro ξ x
    positivity
  rcases le_or_gt R 0 with hR | hR
  · refine ⟨fun _ ↦ 1, fun _ _ ↦ 1, ?_, ?_⟩
    · intro ρ hρ
      exact absurd (hρ.1.trans hρ.2) (not_lt.2 hR)
    · intro σ ρ hσ hσρ hρR
      exact absurd ((hσ.trans_le hσρ).trans hρR) (not_lt.2 hR)
  set a : ℝ → ℝ := fun τ ↦ V.weight.real (closedBall ξ τ) / τ ^ n with ha
  set e : ℝ → ℝ := fun τ ↦
    (∫ x in closedBall ξ τ, inner ℝ (x - ξ) (H x) ∂V.weight) / τ ^ (n + 1) with he
  set w : E → ℝ := fun x ↦ (‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2) / ‖x - ξ‖ ^ n with hw
  have hUIξ : ∀ s t : ℝ, 0 < s → s ≤ t → t ≤ R →
      IntegrableOn e (Ioc s t) ∧ IntegrableOn w (closedBall ξ t \ closedBall ξ s) V.weight ∧
      a t - a s = (∫ x in closedBall ξ t \ closedBall ξ s, w x ∂V.weight) +
        ∫ τ in Ioc s t, e τ := by
    intro s t hs hst htR
    exact V.monotonicity_identity (ξ := ξ) (σ := s) (ρ := t) hP hU hHU ((closedBall_subset_closedBall htR).trans hball) hs hst
  have ha0 : ∀ τ, 0 < τ → 0 ≤ a τ := fun τ hτ ↦
    div_nonneg measureReal_nonneg (pow_nonneg hτ.le _)
  have hA1 : ∀ τ ∈ Ioc 0 R, |e τ| ≤ Λ * a τ := by
    intro τ hτ
    have hτpos : 0 < τ := hτ.1
    have hsub : closedBall ξ τ ⊆ U := (closedBall_subset_closedBall hτ.2).trans hball
    have hbound : ‖∫ x in closedBall ξ τ, inner ℝ (x - ξ) (H x) ∂V.weight‖ ≤
        (τ * Λ) * V.weight.real (closedBall ξ τ) := by
      apply norm_setIntegral_le_of_norm_le_const_ae' measure_closedBall_lt_top
      filter_upwards [hHb] with x hx hxB
      have h1 : ‖x - ξ‖ ≤ τ := by rw [← dist_eq_norm]; exact mem_closedBall.1 hxB
      calc ‖inner ℝ (x - ξ) (H x)‖ ≤ ‖x - ξ‖ * ‖H x‖ := norm_inner_le_norm _ _
        _ ≤ τ * Λ := mul_le_mul h1 (hx (hsub hxB)) (norm_nonneg _) hτpos.le
    rw [Real.norm_eq_abs] at hbound
    simp only [he, ha]
    rw [abs_div, abs_of_pos (pow_pos hτpos _), div_le_iff₀ (pow_pos hτpos _)]
    calc _ ≤ τ * Λ * V.weight.real (closedBall ξ τ) := hbound
      _ = Λ * (V.weight.real (closedBall ξ τ) / τ ^ n) * τ ^ (n + 1) := by
        rw [pow_succ]; field_simp
  set Ec : ℝ → ℝ := fun τ ↦ e τ / a τ with hE
  have hA2 : ∀ τ ∈ Ioc 0 R, |Ec τ| ≤ Λ ∧ Ec τ * a τ = e τ := by
    intro τ hτ
    have h1 := hA1 τ hτ
    rcases (ha0 τ hτ.1).lt_or_eq with hpos | hzero
    · refine ⟨?_, div_mul_cancel₀ _ hpos.ne'⟩
      simp only [hE]
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      exact h1
    · simp only [hE]
      rw [← hzero] at h1 ⊢
      rw [mul_zero] at h1
      rw [div_zero, abs_zero, zero_mul]
      exact ⟨hΛ, (abs_nonpos_iff.1 h1).symm⟩
  have hmono : Monotone (fun τ ↦ V.weight.real (closedBall ξ τ)) := fun s t hst ↦
    measureReal_mono (closedBall_subset_closedBall hst) measure_closedBall_lt_top.ne
  have ha_meas : Measurable a := hmono.measurable.div (continuous_pow n).measurable
  have he_aesm : AEStronglyMeasurable e (volume.restrict (Ioc 0 R)) := by
    have hUn : (⋃ k : ℕ, Ioc (R / (k + 1)) R) = Ioc 0 R := by
      ext τ
      simp only [mem_iUnion, mem_Ioc]
      constructor
      · rintro ⟨k, hk1, hk2⟩
        exact ⟨lt_trans (div_pos hR (by positivity)) hk1, hk2⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨k, hk⟩ := exists_nat_gt (R / τ)
        refine ⟨k, ?_, h2⟩
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ h1] at hk
        nlinarith
    rw [← hUn, aestronglyMeasurable_iUnion_iff]
    intro k
    have hk : (0 : ℝ) < k + 1 := by positivity
    have hle : R / (k + 1) ≤ R := (div_le_iff₀ hk).2 (by nlinarith [k.cast_nonneg (α := ℝ)])
    exact (hUIξ _ _ (div_pos hR hk) hle le_rfl).1.aestronglyMeasurable
  have hE_int : IntegrableOn Ec (Ioc 0 R) := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top (he_aesm.div₀ ha_meas.aestronglyMeasurable)
      Λ ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun τ hτ ↦ by
      rw [Real.norm_eq_abs]; exact (hA2 τ hτ).1)
  set F : ℝ → ℝ := fun τ ↦ Real.exp (-∫ s in Ioc 0 τ, Ec s) with hF
  have hFTC := exp_neg_integral_eq_add_integral Ec R hE_int
  have hFbound : ∀ ρ ∈ Ioc 0 R, F ρ ∈ Icc (Real.exp (-(Λ * ρ))) (Real.exp (Λ * ρ)) := by
    intro ρ hρ
    have hI : |∫ s in Ioc 0 ρ, Ec s| ≤ Λ * ρ := by
      have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 ρ) (f := Ec) (C := Λ)
        measure_Ioc_lt_top (fun τ hτ ↦ by
          rw [Real.norm_eq_abs]; exact (hA2 τ ⟨hτ.1, hτ.2.trans hρ.2⟩).1)
      rwa [Real.norm_eq_abs, Real.volume_real_Ioc_of_le hρ.1.le, sub_zero] at this
    exact ⟨Real.exp_le_exp.2 (by linarith [le_abs_self (∫ s in Ioc 0 ρ, Ec s)]),
      Real.exp_le_exp.2 (by linarith [neg_le_abs (∫ s in Ioc 0 ρ, Ec s)])⟩
  set D : ℝ → ℝ → ℝ := fun s t ↦ ∫ x in closedBall ξ t \ closedBall ξ s, w x ∂V.weight with hD
  set I : ℝ → ℝ → ℝ := fun s t ↦
    ∫ x in closedBall ξ t \ closedBall ξ s, F ‖x - ξ‖ * w x ∂V.weight with hI
  refine ⟨F, fun s t ↦ if D s t = 0 then 1 else I s t / D s t,
    fun ρ hρ ↦ hFbound ρ ⟨hρ.1, hρ.2.le⟩, ?_⟩
  intro σ ρ hσ hσρ hρR
  obtain ⟨he_int, hw_int, -⟩ := hUIξ σ ρ hσ hσρ hρR.le
  have hsub : Ioc σ ρ ⊆ Ioc 0 R := Ioc_subset_Ioc hσ.le hρR.le
  obtain ⟨hFw_int, hid⟩ := annulus_integration_by_parts V.weight ξ w a e F
    (fun τ ↦ -(Ec τ * F τ)) σ ρ hfin hσρ hw_int he_int
    (fun s t hs hst ht ↦ (hUIξ s t (hσ.trans_le hs) hst (ht.trans hρR.le)).2.2)
    (hFTC.1.mono_set hsub)
    (fun t ht ↦ hFTC.2 σ t hσ.le ht.1 (ht.2.trans hρR.le))
  have hzero : ∫ τ in Ioc σ ρ, (F τ * e τ + -(Ec τ * F τ) * a τ) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (0 : ℝ)) ?_]
    · simp
    intro τ hτ
    have h2 := (hA2 τ (hsub hτ)).2
    simp only
    rw [← h2]; ring
  have hmain : F ρ * a ρ - F σ * a σ = I σ ρ := by
    rw [hid, hzero, add_zero]
  have hA_meas : MeasurableSet (closedBall ξ ρ \ closedBall ξ σ) :=
    measurableSet_closedBall.diff measurableSet_closedBall
  have hFx : ∀ x ∈ closedBall ξ ρ \ closedBall ξ σ,
      F ‖x - ξ‖ ∈ Icc (Real.exp (-(Λ * R))) (Real.exp (Λ * R)) := by
    intro x hx
    have h1 : ‖x - ξ‖ ≤ ρ := by rw [← dist_eq_norm]; exact mem_closedBall.1 hx.1
    have h2 : σ < ‖x - ξ‖ := by
      rw [← dist_eq_norm]; exact not_le.1 (fun h ↦ hx.2 (mem_closedBall.2 h))
    have hb := hFbound ‖x - ξ‖ ⟨hσ.trans h2, h1.trans hρR.le⟩
    have hΛx : Λ * ‖x - ξ‖ ≤ Λ * R := mul_le_mul_of_nonneg_left (h1.trans hρR.le) hΛ
    exact ⟨(Real.exp_le_exp.2 (by linarith)).trans hb.1, hb.2.trans (Real.exp_le_exp.2 hΛx)⟩
  have hlow : Real.exp (-(Λ * R)) * D σ ρ ≤ I σ ρ := by
    simp only [hD, hI]
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hw_int.const_mul _) hFw_int hA_meas fun x hx ↦
      mul_le_mul_of_nonneg_right (hFx x hx).1 (hw0 ξ x)
  have hup : I σ ρ ≤ Real.exp (Λ * R) * D σ ρ := by
    simp only [hD, hI]
    rw [← integral_const_mul]
    exact setIntegral_mono_on hFw_int (hw_int.const_mul _) hA_meas fun x hx ↦
      mul_le_mul_of_nonneg_right (hFx x hx).2 (hw0 ξ x)
  have hD0 : 0 ≤ D σ ρ := setIntegral_nonneg hA_meas fun x _ ↦ hw0 ξ x
  have hΛR : 0 ≤ Λ * R := mul_nonneg hΛ hR.le
  by_cases hDz : D σ ρ = 0
  · have hI0 : I σ ρ = 0 := by
      rw [hDz, mul_zero] at hlow hup
      exact le_antisymm hup hlow
    simp only [hDz, ite_true, one_mul]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Real.exp_le_one_iff]; linarith
    · exact Real.one_le_exp_iff.2 hΛR
    · rw [hmain, hI0]; exact hDz.symm
  · have hDpos : 0 < D σ ρ := lt_of_le_of_ne hD0 (Ne.symm hDz)
    simp only [hDz, ite_false]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hDpos]; exact hlow
    · rw [div_le_iff₀ hDpos]; exact hup
    · rw [hmain, div_mul_cancel₀ _ hDz]

theorem RectifiableVarifold.exists_density_of_bounded_curvature
    (V : RectifiableVarifold (E := E) n) {M : Set E} {P : E → Grassmannian n E}
    (hP : V.HasAETangentPlane M P) {U : Set E} {H : E → E} {Λ : ℝ}
    (hU : IsOpen U) (hHU : V.toVarifold.hasGeneralizedMeanCurvatureIn U H) (hΛ : 0 ≤ Λ)
    (hHb : ∀ᵐ x ∂V.weight, x ∈ U → ‖H x‖ ≤ Λ) :
    ∃ Θ : E → ℝ, (∀ ξ ∈ U, Tendsto (fun ρ ↦ V.weight.real (closedBall ξ ρ) /
        (euclideanUnitBallVolume n * ρ ^ n)) (𝓝[>] 0) (𝓝 (Θ ξ))) ∧
      UpperSemicontinuousOn Θ U := by
  have hw0 : ∀ ξ x : E,
      0 ≤ ‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2 / ‖x - ξ‖ ^ n := by
    intro ξ x
    positivity
  apply exists_density_upperSemicontinuousOn_of_monotone V.weight U
  intro ξ hξ
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU ξ hξ
  refine ⟨ε / 3, by positivity, fun ρ ↦ Λ * ρ, ?_, ?_⟩
  · have h : Tendsto (fun ρ : ℝ ↦ Λ * ρ) (𝓝 0) (𝓝 (Λ * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · intro η hη
    have hball : closedBall η (ε / 3) ⊆ U := by
      intro y hy
      apply hεU
      rw [mem_ball]
      have h1 := mem_closedBall.1 hy
      have h2 := mem_ball.1 hη
      calc dist y ξ ≤ dist y η + dist η ξ := dist_triangle _ _ _
        _ < ε := by linarith
    obtain ⟨F, G, hF, hFG⟩ := V.bounded_curvature_monotonicity hP hU hHU hΛ hHb hball
    refine ⟨F, fun _ ↦ 0, fun ρ hρ ↦ ⟨hF ρ hρ, ?_⟩, ?_⟩
    · rw [abs_zero]; exact mul_nonneg hΛ hρ.1.le
    · intro s hs ρ hρ hsρ
      obtain ⟨hG, hid⟩ := hFG s ρ hs.1 hsρ hρ.2
      have hD0 : 0 ≤ ∫ x in closedBall η ρ \ closedBall η s,
          (‖(P x).normalProjection (x - η)‖ ^ 2 / ‖x - η‖ ^ 2) / ‖x - η‖ ^ n ∂V.weight :=
        setIntegral_nonneg (measurableSet_closedBall.diff measurableSet_closedBall)
          fun x _ ↦ hw0 η x
      have hGpos : 0 ≤ G s ρ := (Real.exp_pos _).le.trans hG.1
      simp only [add_zero]
      nlinarith [mul_nonneg hGpos hD0]

theorem RectifiableVarifold.lp_monotonicity
    (V : RectifiableVarifold (E := E) n) {M : Set E} {P : E → Grassmannian n E}
    (hP : V.HasAETangentPlane M P) {U : Set E} {H : E → E} {p : ℝ} {ξ : E} {R Λ : ℝ}
    (hn : 0 < n) (hU : IsOpen U) (hH : V.toVarifold.hasGeneralizedMeanCurvatureIn U H)
    (hnp : (n : ℝ) < p)
    (hLp : ∀ K, IsCompact K → K ⊆ U → MemLp H (ENNReal.ofReal p) (V.weight.restrict K))
    (hR : 0 < R) (hball : closedBall ξ R ⊆ U)
    (hA : (R ^ (p - n) * ∫ x in closedBall ξ R, ‖H x‖ ^ p ∂V.weight) ^ (1 / p) ≤
      (p - n) / (4 * p) * Λ) :
    ∃ (F : ℝ → ℝ) (G : ℝ → ℝ → ℝ),
      (∀ ρ ∈ Ioc 0 R,
        Real.exp (-(Λ / 2 * (ρ / R) ^ (1 - (n : ℝ) / p))) ≤ F ρ ∧
        F ρ ≤ Real.exp (Λ / 2 * (ρ / R) ^ (1 - (n : ℝ) / p)) ∧
        |F ρ - 1| ≤ Real.exp (Λ / 2) / 2 * Λ * (ρ / R) ^ (1 - (n : ℝ) / p)) ∧
      (∀ σ ρ : ℝ, 0 < σ → σ ≤ ρ → ρ ≤ R →
        G σ ρ ∈ Icc (Real.exp (-Λ)) (Real.exp Λ) ∧
        (F ρ * (V.weight.real (closedBall ξ ρ) / ρ ^ n) + (F ρ - 1)) -
            (F σ * (V.weight.real (closedBall ξ σ) / σ ^ n) + (F σ - 1)) =
          G σ ρ * ∫ x in closedBall ξ ρ \ closedBall ξ σ,
            ‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2 / ‖x - ξ‖ ^ n ∂V.weight) ∧
      MonotoneOn (fun ρ ↦ F ρ * (V.weight.real (closedBall ξ ρ) / ρ ^ n) + (F ρ - 1))
        (Ioc 0 R) := by
  have hfin : IsFiniteMeasureOnCompacts V.weight := inferInstance
  set a : ℝ → ℝ := fun τ ↦ V.weight.real (closedBall ξ τ) / τ ^ n
  set e : ℝ → ℝ := fun τ ↦
    (∫ x in closedBall ξ τ, inner ℝ (x - ξ) (H x) ∂V.weight) / τ ^ (n + 1)
  set w : E → ℝ := fun x ↦ (‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2) / ‖x - ξ‖ ^ n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < p := by linarith
  have hκ : 0 < ((p - n) / (4 * p)) := by
    exact div_pos (by linarith) (by linarith)
  have hA0 : 0 ≤ (R ^ (p - n) * ∫ x in closedBall ξ R, ‖H x‖ ^ p ∂V.weight) ^ (1 / p) :=
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hR.le _)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)) _
  have hΛ : 0 ≤ Λ := nonneg_of_mul_nonneg_right (hA0.trans hA) hκ
  have hθ : 0 < 1 - (n : ℝ) / p := by
    rw [sub_pos, div_lt_one hp]
    exact hnp
  set k : ℝ → ℝ := fun τ ↦ ((p - n) / (4 * p)) * Λ / R * (τ / R) ^ (-(n : ℝ) / p)
  have hmem : MemLp H (ENNReal.ofReal p) (V.weight.restrict (closedBall ξ R)) :=
    hLp _ (isCompact_closedBall ξ R) hball
  have ha0 : ∀ τ ∈ Ioc (0 : ℝ) R, 0 ≤ a τ := fun τ hτ ↦
    div_nonneg measureReal_nonneg (pow_nonneg hτ.1.le n)
  have he_le : ∀ τ ∈ Ioc (0 : ℝ) R, |e τ| ≤ k τ * (1 + a τ) := by
    intro τ hτ
    refine (abs_radial_curvature_term_le_of_memLp n V.weight H p ξ R τ hn hfin hnp hmem hτ.1
      hτ.2).trans ?_
    have hc : 0 ≤ (τ / R) ^ (-(n : ℝ) / p) := Real.rpow_nonneg (div_nonneg hτ.1.le hR.le) _
    have h1a : 0 ≤ 1 + a τ := by linarith [ha0 τ hτ]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA hR.le) hc) h1a
  have hr : -1 < -(n : ℝ) / p := by
    rw [neg_div, neg_lt_neg_iff, div_lt_one hp]
    exact hnp
  have hk_pt : ∀ τ : ℝ, 0 ≤ τ →
      k τ = ((p - n) / (4 * p)) * Λ / R * R ^ ((n : ℝ) / p) * τ ^ (-(n : ℝ) / p) := by
    intro τ hτ
    change ((p - n) / (4 * p)) * Λ / R * (τ / R) ^ (-(n : ℝ) / p) = _
    rw [Real.div_rpow hτ hR.le, neg_div, Real.rpow_neg hR.le, div_inv_eq_mul]
    ring
  have hk_eqOn : ∀ ρ : ℝ, EqOn
      (fun τ ↦ ((p - n) / (4 * p)) * Λ / R * R ^ ((n : ℝ) / p) * τ ^ (-(n : ℝ) / p)) k (Ioc 0 ρ) :=
    fun ρ τ hτ ↦ (hk_pt τ hτ.1.le).symm
  have hk_int : IntegrableOn k (Ioc 0 R) :=
    IntegrableOn.congr_fun (((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).1
      (intervalIntegral.intervalIntegrable_rpow' hr)).const_mul _) (hk_eqOn R) measurableSet_Ioc
  have hk_integral : ∀ ρ ∈ Ioc (0 : ℝ) R,
      ∫ τ in Ioc 0 ρ, k τ = Λ / 4 * (ρ / R) ^ (1 - (n : ℝ) / p) := by
    intro ρ hρ
    rw [← setIntegral_congr_fun measurableSet_Ioc (hk_eqOn ρ), integral_const_mul,
      ← intervalIntegral.integral_of_le hρ.1.le, integral_rpow (Or.inl hr),
      show -(n : ℝ) / p + 1 = 1 - (n : ℝ) / p by ring, Real.zero_rpow hθ.ne', sub_zero,
      Real.div_rpow hρ.1.le hR.le, Real.rpow_sub hR, Real.rpow_one]
    have hRn : 0 < R ^ ((n : ℝ) / p) := Real.rpow_pos_of_pos hR _
    have hpn : p - n ≠ 0 := sub_ne_zero.2 hnp.ne'
    have hθ' : 1 - (n : ℝ) / p = (p - n) / p := by field_simp
    generalize ρ ^ (1 - (n : ℝ) / p) = X
    rw [hθ']
    field_simp
  set F₀ : ℝ → ℝ := fun τ ↦ e τ / (1 + a τ)
  have hF₀_le : ∀ τ ∈ Ioc (0 : ℝ) R, |F₀ τ| ≤ k τ := by
    intro τ hτ
    have h1 : 0 < 1 + a τ := by linarith [ha0 τ hτ]
    change |e τ / (1 + a τ)| ≤ k τ
    rw [abs_div, abs_of_pos h1, div_le_iff₀ h1]
    exact he_le τ hτ
  have hF₀_int : IntegrableOn F₀ (Ioc 0 R) := by
    have hcover : Ioc (0 : ℝ) R = ⋃ j : ℕ, Ioc (R / ((j : ℝ) + 1)) R := by
      ext τ
      simp only [mem_Ioc, mem_iUnion]
      constructor
      · rintro ⟨hτ0, hτR⟩
        obtain ⟨j, hj⟩ := exists_nat_gt (R / τ)
        refine ⟨j, ?_, hτR⟩
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hτ0] at hj
        nlinarith
      · rintro ⟨j, hj, hτR⟩
        exact ⟨lt_trans (by positivity) hj, hτR⟩
    have he_meas : AEStronglyMeasurable e (volume.restrict (Ioc 0 R)) := by
      rw [hcover, aestronglyMeasurable_iUnion_iff]
      intro j
      have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg j)
      exact (V.monotonicity_identity (ξ := ξ) (σ := (R / ((j : ℝ) + 1))) (ρ := R) hP hU hH hball (by positivity)
        (div_le_self hR.le hj)).1.aestronglyMeasurable
    have hmono : Monotone fun τ : ℝ ↦ V.weight.real (closedBall ξ τ) := fun s t hst ↦
      measureReal_mono (closedBall_subset_closedBall hst) measure_closedBall_lt_top.ne
    have ha_meas : Measurable a := hmono.measurable.div (measurable_id.pow_const n)
    refine Integrable.mono' hk_int
      (he_meas.aemeasurable.div (measurable_const.add ha_meas).aemeasurable).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun τ hτ ↦ ?_))
    rw [Real.norm_eq_abs]
    exact hF₀_le τ hτ
  have hF₀_abs : ∀ ρ ∈ Ioc (0 : ℝ) R,
      ∫ τ in Ioc 0 ρ, |F₀ τ| ≤ Λ / 4 * (ρ / R) ^ (1 - (n : ℝ) / p) := by
    intro ρ hρ
    have hsub : Ioc (0 : ℝ) ρ ⊆ Ioc 0 R := Ioc_subset_Ioc_right hρ.2
    rw [← hk_integral ρ hρ]
    exact setIntegral_mono_on (hF₀_int.mono_set hsub).abs (hk_int.mono_set hsub)
      measurableSet_Ioc fun τ hτ ↦ hF₀_le τ (hsub hτ)
  set F : ℝ → ℝ := fun ρ ↦ Real.exp (-∫ τ in Ioc 0 ρ, F₀ τ)
  have hFb : ∀ ρ ∈ Ioc (0 : ℝ) R,
      Real.exp (-(Λ / 2 * (ρ / R) ^ (1 - (n : ℝ) / p))) ≤ F ρ ∧
      F ρ ≤ Real.exp (Λ / 2 * (ρ / R) ^ (1 - (n : ℝ) / p)) ∧
      |F ρ - 1| ≤ Real.exp (Λ / 2) / 2 * Λ * (ρ / R) ^ (1 - (n : ℝ) / p) ∧
      Real.exp (-Λ) ≤ F ρ ∧ F ρ ≤ Real.exp Λ := by
    intro ρ hρ
    have hq0 : 0 ≤ ρ / R := div_nonneg hρ.1.le hR.le
    have hc0 : 0 ≤ (ρ / R) ^ (1 - (n : ℝ) / p) := Real.rpow_nonneg hq0 _
    have hc1 : (ρ / R) ^ (1 - (n : ℝ) / p) ≤ 1 :=
      Real.rpow_le_one hq0 ((div_le_one hR).2 hρ.2) hθ.le
    have hs : |-∫ τ in Ioc 0 ρ, F₀ τ| ≤ Λ / 4 * (ρ / R) ^ (1 - (n : ℝ) / p) := by
      rw [abs_neg]
      exact abs_integral_le_integral_abs.trans (hF₀_abs ρ hρ)
    have hFρ : F ρ = Real.exp (-∫ τ in Ioc 0 ρ, F₀ τ) := rfl
    rw [hFρ]
    set s := -∫ τ in Ioc 0 ρ, F₀ τ
    set c := (ρ / R) ^ (1 - (n : ℝ) / p)
    have hΛc0 : 0 ≤ Λ * c := mul_nonneg hΛ hc0
    have hΛc : Λ * c ≤ Λ := mul_le_of_le_one_right hΛ hc1
    have habs : |s| ≤ Λ / 2 := by linarith
    have hexp : |Real.exp s - 1| ≤ |s| * Real.exp |s| := by
      rcases le_or_gt 0 s with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [Real.add_one_le_exp s])]
        have h1 := Real.add_one_le_exp (-s)
        have h2 : Real.exp (-s) * Real.exp s = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        nlinarith [Real.exp_pos s]
      · rw [abs_of_neg h, abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr h.le])]
        have h1 := Real.add_one_le_exp s
        have h2 : 1 ≤ Real.exp (-s) := Real.one_le_exp (by linarith)
        nlinarith
    refine ⟨Real.exp_le_exp.mpr (by linarith [neg_abs_le s]),
      Real.exp_le_exp.mpr (by linarith [le_abs_self s]), ?_,
      Real.exp_le_exp.mpr (by linarith [neg_abs_le s]),
      Real.exp_le_exp.mpr (by linarith [le_abs_self s])⟩
    calc |Real.exp s - 1| ≤ |s| * Real.exp |s| := hexp
      _ ≤ Λ / 4 * c * Real.exp (Λ / 2) :=
        mul_le_mul hs (Real.exp_le_exp.mpr habs) (Real.exp_pos _).le (by positivity)
      _ ≤ Real.exp (Λ / 2) / 2 * Λ * c := by
        have := mul_nonneg hΛc0 (Real.exp_pos (Λ / 2)).le
        linarith
  obtain ⟨hF'_int, hFTC⟩ := exp_neg_integral_eq_add_integral F₀ R hF₀_int
  set F' : ℝ → ℝ := fun τ ↦ -(F₀ τ * Real.exp (-∫ s in Ioc 0 τ, F₀ s))
  have hw0 : ∀ x, 0 ≤ w x := fun x ↦
    div_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (pow_nonneg (norm_nonneg _) n)
  have key : ∀ σ ρ : ℝ, 0 < σ → σ ≤ ρ → ρ ≤ R →
      IntegrableOn (fun x ↦ F ‖x - ξ‖ * w x) (closedBall ξ ρ \ closedBall ξ σ) V.weight ∧
      (F ρ * a ρ + (F ρ - 1)) - (F σ * a σ + (F σ - 1)) =
        ∫ x in closedBall ξ ρ \ closedBall ξ σ, F ‖x - ξ‖ * w x ∂V.weight := by
    intro σ ρ hσ hσρ hρR
    have hballρ : closedBall ξ ρ ⊆ U := (closedBall_subset_closedBall hρR).trans hball
    obtain ⟨heI, hwI, -⟩ := V.monotonicity_identity (ξ := ξ) (σ := σ) (ρ := ρ) hP hU hH hballρ hσ hσρ
    have hfam : ∀ s t : ℝ, σ ≤ s → s ≤ t → t ≤ ρ →
        a t - a s = ∫ x in closedBall ξ t \ closedBall ξ s, w x ∂V.weight +
          ∫ τ in Ioc s t, e τ := fun s t hs hst ht ↦
      (V.monotonicity_identity (ξ := ξ) (σ := s) (ρ := t) hP hU hH ((closedBall_subset_closedBall ht).trans hballρ)
        (hσ.trans_le hs) hst).2.2
    have hF'I : IntegrableOn F' (Ioc σ ρ) := hF'_int.mono_set (Ioc_subset_Ioc hσ.le hρR)
    have hFt : ∀ t ∈ Icc σ ρ, F t = F σ + ∫ τ in Ioc σ t, F' τ := fun t ht ↦
      hFTC σ t hσ.le ht.1 (ht.2.trans hρR)
    obtain ⟨hIint, hIBP⟩ := annulus_integration_by_parts V.weight ξ w a e F
      F' σ ρ hfin hσρ hwI heI hfam hF'I hFt
    refine ⟨hIint, ?_⟩
    have hcancel : ∫ τ in Ioc σ ρ, (F τ * e τ + F' τ * a τ) = ∫ τ in Ioc σ ρ, -F' τ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      have h1 : 1 + a τ ≠ 0 := by linarith [ha0 τ ⟨hσ.trans hτ.1, hτ.2.trans hρR⟩]
      have he : e τ = F₀ τ * (1 + a τ) := (div_mul_cancel₀ (e τ) h1).symm
      change F τ * e τ + -(F₀ τ * F τ) * a τ = -(-(F₀ τ * F τ))
      rw [he]
      ring
    rw [hcancel, integral_neg] at hIBP
    have hρt := hFt ρ ⟨hσρ, le_rfl⟩
    linarith
  set D : ℝ → ℝ → ℝ := fun σ ρ ↦ ∫ x in closedBall ξ ρ \ closedBall ξ σ, w x ∂V.weight
  set I : ℝ → ℝ → ℝ := fun σ ρ ↦
    ∫ x in closedBall ξ ρ \ closedBall ξ σ, F ‖x - ξ‖ * w x ∂V.weight
  set G : ℝ → ℝ → ℝ := fun σ ρ ↦ if D σ ρ = 0 then 1 else I σ ρ / D σ ρ
  have hD0 : ∀ σ ρ : ℝ, 0 ≤ D σ ρ := fun σ ρ ↦
    setIntegral_nonneg (measurableSet_closedBall.diff measurableSet_closedBall) fun x _ ↦ hw0 x
  have hGI : ∀ σ ρ : ℝ, 0 < σ → σ ≤ ρ → ρ ≤ R →
      G σ ρ ∈ Icc (Real.exp (-Λ)) (Real.exp Λ) ∧ I σ ρ = G σ ρ * D σ ρ := by
    intro σ ρ hσ hσρ hρR
    have hS : MeasurableSet (closedBall ξ ρ \ closedBall ξ σ) :=
      measurableSet_closedBall.diff measurableSet_closedBall
    have hwI := (V.monotonicity_identity (ξ := ξ) (σ := σ) (ρ := ρ) hP hU hH ((closedBall_subset_closedBall hρR).trans hball)
      hσ hσρ).2.1
    have hIint := (key σ ρ hσ hσρ hρR).1
    have hFx : ∀ x ∈ closedBall ξ ρ \ closedBall ξ σ,
        Real.exp (-Λ) ≤ F ‖x - ξ‖ ∧ F ‖x - ξ‖ ≤ Real.exp Λ := by
      intro x hx
      have hx1 : ‖x - ξ‖ ≤ ρ := by
        have := hx.1
        rwa [mem_closedBall, dist_eq_norm] at this
      have hx2 : σ < ‖x - ξ‖ := by
        have := hx.2
        rwa [mem_closedBall, dist_eq_norm, not_le] at this
      obtain ⟨-, -, -, h4, h5⟩ := hFb ‖x - ξ‖ ⟨hσ.trans hx2, hx1.trans hρR⟩
      exact ⟨h4, h5⟩
    have hlow : Real.exp (-Λ) * D σ ρ ≤ I σ ρ := by
      change Real.exp (-Λ) * ∫ x in closedBall ξ ρ \ closedBall ξ σ, w x ∂V.weight ≤
        ∫ x in closedBall ξ ρ \ closedBall ξ σ, F ‖x - ξ‖ * w x ∂V.weight
      rw [← integral_const_mul]
      exact setIntegral_mono_on (hwI.const_mul _) hIint hS fun x hx ↦
        mul_le_mul_of_nonneg_right (hFx x hx).1 (hw0 x)
    have hup : I σ ρ ≤ Real.exp Λ * D σ ρ := by
      change ∫ x in closedBall ξ ρ \ closedBall ξ σ, F ‖x - ξ‖ * w x ∂V.weight ≤
        Real.exp Λ * ∫ x in closedBall ξ ρ \ closedBall ξ σ, w x ∂V.weight
      rw [← integral_const_mul]
      exact setIntegral_mono_on hIint (hwI.const_mul _) hS fun x hx ↦
        mul_le_mul_of_nonneg_right (hFx x hx).2 (hw0 x)
    by_cases hD : D σ ρ = 0
    · have hG1 : G σ ρ = 1 := ite_eq_left hD
      rw [hD, mul_zero] at hlow hup
      rw [hG1, hD, mul_zero]
      exact ⟨⟨Real.exp_le_one_iff.mpr (neg_nonpos.mpr hΛ), Real.one_le_exp hΛ⟩,
        le_antisymm hup hlow⟩
    · have hDpos : 0 < D σ ρ := lt_of_le_of_ne (hD0 σ ρ) (Ne.symm hD)
      have hGq : G σ ρ = I σ ρ / D σ ρ := ite_eq_right hD
      rw [hGq]
      exact ⟨⟨(le_div_iff₀ hDpos).2 hlow, (div_le_iff₀ hDpos).2 hup⟩,
        (div_mul_cancel₀ _ hD).symm⟩
  refine ⟨F, G, fun ρ hρ ↦ ?_, fun σ ρ hσ hσρ hρR ↦ ?_, ?_⟩
  · obtain ⟨h1, h2, h3, -, -⟩ := hFb ρ hρ
    exact ⟨h1, h2, h3⟩
  · obtain ⟨hG, hIGD⟩ := hGI σ ρ hσ hσρ hρR
    exact ⟨hG, (key σ ρ hσ hσρ hρR).2.trans hIGD⟩
  · intro σ hσ ρ hρ hσρ
    obtain ⟨hG, hIGD⟩ := hGI σ ρ hσ.1 hσρ hρ.2
    have hdiff := (key σ ρ hσ.1 hσρ hρ.2).2.trans hIGD
    have hGD := mul_nonneg ((Real.exp_pos _).le.trans hG.1) (hD0 σ ρ)
    change F σ * a σ + (F σ - 1) ≤ F ρ * a ρ + (F ρ - 1)
    linarith

theorem RectifiableVarifold.exists_density_of_lp
    (V : RectifiableVarifold (E := E) n) {M : Set E} {P : E → Grassmannian n E}
    (hP : V.HasAETangentPlane M P) {U : Set E} {H : E → E} {p : ℝ}
    (hn : 0 < n) (hU : IsOpen U) (hH : V.toVarifold.hasGeneralizedMeanCurvatureIn U H)
    (hp : (n : ℝ) < p)
    (hLp : ∀ K, IsCompact K → K ⊆ U → MemLp H (ENNReal.ofReal p) (V.weight.restrict K)) :
    ∃ Θ : E → ℝ, (∀ ξ ∈ U, Tendsto (fun ρ ↦ V.weight.real (closedBall ξ ρ) /
        (euclideanUnitBallVolume n * ρ ^ n)) (𝓝[>] 0) (𝓝 (Θ ξ))) ∧
      UpperSemicontinuousOn Θ U := by
  have hp0 : 0 < p := (Nat.cast_pos.2 hn).trans hp
  have hκ : 0 < ((p - n) / (4 * p)) := div_pos (sub_pos.2 hp) (by positivity)
  have hθ : 0 < 1 - (n : ℝ) / p := sub_pos.2 ((div_lt_one hp0).2 hp)
  refine exists_density_upperSemicontinuousOn_of_monotone V.weight U fun ξ hξ ↦ ?_
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU ξ hξ
  obtain ⟨R, hR, h2R⟩ : ∃ R : ℝ, 0 < R ∧ closedBall ξ (2 * R) ⊆ U :=
    ⟨ε / 3, by positivity, (closedBall_subset_ball (by linarith)).trans hεU⟩
  have hint : IntegrableOn (fun x ↦ ‖H x‖ ^ p) (closedBall ξ (2 * R)) V.weight := by
    have h := (hLp _ (isCompact_closedBall ξ (2 * R)) h2R).integrable_norm_rpow
      (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at h
  have hI : ∀ s, 0 ≤ R ^ (p - n) * ∫ x in s, ‖H x‖ ^ p ∂V.weight := fun s ↦
    mul_nonneg (Real.rpow_nonneg hR.le _)
      (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨Λ, hΛ, hA⟩ : ∃ Λ : ℝ, 0 ≤ Λ ∧
      (R ^ (p - n) * ∫ x in closedBall ξ (2 * R), ‖H x‖ ^ p ∂V.weight) ^ (1 / p) ≤
        ((p - n) / (4 * p)) * Λ :=
    ⟨_, div_nonneg (Real.rpow_nonneg (hI _) _) hκ.le, (mul_div_cancel₀ _ hκ.ne').ge⟩
  refine ⟨R, hR, fun ρ ↦ Real.exp (Λ / 2) * Λ * (ρ / R) ^ (1 - (n : ℝ) / p), ?_, fun η hη ↦ ?_⟩
  · have hc : ContinuousAt (fun ρ : ℝ ↦ Real.exp (Λ / 2) * Λ * (ρ / R) ^ (1 - (n : ℝ) / p)) 0 :=
      continuousAt_const.mul ((continuousAt_id.div_const R).rpow_const (Or.inr hθ.le))
    have h := hc.tendsto
    rw [zero_div, Real.zero_rpow hθ.ne', mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hsub : closedBall η R ⊆ closedBall ξ (2 * R) :=
    closedBall_subset_closedBall' (by linarith [mem_ball.1 hη])
  have hbound : (R ^ (p - n) * ∫ x in closedBall η R, ‖H x‖ ^ p ∂V.weight) ^ (1 / p) ≤
      ((p - n) / (4 * p)) * Λ := by
    refine (Real.rpow_le_rpow (hI _) (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hR.le _))
      (one_div_pos.2 hp0).le).trans hA
    exact setIntegral_mono_set hint (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (ae_of_all _ hsub)
  obtain ⟨F, _, hF, -, hFmono⟩ :=
    V.lp_monotonicity hP hn hU hH hp hLp hR (hsub.trans h2R) hbound
  refine ⟨F, fun ρ ↦ F ρ - 1, fun ρ hρ ↦ ?_, hFmono.mono Ioo_subset_Ioc_self⟩
  obtain ⟨hF₁, hF₂, hF₃⟩ := hF ρ (Ioo_subset_Ioc_self hρ)
  have ht : 0 ≤ Λ * (ρ / R) ^ (1 - (n : ℝ) / p) :=
    mul_nonneg hΛ (Real.rpow_nonneg (div_nonneg hρ.1.le hR.le) _)
  have he : 1 ≤ Real.exp (Λ / 2) := Real.one_le_exp (by positivity)
  have h₁ : Λ / 2 * (ρ / R) ^ (1 - (n : ℝ) / p) ≤
      Real.exp (Λ / 2) * Λ * (ρ / R) ^ (1 - (n : ℝ) / p) := by nlinarith
  have h₂ : Real.exp (Λ / 2) / 2 * Λ * (ρ / R) ^ (1 - (n : ℝ) / p) ≤
      Real.exp (Λ / 2) * Λ * (ρ / R) ^ (1 - (n : ℝ) / p) := by nlinarith
  exact ⟨⟨(Real.exp_le_exp.2 (neg_le_neg h₁)).trans hF₁, hF₂.trans (Real.exp_le_exp.2 h₁)⟩,
    hF₃.trans h₂⟩

end Varifold

end

end DifferentialGeometry.Analysis.GeometricMeasure
