/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.CanonicalRepresentative

@[expose] public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal CompactlySupported

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold
open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

noncomputable section

variable {n ℓ : ℕ}

private theorem uniform_lower_density
    (V : RectifiableVarifold (E := EuclideanSpace ℝ (Fin (n + ℓ))) n) (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {H : EuclideanSpace ℝ (Fin (n + ℓ)) →
      EuclideanSpace ℝ (Fin (n + ℓ))} {p : ℝ} {x : EuclideanSpace ℝ (Fin (n + ℓ))}
    (hU : IsOpen U) (hH : V.toVarifold.hasGeneralizedMeanCurvatureIn U H) (hp : (n : ℝ) < p)
    (hLp : ∀ K, IsCompact K → K ⊆ U → MemLp H (ENNReal.ofReal p) (V.weight.restrict K))
    (hmult : (V.restrictOpen hU).hasMultiplicityGE 1)
    (hx : x ∈ U) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ζ ∈ V.support ∩ closedBall x ρ₀, ∀ s : ℝ, 0 < s → s ≤ ρ₀ →
      euclideanUnitBallVolume n / 2 * s ^ n ≤ V.weight.real (closedBall ζ s) := by
  obtain ⟨M, θ, Pv, hM, hθ', hPm, hPt, hVeq, -⟩ :=
    V.exists_representation_of_hasMultiplicityGE hU hmult
  have hPV : V.HasAETangentPlane M Pv := by
    rw [hVeq]
    exact RectifiableVarifold.ofTangentField_hasAETangentPlane hM hθ' hPm hPt
  obtain ⟨Θ, hΘlim, -, hOne, -⟩ := V.lp_support_representation hn hU hH hp hLp hmult
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp0 : 0 < p := by linarith
  have hκ : 0 < ((p - n) / (4 * p)) := by
    apply div_pos <;> linarith
  have he : 0 < 1 - (n : ℝ) / p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hω : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨R, rfl⟩ : ∃ R : ℝ, r = 4 * R := ⟨r / 4, by ring⟩
  have hR : 0 < R := by linarith
  have h2R : closedBall x (2 * R) ⊆ U := (closedBall_subset_ball (by linarith)).trans hrU
  have hint : IntegrableOn (fun y ↦ ‖H y‖ ^ p) (closedBall x (2 * R)) V.weight := by
    have := (hLp _ (isCompact_closedBall x (2 * R)) h2R).integrable_norm_rpow
      (by simpa using hp0) ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at this
  have hI : ∀ s : Set (EuclideanSpace ℝ (Fin (n + ℓ))), 0 ≤ R ^ (p - n) * ∫ y in s, ‖H y‖ ^ p ∂V.weight := fun s ↦
    mul_nonneg (Real.rpow_nonneg hR.le _)
      (integral_nonneg fun y ↦ Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = (R ^ (p - n) *
      ∫ y in closedBall x (2 * R), ‖H y‖ ^ p ∂V.weight) ^ (1 / p) / ((p - n) / (4 * p)) := ⟨_, rfl⟩
  have hΛ : 0 ≤ Λ := by
    rw [hΛdef]
    exact div_nonneg (Real.rpow_nonneg (hI _) _) hκ.le
  have hball : ∀ ζ ∈ closedBall x R, closedBall ζ R ⊆ closedBall x (2 * R) := by
    intro ζ hζ y hy
    rw [mem_closedBall] at hζ hy ⊢
    linarith [dist_triangle y ζ x]
  have hbound : ∀ ζ ∈ closedBall x R,
      (R ^ (p - n) * ∫ y in closedBall ζ R, ‖H y‖ ^ p ∂V.weight) ^ (1 / p) ≤
        ((p - n) / (4 * p)) * Λ := by
    intro ζ hζ
    rw [hΛdef, mul_div_cancel₀ _ hκ.ne']
    refine Real.rpow_le_rpow (hI _) (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hR.le _))
      (by positivity)
    exact setIntegral_mono_set hint
      (Eventually.of_forall fun y ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Eventually.of_forall (hball ζ hζ))
  have key : ∀ ζ ∈ V.support ∩ closedBall x R, ∀ s : ℝ, 0 < s → s ≤ R →
      ∃ F : ℝ, Real.exp (-(Λ / 2 * (s / R) ^ (1 - (n : ℝ) / p))) ≤ F ∧
        F ≤ Real.exp (Λ / 2 * (s / R) ^ (1 - (n : ℝ) / p)) ∧
        euclideanUnitBallVolume n - Real.exp (Λ / 2) / 2 * Λ * (s / R) ^ (1 - (n : ℝ) / p) ≤
          F * (V.weight.real (closedBall ζ s) / s ^ n) := by
    intro ζ hζ s hs hsR
    have hζU : ζ ∈ U := h2R (closedBall_subset_closedBall (by linarith) hζ.2)
    obtain ⟨F, -, hF, -, hFmono⟩ := V.lp_monotonicity hPV hn hU hH hp hLp hR
      ((hball ζ hζ.2).trans h2R) (hbound ζ hζ.2)
    have hdens := hΘlim ζ hζU
    have hΘ : 1 ≤ Θ ζ := hOne ζ ⟨hζ.1, hζU⟩
    have ha : Tendsto (fun t ↦ V.weight.real (closedBall ζ t) / t ^ n) (𝓝[>] 0)
        (𝓝 (euclideanUnitBallVolume n * Θ ζ)) := by
      refine (hdens.const_mul (euclideanUnitBallVolume n)).congr' ?_
      filter_upwards with t
      rw [mul_div_assoc', mul_div_mul_left _ _ hω.ne']
    have htR : Tendsto (fun t : ℝ ↦ (t / R) ^ (1 - (n : ℝ) / p)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ (t / R) ^ (1 - (n : ℝ) / p)) 0 :=
        (continuousAt_id.div_const R).rpow_const (Or.inr he.le)
      have := hc.tendsto
      simp only [zero_div, Real.zero_rpow he.ne'] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 R := by
      filter_upwards [Ioo_mem_nhdsGT hR] with t ht
      exact ⟨ht.1, ht.2.le⟩
    have hF1 : Tendsto F (𝓝[>] 0) (𝓝 1) := by
      have hup := (htR.const_mul (Real.exp (Λ / 2) / 2 * Λ)).const_add 1
      have hlo := (htR.const_mul (Real.exp (Λ / 2) / 2 * Λ)).const_sub 1
      simp only [mul_zero, add_zero, sub_zero] at hup hlo
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
      · filter_upwards [hev] with t ht
        linarith [(abs_le.mp (hF t ht).2.2).1]
      · filter_upwards [hev] with t ht
        linarith [(abs_le.mp (hF t ht).2.2).2]
    have hΨ : Tendsto (fun t ↦ F t * (V.weight.real (closedBall ζ t) / t ^ n) + (F t - 1))
        (𝓝[>] 0) (𝓝 (euclideanUnitBallVolume n * Θ ζ)) := by
      simpa using (hF1.mul ha).add (hF1.sub_const 1)
    have hle : euclideanUnitBallVolume n * Θ ζ ≤
        F s * (V.weight.real (closedBall ζ s) / s ^ n) + (F s - 1) := by
      refine le_of_tendsto hΨ ?_
      filter_upwards [Ioo_mem_nhdsGT hs] with t ht
      exact hFmono ⟨ht.1, ht.2.le.trans hsR⟩ ⟨hs, hsR⟩ ht.2.le
    have hωΘ : euclideanUnitBallVolume n ≤ euclideanUnitBallVolume n * Θ ζ := le_mul_of_one_le_right hω.le hΘ
    obtain ⟨hF₁, hF₂, hF₃⟩ := hF s ⟨hs, hsR⟩
    refine ⟨F s, hF₁, hF₂, ?_⟩
    linarith [(abs_le.mp hF₃).2]
  have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hC : 0 ≤ Real.exp (Λ / 2) / 2 * Λ := by positivity
  obtain ⟨t₀, ht₀def⟩ : ∃ t₀ : ℝ, t₀ = min (min 1 (euclideanUnitBallVolume n / (4 * (Real.exp (Λ / 2) / 2 * Λ + 1))))
      (Real.log (3 / 2) / (Λ / 2 + 1)) := ⟨_, rfl⟩
  have ht₀ : 0 < t₀ := by
    rw [ht₀def]
    exact lt_min (lt_min one_pos (by positivity)) (by positivity)
  have ht₀1 : t₀ ≤ 1 := by
    rw [ht₀def]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have ht₀C : Real.exp (Λ / 2) / 2 * Λ * t₀ ≤ euclideanUnitBallVolume n / 4 := by
    have h : t₀ ≤ euclideanUnitBallVolume n / (4 * (Real.exp (Λ / 2) / 2 * Λ + 1)) := by
      rw [ht₀def]
      exact (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have ht₀Λ : Real.exp (Λ / 2 * t₀) ≤ 3 / 2 := by
    have h : t₀ ≤ Real.log (3 / 2) / (Λ / 2 + 1) := by
      rw [ht₀def]
      exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    calc Real.exp (Λ / 2 * t₀) ≤ Real.exp (Real.log (3 / 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = 3 / 2 := Real.exp_log (by norm_num)
  obtain ⟨ρ₀, hρ₀def⟩ : ∃ ρ₀ : ℝ, ρ₀ = R * t₀ ^ (1 / (1 - (n : ℝ) / p)) := ⟨_, rfl⟩
  have hρ₀ : 0 < ρ₀ := by
    rw [hρ₀def]
    exact mul_pos hR (Real.rpow_pos_of_pos ht₀ _)
  have hρ₀R : ρ₀ ≤ R := by
    rw [hρ₀def]
    exact mul_le_of_le_one_right hR.le (Real.rpow_le_one ht₀.le ht₀1 (by positivity))
  have hts : ∀ s, 0 < s → s ≤ ρ₀ → (s / R) ^ (1 - (n : ℝ) / p) ≤ t₀ := by
    intro s hs hsρ
    have h : s / R ≤ t₀ ^ (1 / (1 - (n : ℝ) / p)) := by
      rw [div_le_iff₀ hR, mul_comm _ R, ← hρ₀def]
      exact hsρ
    calc (s / R) ^ (1 - (n : ℝ) / p) ≤ (t₀ ^ (1 / (1 - (n : ℝ) / p))) ^ (1 - (n : ℝ) / p) :=
          Real.rpow_le_rpow (by positivity) h he.le
      _ = t₀ := by rw [← Real.rpow_mul ht₀.le, one_div_mul_cancel he.ne', Real.rpow_one]
  refine ⟨ρ₀, hρ₀, ?_⟩
  rintro ζ ⟨hζs, hζx⟩ s hs hsρ
  obtain ⟨F, hF₁, hF₂, hF₃⟩ :=
    key ζ ⟨hζs, closedBall_subset_closedBall hρ₀R hζx⟩ s hs (hsρ.trans hρ₀R)
  have htt := hts s hs hsρ
  have hF0 : 0 < F := (Real.exp_pos _).trans_le hF₁
  have hF32 : F ≤ 3 / 2 :=
    hF₂.trans ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htt (by positivity))).trans ht₀Λ)
  have hFa : 3 / 4 * euclideanUnitBallVolume n ≤ F * (V.weight.real (closedBall ζ s) / s ^ n) := by
    linarith [mul_le_mul_of_nonneg_left htt hC]
  have ha0 : 0 < V.weight.real (closedBall ζ s) / s ^ n :=
    pos_of_mul_pos_right (by linarith) hF0.le
  have ha2 : euclideanUnitBallVolume n / 2 ≤ V.weight.real (closedBall ζ s) / s ^ n := by nlinarith
  have hsn : 0 < s ^ n := pow_pos hs n
  calc euclideanUnitBallVolume n / 2 * s ^ n ≤ V.weight.real (closedBall ζ s) / s ^ n * s ^ n :=
        mul_le_mul_of_nonneg_right ha2 hsn.le
    _ = V.weight.real (closedBall ζ s) := div_mul_cancel₀ _ hsn.ne'

private theorem off_plane_mass_decay (μ : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))
    (x : EuclideanSpace ℝ (Fin (n + ℓ))) (P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))))
    (ε c : ℝ) [IsFiniteMeasureOnCompacts μ]
    (hc : ∀ f : C_c(EuclideanSpace ℝ (Fin (n + ℓ)), ℝ),
      Tendsto (fun t : ℝ ↦ (t ^ n)⁻¹ * ∫ y, f (t⁻¹ • (y - x)) ∂μ) (𝓝[>] 0)
        (𝓝 (c * ∫ y in (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))), f y ∂μHE[n])))
    (hε : 0 < ε) :
    Tendsto (fun ρ : ℝ ↦ (ρ ^ n)⁻¹ * μ.real (closedBall x ρ \
      {y | infDist (y - x) (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) < ε * ρ})) (𝓝[>] 0)
      (𝓝 0) := by
  obtain ⟨f, hf0, hfn, hfP, hf1⟩ : ∃ f : C_c(EuclideanSpace ℝ (Fin (n + ℓ)), ℝ), (∀ z, 2 < ‖z‖ → f z = 0) ∧
      (∀ z, 0 ≤ f z) ∧ (∀ z ∈ (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))), f z = 0) ∧
      ∀ z, ‖z‖ ≤ 1 → ε ≤ infDist z (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) → f z = 1 := by
    let f₀ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ := fun z ↦ min 1 (max 0 (2 - ‖z‖)) *
      min 1 (max 0 (2 * infDist z (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) / ε - 1))
    have hf₀0 : ∀ z, 2 < ‖z‖ → f₀ z = 0 := fun z hz ↦ by
      simp only [f₀, max_eq_left (by linarith : 2 - ‖z‖ ≤ 0), min_eq_right zero_le_one, zero_mul]
    refine ⟨⟨⟨f₀, ?_⟩, ?_⟩, hf₀0, fun z ↦ ?_, fun z hz ↦ ?_, fun z hz1 hzP ↦ ?_⟩
    · exact (continuous_const.min (continuous_const.max (continuous_const.sub continuous_norm))).mul
        (continuous_const.min (continuous_const.max
          (((continuous_const.mul (continuous_infDist_pt _)).div_const ε).sub continuous_const)))
    · refine HasCompactSupport.intro (isCompact_closedBall 0 2) fun z hz ↦ hf₀0 z ?_
      rwa [mem_closedBall, dist_zero_right, not_le] at hz
    · exact mul_nonneg (le_min zero_le_one (le_max_left _ _)) (le_min zero_le_one (le_max_left _ _))
    · change f₀ z = 0
      simp only [f₀, infDist_zero_of_mem hz, mul_zero, zero_div, zero_sub,
        max_eq_left (by norm_num : (-1 : ℝ) ≤ 0), min_eq_right zero_le_one]
    · change f₀ z = 1
      have h2 : 1 ≤ 2 * infDist z (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) / ε - 1 := by
        rw [le_sub_iff_add_le, le_div_iff₀ hε]
        linarith
      simp only [f₀]
      rw [min_eq_left (le_max_of_le_right (by linarith)), min_eq_left (le_max_of_le_right h2),
        one_mul]
  have hlim := hc f
  rw [setIntegral_eq_zero_of_forall_eq_zero hfP, mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    exact mul_nonneg (inv_nonneg.2 (pow_nonneg hρ.le n)) measureReal_nonneg
  · filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (pow_nonneg hρ.le n))
    have hmeas : MeasurableSet
        (closedBall x ρ \ {y | infDist (y - x) (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) < ε * ρ}) :=
      measurableSet_closedBall.diff (isOpen_lt
        ((continuous_infDist_pt _).comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
    have hsupp : HasCompactSupport fun y ↦ f (ρ⁻¹ • (y - x)) := by
      refine HasCompactSupport.intro (isCompact_closedBall x (2 * ρ)) fun y hy ↦ hf0 _ ?_
      rw [mem_closedBall, dist_eq_norm, not_le] at hy
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, lt_inv_mul_iff₀ hρ]
      linarith
    have hint : Integrable (fun y ↦ f (ρ⁻¹ • (y - x))) μ :=
      (f.continuous.comp (by fun_prop)).integrable_of_hasCompactSupport hsupp
    rw [← integral_indicator_one hmeas]
    refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦ ?_) hint
      (Eventually.of_forall fun y ↦ ?_)
    · exact indicator_nonneg (fun _ _ ↦ zero_le_one) y
    · by_cases hy : y ∈ closedBall x ρ \ {y | infDist (y - x) (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) < ε * ρ}
      · rw [indicator_of_mem hy, Pi.one_apply]
        obtain ⟨hyB, hyP⟩ := hy
        rw [mem_closedBall, dist_eq_norm] at hyB
        replace hyP : ε * ρ ≤ infDist (y - x) (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) := not_lt.1 hyP
        refine (hf1 _ ?_ ?_).ge
        · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, inv_mul_le_iff₀ hρ]
          linarith
        · refine (le_infDist ⟨0, P.zero_mem⟩).2 fun w hw ↦ ?_
          have h1 := infDist_le_dist_of_mem (x := y - x) (P.smul_mem ρ hw)
          have h2 : y - x - ρ • w = ρ • (ρ⁻¹ • (y - x) - w) := by
            rw [smul_sub, smul_inv_smul₀ hρ.ne']
          rw [dist_eq_norm, h2, norm_smul, Real.norm_eq_abs, abs_of_pos hρ] at h1
          rw [dist_eq_norm]
          exact le_of_mul_le_mul_left (by linarith) hρ
      · rw [indicator_of_notMem hy]
        exact hfn _

private theorem support_flatness : ∀ (μ : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))
    (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (x : EuclideanSpace ℝ (Fin (n + ℓ))) (P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))) (a ρ₀ : ℝ),
    IsFiniteMeasureOnCompacts μ → 0 < a → 0 < ρ₀ →
    (∀ ζ ∈ S ∩ closedBall x ρ₀, ∀ s : ℝ, 0 < s → s ≤ ρ₀ → a * s ^ n ≤ μ.real (closedBall ζ s)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun ρ : ℝ ↦ (ρ ^ n)⁻¹ * μ.real (closedBall x ρ \
      {y | infDist (y - x) (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) < ε * ρ})) (𝓝[>] 0) (𝓝 0)) →
    Tendsto (fun ρ : ℝ ↦ sSup ((fun y ↦ ρ⁻¹ * infDist (y - x) (P : Set (EuclideanSpace ℝ (Fin (n + ℓ))))) ''
      (S ∩ closedBall x ρ))) (𝓝[>] 0) (𝓝 0) := by
  intro μ S x P a ρ₀ hμ ha hρ₀ hlower hdecay
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have hε : 0 < η / 8 := by positivity
  obtain ⟨α, hα, hα4, hαη⟩ : ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 4 ∧ α ≤ η / 8 :=
    ⟨min (η / 8) (1 / 4), lt_min hε (by norm_num), min_le_right _ _, min_le_left _ _⟩
  obtain ⟨ρ₁, hρ₁, hmass⟩ := Metric.tendsto_nhdsWithin_nhds.1 (hdecay (η / 8) hε) (a * α ^ n)
    (mul_pos ha (pow_pos hα n))
  refine ⟨min ρ₀ ρ₁ / 2, half_pos (lt_min hρ₀ hρ₁), fun ρ hρ hρδ ↦ ?_⟩
  have hρ : 0 < ρ := hρ
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hρ] at hρδ
  have h2ρ : 0 < 2 * ρ := by positivity
  have hρρ₀ : 2 * ρ ≤ ρ₀ := by linarith [min_le_left ρ₀ ρ₁]
  have hρρ₁ : 2 * ρ < ρ₁ := by linarith [min_le_right ρ₀ ρ₁]
  have hA : μ.real (closedBall x (2 * ρ) \
      {y | infDist (y - x) (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) < η / 8 * (2 * ρ)}) <
      (2 * ρ) ^ n * (a * α ^ n) := by
    have h : dist (((2 * ρ) ^ n)⁻¹ * μ.real (closedBall x (2 * ρ) \
        {y | infDist (y - x) (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) < η / 8 * (2 * ρ)})) 0 < a * α ^ n :=
      hmass (Set.mem_Ioi.2 h2ρ) (by rwa [dist_zero_right, Real.norm_eq_abs, abs_of_pos h2ρ])
    rw [dist_zero_right, Real.norm_eq_abs] at h
    exact (inv_mul_lt_iff₀ (pow_pos h2ρ n)).1 ((le_abs_self _).trans_lt h)
  have hclaim : ∀ ζ ∈ S ∩ closedBall x ρ,
      infDist (ζ - x) (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) < (η / 8 + α) * (2 * ρ) := by
    rintro ζ ⟨hζS, hζx⟩
    have hζx : dist ζ x ≤ ρ := hζx
    refine not_le.1 fun hcon ↦ ?_
    have hαρ : α * (2 * ρ) ≤ 1 / 4 * (2 * ρ) := mul_le_mul_of_nonneg_right hα4 h2ρ.le
    have hsub : closedBall ζ (α * (2 * ρ)) ⊆ closedBall x (2 * ρ) \
        {y | infDist (y - x) (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) < η / 8 * (2 * ρ)} := by
      intro y hy
      have hy : dist y ζ ≤ α * (2 * ρ) := hy
      refine ⟨?_, fun hlt ↦ ?_⟩
      · change dist y x ≤ 2 * ρ
        linarith [dist_triangle y ζ x]
      · have hlt : infDist (y - x) (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) < η / 8 * (2 * ρ) := hlt
        have hlip : infDist (ζ - x) (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤
            infDist (y - x) (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) + dist (ζ - x) (y - x) :=
          infDist_le_infDist_add_dist
        rw [dist_sub_right, dist_comm] at hlip
        linarith
    have hfin : μ (closedBall x (2 * ρ) \
        {y | infDist (y - x) (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) < η / 8 * (2 * ρ)}) ≠ ⊤ :=
      ((measure_mono Set.sdiff_subset).trans_lt measure_closedBall_lt_top).ne
    have hle := measureReal_mono hsub hfin
    have hlow := hlower ζ ⟨hζS, show dist ζ x ≤ ρ₀ by linarith⟩ (α * (2 * ρ))
      (mul_pos hα h2ρ) (by linarith)
    rw [mul_pow] at hlow
    linarith
  have hnn : 0 ≤ sSup ((fun y ↦ ρ⁻¹ * infDist (y - x) (P : Set (EuclideanSpace ℝ (Fin (n + ℓ))))) ''
      (S ∩ closedBall x ρ)) := by
    refine Real.sSup_nonneg ?_
    rintro _ ⟨y, -, rfl⟩
    exact mul_nonneg (inv_nonneg.2 hρ.le) infDist_nonneg
  have hup : sSup ((fun y ↦ ρ⁻¹ * infDist (y - x) (P : Set (EuclideanSpace ℝ (Fin (n + ℓ))))) ''
      (S ∩ closedBall x ρ)) ≤ η / 2 := by
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨y, hy, rfl⟩
    change ρ⁻¹ * infDist (y - x) (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ η / 2
    rw [inv_mul_le_iff₀ hρ]
    have := hclaim y hy
    have hαρ : α * ρ ≤ η / 8 * ρ := mul_le_mul_of_nonneg_right hαη hρ.le
    linarith
  change dist (sSup ((fun y ↦ ρ⁻¹ * infDist (y - x) (P : Set (EuclideanSpace ℝ (Fin (n + ℓ))))) ''
    (S ∩ closedBall x ρ))) 0 < η
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hnn]
  linarith

namespace Varifold

theorem RectifiableVarifold.tendsto_support_height_of_approxTangent
    (V : RectifiableVarifold (E := EuclideanSpace ℝ (Fin (n + ℓ))) n) (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {H : EuclideanSpace ℝ (Fin (n + ℓ)) →
      EuclideanSpace ℝ (Fin (n + ℓ))} {p : ℝ} {x : EuclideanSpace ℝ (Fin (n + ℓ))}
    {T : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hU : IsOpen U) (hH : V.toVarifold.hasGeneralizedMeanCurvatureIn U H) (hp : (n : ℝ) < p)
    (hLp : ∀ K, IsCompact K → K ⊆ U → MemLp H (ENNReal.ofReal p) (V.weight.restrict K))
    (hmult : (V.restrictOpen hU).hasMultiplicityGE 1)
    (hx : x ∈ U)
    (hT : ∃ c : ℝ, 0 < c ∧ ∀ f : C_c(EuclideanSpace ℝ (Fin (n + ℓ)), ℝ),
      Tendsto (fun t : ℝ ↦ (t ^ n)⁻¹ * ∫ y, f (t⁻¹ • (y - x)) ∂V.weight) (𝓝[>] 0)
        (𝓝 (c * ∫ y in (T : Set (EuclideanSpace ℝ (Fin (n + ℓ)))), f y ∂μHE[n]))) :
    Tendsto (fun ρ : ℝ ↦ sSup ((fun y ↦ ρ⁻¹ * infDist (y - x)
      (T : Set (EuclideanSpace ℝ (Fin (n + ℓ))))) '' (V.support ∩ closedBall x ρ)))
      (𝓝[>] 0) (𝓝 0) := by
  have hfin : IsFiniteMeasureOnCompacts V.weight := inferInstance
  obtain ⟨ρ₀, hρ₀, hlower⟩ :=
    uniform_lower_density V hn hU hH hp hLp hmult hx
  have hω : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  obtain ⟨c, -, hc⟩ := hT
  exact support_flatness V.weight V.support x T (euclideanUnitBallVolume n / 2) ρ₀
    hfin (half_pos hω) hρ₀ hlower fun ε hε ↦ off_plane_mass_decay V.weight x T ε c hc hε

end Varifold

end

end DifferentialGeometry.Analysis.GeometricMeasure
