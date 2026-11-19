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

private theorem le_monotone_quantity_of_eventually_le (n : ℕ) {α ω R Λ : ℝ} {m F : ℝ → ℝ}
    (hα : 0 < α) (hω : 0 < ω)
    (hF : ∀ u : ℝ, 0 < u → u ≤ R → |F u - 1| ≤ Λ * (u / R) ^ α)
    (hmono : ∀ u t : ℝ, 0 < u → u ≤ t → t ≤ R →
      F u * (m u / u ^ n) + (F u - 1) ≤ F t * (m t / t ^ n) + (F t - 1))
    (hlow : ∀ ε : ℝ, 0 < ε → ∀ᶠ u in 𝓝[>] (0 : ℝ), (1 - ε) * (ω * u ^ n) ≤ m u)
    {t : ℝ} (ht : 0 < t) (htR : t ≤ R) : ω ≤ F t * (m t / t ^ n) + (F t - 1) := by
  have hlim : Tendsto (fun u : ℝ => Λ * (u / R) ^ α) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun u : ℝ => Λ * (u / R) ^ α) 0 :=
      continuousAt_const.mul ((continuousAt_id.div_const R).rpow_const (Or.inr hα.le))
    have h := hc.tendsto
    simp only [zero_div, Real.zero_rpow hα.ne', mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine not_lt.mp fun hcon => ?_
  obtain ⟨η, hη0, hη2, hηd⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
      η * (2 * (2 * ω + 1)) ≤ ω - (F t * (m t / t ^ n) + (F t - 1)) := by
    refine ⟨min (1 / 2) ((ω - (F t * (m t / t ^ n) + (F t - 1))) / (2 * (2 * ω + 1))),
      lt_min (by norm_num) (div_pos (sub_pos.mpr hcon) (by positivity)), min_le_left _ _, ?_⟩
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  have hsmall : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo 0 t := Ioo_mem_nhdsGT ht
  obtain ⟨u, ⟨hu0, hut⟩, huΛ, hum⟩ :=
    (hsmall.and ((hlim.eventually (gt_mem_nhds hη0)).and (hlow η hη0))).exists
  have hFu : 1 - η < F u := by
    have h := (abs_lt.mp ((hF u hu0 (hut.le.trans htR)).trans_lt huΛ)).1
    linarith
  have hmu : (1 - η) * ω ≤ m u / u ^ n := by
    rw [le_div_iff₀ (pow_pos hu0 n)]
    linarith
  have hprod : (1 - η) * ((1 - η) * ω) ≤ F u * (m u / u ^ n) :=
    mul_le_mul hFu.le hmu (mul_nonneg (by linarith) hω.le) (by linarith)
  have hmon := hmono u t hu0 hut.le htR
  linarith [mul_nonneg (sq_nonneg η) hω.le]

private theorem norm_add_le_of_closedBall_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {y : E} {R ρ : ℝ} (hR : 0 ≤ R)
    (h : closedBall y R ⊆ closedBall 0 ρ) : ‖y‖ + R ≤ ρ := by
  obtain ⟨v, hv1, hyv⟩ : ∃ v : E, ‖v‖ = 1 ∧ y = ‖y‖ • v := by
    by_cases hy : y = 0
    · obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
      exact ⟨u, hu, by simp [hy]⟩
    · refine ⟨‖y‖⁻¹ • y, ?_, by rw [smul_inv_smul₀ (norm_ne_zero_iff.2 hy)]⟩
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
  have hz : y + R • v ∈ closedBall (0 : E) ρ := h (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hv1, mul_one,
      Real.norm_of_nonneg hR])
  rw [mem_closedBall, dist_zero_right] at hz
  have hyR : y + R • v = (‖y‖ + R) • v := by
    rw [add_smul, ← hyv]
  rwa [hyR, norm_smul, hv1, mul_one, Real.norm_of_nonneg (by positivity)] at hz

namespace Varifold

theorem annular_monotonicity_of_allardHypotheses {n ℓ : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {V : Varifold n U}
    {H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))} {p δ ρ Λ : ℝ}
    (hn : 1 ≤ n) (hp : (n : ℝ) < p) (hδ : 0 < δ) (hA : V.allardHypotheses H p δ ρ)
    (hΛ : 4 * p * δ / (p - n) ≤ Λ) (hΛ1 : Λ ≤ 1) {y : EuclideanSpace ℝ (Fin (n + ℓ))} {R : ℝ}
    (hR : 0 < R) (hyR : closedBall y R ⊆ closedBall 0 ρ) {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hrR : r < R) :
    V.weight.real (closedBall y s) / s ^ n ≤
        Real.exp (2 * Λ) * (V.weight.real (closedBall y r) / r ^ n) + 2 * Real.exp Λ * Λ ∧
      V.weight.real (closedBall y r) / r ^ n ≤
        Real.exp (2 * Λ) * (V.weight.real (closedBall y s) / s ^ n) + 2 * Real.exp Λ * Λ +
          Real.exp (2 * Λ) * ∫ z in (closedBall y r \ closedBall y s) ×ˢ
              (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))),
            ‖z.2.normalProjection (z.1 - y)‖ ^ 2 / ‖z.1 - y‖ ^ (n + 2) ∂V.toMeasure ∧
      (y ∈ V.supportInDomain → Real.exp (-Λ) * (euclideanUnitBallVolume n - Λ) ≤
        V.weight.real (closedBall y s) / s ^ n) := by
  have hA0 := hA
  obtain ⟨hρ, hH, ⟨M, θ, hVM, -⟩, -, hball0, -, hK0⟩ := hA0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : 0 < p := hn'.trans hp
  have hpn : 0 < p - n := sub_pos.2 hp
  have : Nontrivial (EuclideanSpace ℝ (Fin (n + ℓ))) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hyRρ : ‖y‖ + R ≤ ρ := norm_add_le_of_closedBall_subset hR.le hyR
  have hBU : closedBall y R ⊆ U := hyR.trans hball0
  have hI0 : ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) ρ, ‖H x‖ₑ ^ p ∂V.weight <
      ⊤ := by
    have h1 : V.scaledLpNorm H p 0 ρ < ⊤ := lt_of_le_of_lt hK0 ENNReal.ofReal_lt_top
    unfold Varifold.scaledLpNorm at h1
    have h2 := (ENNReal.rpow_lt_top_iff_of_pos (by positivity : (0 : ℝ) < 1 / p)).mp h1
    have ha : ENNReal.ofReal ρ ^ (p - n) ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hρ) ENNReal.ofReal_ne_top).ne'
    rcases ENNReal.mul_lt_top_iff.mp h2 with h | h | h
    · exact h.2
    · exact absurd h ha
    · rw [h]
      exact ENNReal.zero_lt_top
  have hIR : ∫⁻ x in closedBall y R, ‖H x‖ₑ ^ p ∂V.weight < ⊤ :=
    lt_of_le_of_lt (lintegral_mono_set hyR) hI0
  have hκΛ : δ ≤ (p - n) / (4 * p) * Λ := by
    have h1 : 4 * p * δ ≤ Λ * (p - n) := (div_le_iff₀ hpn).1 hΛ
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hr : 0 < r := hs.trans_le hsr
  have hKr : V.scaledLpNorm H p y r ≤ ENNReal.ofReal ((p - n) / (4 * p) * Λ) := by
    have hKmono : V.scaledLpNorm H p y r ≤ V.scaledLpNorm H p 0 ρ := by
      unfold Varifold.scaledLpNorm
      apply ENNReal.rpow_le_rpow _ (by positivity)
      exact mul_le_mul'
        (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith [norm_nonneg y]))
          (by linarith))
        (lintegral_mono_set ((closedBall_subset_closedBall hrR.le).trans hyR))
    exact hKmono.trans (hK0.trans (ENNReal.ofReal_le_ofReal hκΛ))
  obtain ⟨P, hPm, -, hVP⟩ := hVM.exists_aemeasurable_toMeasure_eq_map
  obtain ⟨F, G, hF, hG⟩ := lp_monotonicity hPm hVP hH hn hp hr hrR hΛ0 hBU hIR hKr
  have hrpow : ∀ u : ℝ, 0 < u → u ≤ r → (u / r) ^ (1 - (n : ℝ) / p) ≤ 1 := fun u hu hur =>
    Real.rpow_le_one (div_nonneg hu.le hr.le) ((div_le_one hr).2 hur)
      (by rw [sub_nonneg, div_le_one hp0]; exact hp.le)
  have hF1 : ∀ u : ℝ, 0 < u → u ≤ r → |F u - 1| ≤ Λ := fun u hu hur =>
    ((hF u hu hur).2.2.2 hΛ1).trans (mul_le_of_le_one_right hΛ0.le (hrpow u hu hur))
  set I := ∫ z in (closedBall y r \ closedBall y s) ×ˢ
      (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))),
    ‖z.2.normalProjection (z.1 - y)‖ ^ 2 / ‖z.1 - y‖ ^ (n + 2) ∂V.toMeasure with hI_def
  have hI : 0 ≤ I := integral_nonneg fun z => by positivity
  obtain ⟨hG1, hG2, -, hid⟩ := hG s r hs hsr le_rfl
  set a := V.weight.real (closedBall y s) / s ^ n with ha_def
  set b := V.weight.real (closedBall y r) / r ^ n with hb_def
  have ha : 0 ≤ a := div_nonneg measureReal_nonneg (pow_pos hs n).le
  have hb : 0 ≤ b := div_nonneg measureReal_nonneg (pow_pos hr n).le
  have hid' : F r * b + (F r - 1) - (F s * a + (F s - 1)) = G s r * I := by
    simp only [ha_def, hb_def, measureReal_def]
    exact hid
  obtain ⟨hFs0, hFs1, -⟩ := hF s hs hsr
  obtain ⟨hFr0, hFr1, -⟩ := hF r hr le_rfl
  have hFs := abs_le.mp (hF1 s hs hsr)
  have hFr := abs_le.mp (hF1 r hr le_rfl)
  have hGI0 : 0 ≤ G s r * I := mul_nonneg ((Real.exp_pos _).le.trans hG1) hI
  have hGI : G s r * I ≤ Real.exp Λ * I := mul_le_mul_of_nonneg_right hG2 hI
  have hE : Real.exp Λ * Real.exp (-Λ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hE2 : Real.exp (2 * Λ) = Real.exp Λ * Real.exp Λ := by
    rw [← Real.exp_add]
    ring_nf
  have hsa := mul_le_mul_of_nonneg_right hFs0 ha
  have hsa' := mul_le_mul_of_nonneg_right hFs1 ha
  have hrb := mul_le_mul_of_nonneg_right hFr0 hb
  have hrb' := mul_le_mul_of_nonneg_right hFr1 hb
  refine ⟨?_, ?_, fun hy => ?_⟩
  · have h1 : Real.exp (-Λ) * a ≤ Real.exp Λ * b + 2 * Λ := by linarith
    calc a = Real.exp Λ * (Real.exp (-Λ) * a) := by rw [← mul_assoc, hE, one_mul]
      _ ≤ Real.exp Λ * (Real.exp Λ * b + 2 * Λ) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (2 * Λ) * b + 2 * Real.exp Λ * Λ := by rw [hE2]; ring
  · have h1 : Real.exp (-Λ) * b ≤ Real.exp Λ * a + 2 * Λ + Real.exp Λ * I := by linarith
    calc b = Real.exp Λ * (Real.exp (-Λ) * b) := by rw [← mul_assoc, hE, one_mul]
      _ ≤ Real.exp Λ * (Real.exp Λ * a + 2 * Λ + Real.exp Λ * I) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (2 * Λ) * a + 2 * Real.exp Λ * Λ + Real.exp (2 * Λ) * I := by
          rw [hE2]; ring
  · have hyball : y ∈ V.supportInDomain ∩ ball 0 ρ :=
      ⟨hy, mem_ball_zero_iff.2 (by linarith)⟩
    have hlow : ∀ ε : ℝ, 0 < ε → ∀ᶠ u in 𝓝[>] (0 : ℝ),
        (1 - ε) * (euclideanUnitBallVolume n * u ^ n) ≤ V.weight.real (closedBall y u) := by
      intro ε hε
      filter_upwards [eventually_le_weight_closedBall_of_allardHypotheses hn hp hA hyball hε,
        Ioo_mem_nhdsGT hR] with u hu hu'
      have hfin : V.weight (closedBall y u) ≠ ∞ :=
        V.weight_finite_on_compact _ (isCompact_closedBall y u)
          ((closedBall_subset_closedBall hu'.2.le).trans hBU)
      rw [measureReal_def]
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 hu
    have hmono : ∀ u t : ℝ, 0 < u → u ≤ t → t ≤ r →
        F u * (V.weight.real (closedBall y u) / u ^ n) + (F u - 1) ≤
          F t * (V.weight.real (closedBall y t) / t ^ n) + (F t - 1) := by
      intro u t hu hut htr
      obtain ⟨hG1', -, -, hid''⟩ := hG u t hu hut htr
      have hI' : 0 ≤ ∫ z in (closedBall y t \ closedBall y u) ×ˢ
          (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))),
          ‖z.2.normalProjection (z.1 - y)‖ ^ 2 / ‖z.1 - y‖ ^ (n + 2) ∂V.toMeasure :=
        integral_nonneg fun z => by positivity
      have := mul_nonneg ((Real.exp_pos _).le.trans hG1') hI'
      simp only [measureReal_def]
      linarith
    have hres := le_monotone_quantity_of_eventually_le n
      (m := fun u => V.weight.real (closedBall y u)) (F := F)
      (by rw [sub_pos, div_lt_one hp0]; exact hp) (euclideanUnitBallVolume_pos n)
      (fun u hu hur => (hF u hu hur).2.2.2 hΛ1) hmono hlow hs hsr
    have hkey : euclideanUnitBallVolume n - Λ ≤ Real.exp Λ * a := by
      change euclideanUnitBallVolume n ≤ F s * a + (F s - 1) at hres
      linarith
    calc Real.exp (-Λ) * (euclideanUnitBallVolume n - Λ)
        ≤ Real.exp (-Λ) * (Real.exp Λ * a) :=
          mul_le_mul_of_nonneg_left hkey (Real.exp_pos _).le
      _ = a := by rw [← mul_assoc, mul_comm (Real.exp (-Λ)), hE, one_mul]

end Varifold

end DifferentialGeometry.Analysis.GeometricMeasure
