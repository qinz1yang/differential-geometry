/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Allard.AffineApproximation
public import DifferentialGeometry.Analysis.GeometricMeasure.Monotonicity.LpMonotonicity

@[expose] public section

section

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

end

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.Allard

open Varifold
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

private theorem integrableOn_tilt_of_eq_map {n ℓ : ℕ} {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {V : Varifold n U} {Pv : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hPm : AEMeasurable Pv V.weight) (hVP : V.toMeasure = V.weight.map (fun x ↦ (x, Pv x)))
    (T : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))) {K : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    IntegrableOn (fun x => ((Pv x).starProjection - T.starProjection).hilbertSchmidtInner
      ((Pv x).starProjection - T.starProjection)) K V.weight :=
  (integrableOn_toMeasure_iff_of_eq_map hPm hVP _ K).1 (integrableOn_hilbertSchmidtInner_tilt V hK hKU T)

private theorem finAddEquivProd_symm_sub {n ℓ : ℕ} (a a' : EuclideanSpace ℝ (Fin n))
    (b b' : EuclideanSpace ℝ (Fin ℓ)) :
    EuclideanSpace.finAddEquivProd.symm (a, b) - EuclideanSpace.finAddEquivProd.symm (a', b') =
      EuclideanSpace.finAddEquivProd.symm (a - a', b - b') := by
  rw [← map_sub]
  rfl

private theorem graph_coordinates (n ℓ : ℕ)
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) :
    (∀ (a a' : EuclideanSpace ℝ (Fin n)) (b b' : EuclideanSpace ℝ (Fin ℓ)),
      EuclideanSpace.finAddEquivProd.symm (a, b) - EuclideanSpace.finAddEquivProd.symm (a', b') =
        EuclideanSpace.finAddEquivProd.symm (a - a', b - b')) ∧
    (∀ (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin ℓ)),
      ‖EuclideanSpace.finAddEquivProd.symm (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2) ∧
    (∀ z : EuclideanSpace ℝ (Fin (n + ℓ)), ∃ (a : EuclideanSpace ℝ (Fin n))
      (b : EuclideanSpace ℝ (Fin ℓ)), z = EuclideanSpace.finAddEquivProd.symm (a, b)) ∧
    ∀ (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin ℓ)),
      (rotatedPlane q).starProjection (q (EuclideanSpace.finAddEquivProd.symm (a, b))) =
        q (EuclideanSpace.finAddEquivProd.symm (a, 0)) :=
  ⟨finAddEquivProd_symm_sub, norm_sq_finAddEquivProd_symm,
    fun z => ⟨(EuclideanSpace.finAddEquivProd z).1, (EuclideanSpace.finAddEquivProd z).2,
      by rw [Prod.mk.eta]; exact (EuclideanSpace.finAddEquivProd.symm_apply_apply z).symm⟩,
    starProjection_rotatedPlane_apply q⟩

private theorem norm_le_norm_finAddEquivProd_symm {n ℓ : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin ℓ)) : ‖a‖ ≤ ‖EuclideanSpace.finAddEquivProd.symm (a, b)‖ := by
  have h := norm_sq_finAddEquivProd_symm a b
  have := sq_nonneg ‖b‖
  nlinarith [norm_nonneg a, norm_nonneg (EuclideanSpace.finAddEquivProd.symm (a, b))]

theorem isClosed_image_graphOver_univ_of_lipschitzWith (n ℓ : ℕ)
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) {K : ℝ≥0} (hf : LipschitzWith K f) :
    IsClosed (q '' graphOver f univ) := by
  have hanti : AntilipschitzWith 1
      (fun u : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (u, f u)) := by
    refine AntilipschitzWith.of_le_mul_dist fun u v => ?_
    simp only [NNReal.coe_one, one_mul]
    rw [dist_eq_norm, dist_eq_norm, finAddEquivProd_symm_sub]
    exact norm_le_norm_finAddEquivProd_symm _ _
  have hcont : UniformContinuous
      (fun u : EuclideanSpace ℝ (Fin n) => EuclideanSpace.finAddEquivProd.symm (u, f u)) :=
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := ℓ)).symm.toContinuousLinearMap.uniformContinuous.comp
      (uniformContinuous_id.prodMk hf.uniformContinuous)
  have hclosed : IsClosed (graphOver f univ) := by
    rw [graphOver, image_univ]
    exact hanti.isClosed_range hcont
  have := q.toHomeomorph.isClosedMap _ hclosed
  simpa [LinearIsometryEquiv.coe_toHomeomorph] using this

theorem norm_sub_starProjection_rotatedPlane_le_of_lipschitzWith (n ℓ : ℕ)
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : LipschitzWith (Real.toNNReal ε) f) :
    ∀ x ∈ q '' graphOver f univ, ∀ z ∈ q '' graphOver f univ,
      ‖(x - z) - (rotatedPlane q).starProjection (x - z)‖ ≤ ε * ‖x - z‖ := by
  have hfl : ∀ u v : EuclideanSpace ℝ (Fin n), ‖f u - f v‖ ≤ ε * ‖u - v‖ := by
    intro u v
    have := hf.dist_le_mul u v
    rwa [Real.coe_toNNReal ε hε, dist_eq_norm, dist_eq_norm] at this
  rintro x ⟨_, ⟨u, -, rfl⟩, rfl⟩ z ⟨_, ⟨v, -, rfl⟩, rfl⟩
  have hxz : q (EuclideanSpace.finAddEquivProd.symm (u, f u)) -
      q (EuclideanSpace.finAddEquivProd.symm (v, f v)) =
        q (EuclideanSpace.finAddEquivProd.symm (u - v, f u - f v)) := by
    rw [← map_sub, finAddEquivProd_symm_sub]
  rw [hxz, ← dist_eq_norm, Submodule.dist_starProjection_eq_infDist, infDist_rotatedPlane,
    LinearIsometryEquiv.norm_map]
  exact (hfl u v).trans (mul_le_mul_of_nonneg_left (norm_le_norm_finAddEquivProd_symm _ _) hε)

theorem exists_closest_support_and_weight_ball_eq_zero (n ℓ : ℕ) (U : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
    (V : Varifold n U) (ρ : ℝ) (ζ : EuclideanSpace ℝ (Fin (n + ℓ)))
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + ℓ))) ∈ V.supportInDomain)
    (hB : closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) ρ ⊆ U)
    (hsum : ‖ζ‖ + infDist ζ V.supportInDomain ≤ ρ) :
    ∃ y ∈ V.supportInDomain, dist y ζ = infDist ζ V.supportInDomain ∧
      V.weight (ball ζ (infDist ζ V.supportInDomain)) = 0 := by
  set S := V.weight.support with hS
  have hSc : IsClosed S := Measure.isClosed_support
  have hVS : V.supportInDomain ⊆ S := fun x hx => hx.2
  have hVne : V.supportInDomain.Nonempty := ⟨0, h0⟩
  have hSne : S.Nonempty := hVne.mono hVS
  obtain ⟨y, hyS, hy⟩ := hSc.exists_infDist_eq_dist hSne ζ
  have hle : infDist ζ S ≤ infDist ζ V.supportInDomain := infDist_le_infDist_of_subset hVS hVne
  have hyU : y ∈ U := by
    apply hB
    rw [mem_closedBall, dist_zero_right]
    have : ‖y‖ ≤ ‖ζ‖ + dist ζ y := by
      rw [dist_eq_norm]
      calc ‖y‖ = ‖ζ - (ζ - y)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖ζ‖ + ‖ζ - y‖ := norm_sub_le _ _
    linarith
  have hyV : y ∈ V.supportInDomain := ⟨hyU, hyS⟩
  have hge : infDist ζ V.supportInDomain ≤ dist ζ y := infDist_le_dist_of_mem hyV
  have heq : dist ζ y = infDist ζ V.supportInDomain := le_antisymm (hy ▸ hle) hge
  refine ⟨y, hyV, by rw [dist_comm]; exact heq, ?_⟩
  apply measure_mono_null _ (Measure.measure_compl_support (μ := V.weight))
  intro x hx hxS
  rw [mem_ball] at hx
  have : infDist ζ S ≤ dist ζ x := infDist_le_dist_of_mem hxS
  rw [dist_comm] at hx
  linarith

private theorem euclideanHausdorffMeasure_closedBall_eq : ∀ (n : ℕ), 1 ≤ n → ∀ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 ≤ r → (μHE[n] : Measure (EuclideanSpace ℝ (Fin n))) (closedBall c r) = ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n) := by
  intro n hn c r hr
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have h1 : (volume : Measure (EuclideanSpace ℝ (Fin n))) (ball 0 1) =
      ENNReal.ofReal (euclideanUnitBallVolume n) := by
    rw [← euclidean_volume_unitBall n hn, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, Measure.addHaar_closedBall _ _ hr,
    finrank_euclideanSpace_fin, h1, ← ENNReal.ofReal_mul (by positivity), mul_comm]

private theorem lipschitzWith_rotated_graph_map : ∀ (n ℓ : ℕ) (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)), (∀ x z, ‖f x - f z‖ ≤ ‖x - z‖) → LipschitzWith (NNReal.sqrt 2) (fun x => q ((EuclideanSpace.finAddEquivProd.symm (x, (f x))))) := by
  intro n ℓ q f hf
  have hsq : ∀ (a a' : EuclideanSpace ℝ (Fin n)) (b b' : EuclideanSpace ℝ (Fin ℓ)),
      ‖EuclideanSpace.finAddEquivProd.symm (a, b) - EuclideanSpace.finAddEquivProd.symm (a', b')‖ ^ 2 =
        ‖a - a'‖ ^ 2 + ‖b - b'‖ ^ 2 := by
    intro a a' b b'
    rw [← map_sub, show ((a, b) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ)) - (a', b') =
      (a - a', b - b') from rfl, norm_sq_finAddEquivProd_symm]
  refine LipschitzWith.of_dist_le_mul fun x z => ?_
  rw [LinearIsometryEquiv.dist_map, dist_eq_norm, dist_eq_norm, Real.coe_sqrt,
    NNReal.coe_ofNat]
  have hfxz : ‖f x - f z‖ ^ 2 ≤ ‖x - z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hf x z) 2
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [hsq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

private theorem measure_le_of_vitali_closedBall_bound : ∀ (N : ℕ) (ν Ψ : Measure (EuclideanSpace ℝ (Fin N))) (S W : Set (EuclideanSpace ℝ (Fin N))) (r : EuclideanSpace ℝ (Fin N) → ℝ) (R₀ : ℝ) (M : ℝ≥0∞), (∀ y ∈ S, 0 < r y ∧ r y ≤ R₀ ∧ closedBall y (r y) ⊆ W ∧ ν (S ∩ closedBall y (5 * r y)) ≤ M * Ψ (closedBall y (r y))) → ν S ≤ M * Ψ W := by
  intro N ν Ψ S W r R₀ M h
  obtain ⟨u, huS, hdisj, hcov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall S (fun y => y) r R₀
      (fun y hy => (h y hy).2.1) 5 (by norm_num)
  have hu : u.Countable :=
    (hdisj.mono fun _ => ball_subset_closedBall).countable_of_isOpen (fun _ _ => isOpen_ball)
      fun b hb => nonempty_ball.2 (h b (huS hb)).1
  have hcover : S ⊆ ⋃ b ∈ u, S ∩ closedBall b (5 * r b) := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := hcov a ha
    exact mem_biUnion hb ⟨ha, hab (mem_closedBall_self (h a ha).1.le)⟩
  calc ν S ≤ ν (⋃ b ∈ u, S ∩ closedBall b (5 * r b)) := measure_mono hcover
    _ ≤ ∑' b : u, ν (S ∩ closedBall (b : EuclideanSpace ℝ (Fin N)) (5 * r b)) :=
      measure_biUnion_le ν hu _
    _ ≤ ∑' b : u, M * Ψ (closedBall (b : EuclideanSpace ℝ (Fin N)) (r b)) :=
      ENNReal.tsum_le_tsum fun b => (h b (huS b.2)).2.2.2
    _ = M * ∑' b : u, Ψ (closedBall (b : EuclideanSpace ℝ (Fin N)) (r b)) := ENNReal.tsum_mul_left
    _ = M * Ψ (⋃ b ∈ u, closedBall b (r b)) := by
      rw [measure_biUnion hu hdisj fun b _ => measurableSet_closedBall]
    _ ≤ M * Ψ W := by
      gcongr
      exact iUnion₂_subset fun b hb => (h b (huS hb)).2.2.1

private theorem euclideanHausdorffMeasure_rotated_graphOver_le : ∀ (n ℓ : ℕ), 1 ≤ n → ∀ (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)), (∀ x z, ‖f x - f z‖ ≤ ‖x - z‖) → ∀ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 ≤ r → (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (q '' graphOver f (closedBall c r)) ≤ ENNReal.ofReal (2 ^ ((n : ℝ) / 2) * euclideanUnitBallVolume n * r ^ n) := by
  intro n ℓ hn q f hf c r hr
  have hsqrt : ((NNReal.sqrt 2 : ℝ≥0) : ℝ≥0∞) ^ n = ENNReal.ofReal (2 ^ ((n : ℝ) / 2)) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt, NNReal.coe_ofNat,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2), Real.sqrt_eq_rpow,
      ← Real.rpow_mul_natCast zero_le_two, one_div_mul_eq_div]
  rw [graphOver, Set.image_image]
  refine (LipschitzOnWith.euclideanHausdorffMeasure_image_le n
    (lipschitzWith_rotated_graph_map n ℓ q f hf).lipschitzOnWith).trans_eq ?_
  rw [euclideanHausdorffMeasure_closedBall_eq n hn c r hr, hsqrt, mul_assoc,
    ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]

theorem weight_closedBall_bounds_of_allardHypotheses (n ℓ : ℕ) (hn : 1 ≤ n) (p : ℝ)
    (hp : (n : ℝ) < p) : ∃ δP : ℝ, 0 < δP ∧ δP ≤ 1 / 8 ∧
      ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U)
        (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (δ ρ : ℝ),
        0 < δ → δ ≤ δP → V.allardHypotheses H p δ ρ →
        ∀ y : EuclideanSpace ℝ (Fin (n + ℓ)), ‖y‖ ≤ 3 * (δ * ρ) → ∀ s : ℝ, 0 < s → s ≤ ρ / 2 →
          V.weight (closedBall y s) ≤ ENNReal.ofReal (2 * euclideanUnitBallVolume n * s ^ n) ∧
          (y ∈ V.supportInDomain →
            ENNReal.ofReal (euclideanUnitBallVolume n * s ^ n / 2) ≤ V.weight (closedBall y s)) := by
  obtain ⟨δP, CP, hδP, hδP8, hCP, hCPδP, hdens⟩ := exists_density_bounds_of_allardHypotheses hn hp
  refine ⟨δP, hδP, hδP8, ?_⟩
  intro U V H δ ρ hδ hδP' hA y hy s hs hsρ
  have hCPδ : CP * δ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hδP' hCP.le).trans hCPδP
  have hy' : ‖y‖ ≤ 3 * δ * ρ := by rw [mul_assoc]; exact hy
  obtain ⟨h1, h2⟩ := hdens ℓ U V H δ ρ hδ hδP' hA y hy' s hs hsρ
  have hω := euclideanUnitBallVolume_pos n
  have : 0 ≤ euclideanUnitBallVolume n * s ^ n := by positivity
  refine ⟨h1.trans (ENNReal.ofReal_le_ofReal (by nlinarith)), fun hyV =>
    (ENNReal.ofReal_le_ofReal ?_).trans (h2 hyV).1⟩
  nlinarith

theorem exists_lipschitz_extension_of_norm_le (n ℓ : ℕ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (M R₀ : ℝ) (hM : 0 ≤ M) (hR : 0 ≤ R₀)
    (hg : ∀ x ∈ A, ∀ z ∈ A, ‖g x - g z‖ ≤ M * ‖x - z‖) (hgb : ∀ x ∈ A, ‖g x‖ ≤ R₀) :
    ∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ), (∀ x ∈ A, f x = g x) ∧
      (∀ x z, ‖f x - f z‖ ≤ Real.sqrt ℓ * M * ‖x - z‖) ∧ ∀ x, ‖f x‖ ≤ R₀ := by
  obtain ⟨h, hhA, hhL⟩ : ∃ h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ),
      (∀ x ∈ A, h x = g x) ∧ ∀ x z, ‖h x - h z‖ ≤ Real.sqrt ℓ * M * ‖x - z‖ := by
    have hj : ∀ j : Fin ℓ, LipschitzOnWith (Real.toNNReal M) (fun x => g x j) A := by
      intro j
      refine LipschitzOnWith.of_dist_le_mul fun x hx z hz => ?_
      rw [Real.coe_toNNReal _ hM, Real.dist_eq, dist_eq_norm]
      calc |g x j - g z j| = ‖(g x - g z) j‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖g x - g z‖ := PiLp.norm_apply_le _ _
        _ ≤ M * ‖x - z‖ := hg x hx z hz
    choose H hHL hHeq using fun j => (hj j).extend_real
    refine ⟨fun x => WithLp.toLp 2 (fun j => H j x), ?_, ?_⟩
    · intro x hx
      ext j
      simp [(hHeq j hx).symm]
    · intro x z
      have hcoord : ∀ j, |H j x - H j z| ≤ M * ‖x - z‖ := by
        intro j
        have := (hHL j).dist_le_mul x z
        rwa [Real.coe_toNNReal _ hM, Real.dist_eq, dist_eq_norm] at this
      have hsq : ‖(WithLp.toLp 2 (fun j => H j x) : EuclideanSpace ℝ (Fin ℓ)) - WithLp.toLp 2 (fun j => H j z)‖ ^ 2
          ≤ (ℓ : ℝ) * (M * ‖x - z‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ j : Fin ℓ,
              ‖((WithLp.toLp 2 (fun j => H j x) : EuclideanSpace ℝ (Fin ℓ)) - WithLp.toLp 2 (fun j => H j z)) j‖ ^ 2
            ≤ ∑ _j : Fin ℓ, (M * ‖x - z‖) ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              simp only [PiLp.sub_apply, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
          _ = (ℓ : ℝ) * (M * ‖x - z‖) ^ 2 := by simp
      have hnn : 0 ≤ Real.sqrt ℓ * M * ‖x - z‖ := by positivity
      have e : (Real.sqrt ℓ * M * ‖x - z‖) ^ 2 = (ℓ : ℝ) * (M * ‖x - z‖) ^ 2 := by
        rw [mul_assoc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hnn two_ne_zero).mp (by rw [e]; exact hsq)
  obtain ⟨P, hPfix, hPL, hPb⟩ : ∃ P : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin ℓ),
      (∀ v, ‖v‖ ≤ R₀ → P v = v) ∧ (∀ v w, ‖P v - P w‖ ≤ ‖v - w‖) ∧ ∀ v, ‖P v‖ ≤ R₀ := by
    let P : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin ℓ) := fun v => if ‖v‖ ≤ R₀ then v else (R₀ / ‖v‖) • v
    have hPb : ∀ v, ‖P v‖ ≤ R₀ := by
      intro v
      by_cases hv : ‖v‖ ≤ R₀
      · simp [P, hv]
      · have hpos : 0 < ‖v‖ := lt_of_le_of_lt hR (not_le.mp hv)
        simp only [P, hv, ite_false, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg hR,
          abs_norm]
        rw [div_mul_cancel₀ _ hpos.ne']
    have hvar : ∀ v w : EuclideanSpace ℝ (Fin ℓ), ‖w‖ ≤ R₀ → inner ℝ (v - P v) (w - P v) ≤ 0 := by
      intro v w hw
      by_cases hv : ‖v‖ ≤ R₀
      · simp [P, hv]
      · have hpos : 0 < ‖v‖ := lt_of_le_of_lt hR (not_le.mp hv)
        have hPv : P v = (R₀ / ‖v‖) • v := by simp [P, hv]
        rw [hPv]
        have e1 : v - (R₀ / ‖v‖) • v = (1 - R₀ / ‖v‖) • v := by rw [sub_smul, one_smul]
        rw [e1, inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        have hcs : inner ℝ v w ≤ ‖v‖ * ‖w‖ := real_inner_le_norm v w
        have ht1 : R₀ / ‖v‖ < 1 := (div_lt_one hpos).mpr (not_le.mp hv)
        have e2 : R₀ / ‖v‖ * ‖v‖ ^ 2 = R₀ * ‖v‖ := by field_simp
        simp only [RCLike.conj_to_real]
        rw [e2]
        have h3 : inner ℝ v w - R₀ * ‖v‖ ≤ 0 := by nlinarith [norm_nonneg v]
        have h4 : 0 ≤ 1 - R₀ / ‖v‖ := by linarith
        exact mul_nonpos_of_nonneg_of_nonpos h4 h3
    refine ⟨P, fun v hv => by simp [P, hv], ?_, hPb⟩
    intro v w
    have h1 := hvar v (P w) (hPb w)
    have h2 := hvar w (P v) (hPb v)
    have key : ‖P v - P w‖ ^ 2 ≤ inner ℝ (v - w) (P v - P w) := by
      have e : inner ℝ (v - P v) (P w - P v) + inner ℝ (w - P w) (P v - P w)
          = ‖P v - P w‖ ^ 2 - inner ℝ (v - w) (P v - P w) := by
        rw [← real_inner_self_eq_norm_sq]
        have : P w - P v = -(P v - P w) := by abel
        rw [this, inner_neg_right]
        simp only [inner_sub_left, inner_sub_right]
        ring
      linarith
    have hcs := real_inner_le_norm (v - w) (P v - P w)
    rcases (norm_nonneg (P v - P w)).eq_or_lt with h0 | hpos
    · rw [← h0]; exact norm_nonneg _
    · nlinarith
  refine ⟨fun x => P (h x), fun x hx => ?_, fun x z => (hPL _ _).trans (hhL x z), fun x => hPb _⟩
  change P (h x) = g x
  rw [hhA x hx]
  exact hPfix _ (hgb x hx)

private theorem weight_badTiltSet_le : ∀ (n ℓ : ℕ), 1 ≤ n → ∀ p : ℝ, (n : ℝ) < p →
    ∃ δ₀ C₀ : ℝ, 0 < δ₀ ∧ 0 ≤ C₀ ∧ ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
    (V : Varifold n U) (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (δ ρ : ℝ), 0 < δ → δ ≤ δ₀ →
    V.allardHypotheses H p δ ρ → ∀ Pv : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))), AEMeasurable Pv V.weight → V.toMeasure = V.weight.map (fun x ↦ (x, Pv x)) → ∀ (T : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))) (b : ℝ), 0 < b →
    V.weight (closedBall 0 (3 * (δ * ρ) / 4) \ {y | y ∈ V.supportInDomain ∧ ∀ s : ℝ, 0 < s →
      s ≤ δ * ρ / 2 → ∫ x in closedBall y (s / 2),
        ((Pv x).starProjection - T.starProjection).hilbertSchmidtInner ((Pv x).starProjection - T.starProjection) ∂V.weight ≤ b * s ^ n}) ≤
    ENNReal.ofReal (C₀ / b * ∫ x in closedBall 0 (δ * ρ),
      ((Pv x).starProjection - T.starProjection).hilbertSchmidtInner ((Pv x).starProjection - T.starProjection) ∂V.weight) := by
  intro n ℓ hn p hp
  obtain ⟨δP, hδP, hδP8, hPD⟩ := weight_closedBall_bounds_of_allardHypotheses n ℓ hn p hp
  have hω : 0 ≤ euclideanUnitBallVolume n :=
    (euclideanUnitBallVolume_pos n).le
  have hC₀ : 0 ≤ 2 * euclideanUnitBallVolume n * (5 / 2 : ℝ) ^ n := by positivity
  refine ⟨δP, 2 * euclideanUnitBallVolume n * (5 / 2) ^ n, hδP, hC₀, ?_⟩
  intro U V H δ ρ hδ hδδ hA Pv hPm hVP T b hb
  have hρ : 0 < ρ := hA.1
  have hBU : closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) ρ ⊆ U := hA.2.2.2.2.1
  have hδρ : 0 < δ * ρ := mul_pos hδ hρ
  have hδρ8 : δ * ρ ≤ ρ / 8 := by nlinarith [hδδ.trans hδP8]
  have hCb : 0 ≤ 2 * euclideanUnitBallVolume n * (5 / 2 : ℝ) ^ n / b := div_nonneg hC₀ hb.le
  have hWU : closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (δ * ρ) ⊆ U :=
    (closedBall_subset_closedBall (by linarith)).trans hBU
  have hint : IntegrableOn (fun x => ((Pv x).starProjection - T.starProjection).hilbertSchmidtInner ((Pv x).starProjection - T.starProjection))
      (closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (δ * ρ)) V.weight :=
    integrableOn_tilt_of_eq_map hPm hVP T (isCompact_closedBall _ _) hWU
  have hΨ : ∀ B : Set (EuclideanSpace ℝ (Fin (n + ℓ))), MeasurableSet B → B ⊆ closedBall 0 (δ * ρ) →
      V.weight.withDensity (fun x => ENNReal.ofReal (((Pv x).starProjection - T.starProjection).hilbertSchmidtInner ((Pv x).starProjection - T.starProjection)))
        B = ENNReal.ofReal (∫ x in B, ((Pv x).starProjection - T.starProjection).hilbertSchmidtInner ((Pv x).starProjection - T.starProjection) ∂V.weight) := by
    intro B hB hBW
    rw [withDensity_apply _ hB, ofReal_integral_eq_lintegral_ofReal (hint.mono_set hBW)
      (Eventually.of_forall fun x => hilbertSchmidtInner_self_nonneg _)]
  obtain ⟨S, hS⟩ : ∃ S : Set (EuclideanSpace ℝ (Fin (n + ℓ))), S = {y | y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (3 * (δ * ρ) / 4) ∧
      ∃ s : ℝ, 0 < s ∧ s ≤ δ * ρ / 2 ∧ b * s ^ n <
        ∫ x in closedBall y (s / 2), ((Pv x).starProjection - T.starProjection).hilbertSchmidtInner ((Pv x).starProjection - T.starProjection) ∂V.weight} :=
    ⟨_, rfl⟩
  have hrad : ∀ y, ∃ s : ℝ, y ∈ S → 0 < s ∧ s ≤ δ * ρ / 2 ∧ b * s ^ n <
      ∫ x in closedBall y (s / 2), ((Pv x).starProjection - T.starProjection).hilbertSchmidtInner ((Pv x).starProjection - T.starProjection) ∂V.weight := by
    intro y
    by_cases hy : y ∈ S
    · rw [hS] at hy
      obtain ⟨-, s, hs⟩ := hy
      exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose s hs using hrad
  have hvit := measure_le_of_vitali_closedBall_bound (n + ℓ) V.weight
    (V.weight.withDensity fun x => ENNReal.ofReal (((Pv x).starProjection - T.starProjection).hilbertSchmidtInner ((Pv x).starProjection - T.starProjection)))
    S (closedBall 0 (δ * ρ)) (fun y => s y / 2) (δ * ρ / 4)
    (ENNReal.ofReal (2 * euclideanUnitBallVolume n * (5 / 2) ^ n / b)) (fun y hy => by
      have hy0 : dist y 0 ≤ 3 * (δ * ρ) / 4 := by
        have hyS := hy
        rw [hS] at hyS
        exact hyS.1
      obtain ⟨hs0, hs1, hs2⟩ := hs y hy
      have hball : closedBall y (s y / 2) ⊆ closedBall 0 (δ * ρ) :=
        closedBall_subset_closedBall' (by linarith)
      refine ⟨by positivity, by linarith, hball, ?_⟩
      have hy3 : ‖y‖ ≤ 3 * (δ * ρ) := by rw [← dist_zero_right]; linarith
      calc V.weight (S ∩ closedBall y (5 * (s y / 2)))
          ≤ V.weight (closedBall y (5 * (s y / 2))) := measure_mono inter_subset_right
        _ ≤ ENNReal.ofReal (2 * euclideanUnitBallVolume n * (5 * (s y / 2)) ^ n) :=
          (hPD U V H δ ρ hδ hδδ hA y hy3 _ (by positivity) (by linarith)).1
        _ = ENNReal.ofReal (2 * euclideanUnitBallVolume n * (5 / 2) ^ n / b * (b * s y ^ n)) := by
          congr 1
          field_simp
          ring
        _ ≤ ENNReal.ofReal (2 * euclideanUnitBallVolume n * (5 / 2) ^ n / b *
            ∫ x in closedBall y (s y / 2),
              ((Pv x).starProjection - T.starProjection).hilbertSchmidtInner ((Pv x).starProjection - T.starProjection) ∂V.weight) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hs2.le hCb)
        _ = _ := by rw [ENNReal.ofReal_mul hCb, hΨ _ measurableSet_closedBall hball])
  refine (measure_mono (μ := V.weight) (t := S ∪ V.weight.supportᶜ) ?_).trans ?_
  · rintro y ⟨hy, hyG⟩
    by_cases hys : y ∈ V.weight.support
    · left
      have hyU : y ∈ U := hBU (closedBall_subset_closedBall (by linarith) hy)
      rw [hS]
      refine ⟨hy, ?_⟩
      by_contra hcon
      exact hyG ⟨show y ∈ U ∩ V.weight.support from ⟨hyU, hys⟩,
        fun t ht0 ht1 => not_lt.1 fun ht => hcon ⟨t, ht0, ht1, ht⟩⟩
    · exact Or.inr hys
  calc V.weight (S ∪ V.weight.supportᶜ) ≤ V.weight S + V.weight V.weight.supportᶜ :=
        measure_union_le _ _
    _ = V.weight S := by rw [Measure.measure_compl_support, add_zero]
    _ ≤ _ := hvit
    _ = _ := by rw [hΨ _ measurableSet_closedBall subset_rfl, ← ENNReal.ofReal_mul hCb]

private theorem height_and_chord_le_of_small_tilt : ∀ (n ℓ : ℕ), 1 ≤ n → ∀ p : ℝ, (n : ℝ) < p → ∃ C₀ δ₀ : ℝ, 0 < C₀ ∧ 0 < δ₀ ∧ ∀ β L : ℝ, 0 < β → 0 < L → L ≤ 1 → ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U) (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (δ ρ : ℝ), 0 < δ → δ ≤ δ₀ → δ ≤ (β * L) ^ (2 * n + 2) → V.allardHypotheses H p δ ρ → ∀ Pv : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))), AEMeasurable Pv V.weight → V.toMeasure = V.weight.map (fun x ↦ (x, Pv x)) → ∀ q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)), ∫ x in closedBall 0 (δ * ρ), ((Pv x).starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner ((Pv x).starProjection - (rotatedPlane q).starProjection) ∂V.weight ≤ β ^ 2 * L ^ 2 * (δ * ρ) ^ n → (∀ x ∈ V.supportInDomain ∩ closedBall 0 (2 * (δ * ρ)), infDist x (rotatedPlane q : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ C₀ * β * L * (δ * ρ)) ∧ ∀ y₁ ∈ V.supportInDomain ∩ closedBall 0 (3 * (δ * ρ) / 4), ∀ y₂ ∈ V.supportInDomain ∩ closedBall 0 (3 * (δ * ρ) / 4), (∀ s : ℝ, 0 < s → s ≤ δ * ρ / 2 → ∫ x in closedBall y₁ (s / 2), ((Pv x).starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner ((Pv x).starProjection - (rotatedPlane q).starProjection) ∂V.weight ≤ β ^ 2 * L ^ 2 * s ^ n) → ‖(y₂ - y₁) - (rotatedPlane q).starProjection (y₂ - y₁)‖ ≤ C₀ * β * L * ‖y₂ - y₁‖ := by
  intro n ℓ hn p hp
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hω : 0 < euclideanUnitBallVolume n :=
    euclideanUnitBallVolume_pos n
  have hHS0 : ∀ A : EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)), 0 ≤ A.hilbertSchmidtInner A :=
    fun A => hilbertSchmidtInner_self_nonneg _
  have hHSsub : ∀ X S T : EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)),
      (S - T).hilbertSchmidtInner (S - T) ≤
        2 * (X - S).hilbertSchmidtInner (X - S) + 2 * (X - T).hilbertSchmidtInner (X - T) := by
    intro X S T
    have h := hilbertSchmidtInner_sub_self_le (X - T) (X - S)
    rw [sub_sub_sub_cancel_left] at h
    linarith
  have hHSapply : ∀ (A : EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
      (v : EuclideanSpace ℝ (Fin (n + ℓ))), ‖A v‖ ≤ Real.sqrt (A.hilbertSchmidtInner A) * ‖v‖ :=
    fun A v => (A.le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (Real.le_sqrt_of_sq_le (sq_norm_le_hilbertSchmidtInner_self A)) (norm_nonneg v))
  have hdist : ∀ (T : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))) (v : EuclideanSpace ℝ (Fin (n + ℓ))),
      infDist v (T : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) = ‖v - T.starProjection v‖ := fun T v => by
    rw [← T.dist_starProjection_eq_infDist v, dist_eq_norm]
  have hsqrt : ∀ a b c : ℝ, 0 ≤ b → a ≤ c * b ^ 2 → Real.sqrt a ≤ Real.sqrt c * b := by
    intro a b c hb h
    calc Real.sqrt a ≤ Real.sqrt (c * b ^ 2) := Real.sqrt_le_sqrt h
      _ = Real.sqrt c * b := by rw [Real.sqrt_mul' c (sq_nonneg b), Real.sqrt_sq hb]
  obtain ⟨C, hC, hAA⟩ := affine_approximation (ℓ := ℓ) hn hp
  obtain ⟨δP, hδP, -, hPD⟩ := weight_closedBall_bounds_of_allardHypotheses n ℓ hn p hp
  obtain ⟨C₁, hC₁_def⟩ : ∃ C₁ : ℝ, C₁ = 2 ^ n * C ^ 2 * (C + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂_def⟩ : ∃ C₂ : ℝ, C₂ = Real.sqrt (4 * (1 + C₁) / euclideanUnitBallVolume n) := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃_def⟩ : ∃ C₃ : ℝ, C₃ = 2 * C + 2 * C₂ := ⟨_, rfl⟩
  obtain ⟨C₅, hC₅_def⟩ : ∃ C₅ : ℝ,
      C₅ = Real.sqrt (2 ^ (n + 2) * (1 + C₁) / euclideanUnitBallVolume n) := ⟨_, rfl⟩
  obtain ⟨C₆, hC₆_def⟩ : ∃ C₆ : ℝ, C₆ = C + C₅ := ⟨_, rfl⟩
  have hC₁ : 0 ≤ C₁ := by rw [hC₁_def]; positivity
  have hC₂ : 0 ≤ C₂ := by rw [hC₂_def]; exact Real.sqrt_nonneg _
  have hC₃ : 0 < C₃ := by rw [hC₃_def]; positivity
  have hC₅ : 0 ≤ C₅ := by rw [hC₅_def]; exact Real.sqrt_nonneg _
  have hC₆ : 0 < C₆ := by rw [hC₆_def]; positivity
  refine ⟨max C₆ (4 * C₃), min (1 / 4) δP, lt_max_of_lt_left hC₆, lt_min (by norm_num) hδP, ?_⟩
  intro β L hβ hL _ U V H δ ρ hδ hδ₀ hδβL hA Pv hPm hVP q htilt
  have hδ4 : δ ≤ 1 / 4 := hδ₀.trans (min_le_left _ _)
  have hδδP : δ ≤ δP := hδ₀.trans (min_le_right _ _)
  have hA' := hA
  obtain ⟨hρ, -, -, h0, hBU, -, hK⟩ := hA'
  have hσ₀ : 0 < δ * ρ := mul_pos hδ hρ
  have hδρ4 : δ * ρ ≤ ρ / 4 := by nlinarith
  have hβL : 0 < β * L := mul_pos hβ hL
  obtain ⟨D, hD_def⟩ : ∃ D : ℝ, D = δ ^ (1 / (2 * (n : ℝ) + 2)) := ⟨_, rfl⟩
  have hD : 0 < D := by rw [hD_def]; exact Real.rpow_pos_of_pos hδ _
  have hDβL : D ≤ β * L := by
    have hk : (((2 * n + 2 : ℕ) : ℝ))⁻¹ = 1 / (2 * (n : ℝ) + 2) := by push_cast; ring
    calc D = δ ^ (((2 * n + 2 : ℕ) : ℝ))⁻¹ := by rw [hD_def, hk]
      _ ≤ ((β * L) ^ (2 * n + 2)) ^ (((2 * n + 2 : ℕ) : ℝ))⁻¹ :=
          Real.rpow_le_rpow hδ.le hδβL (by positivity)
      _ = β * L := Real.pow_rpow_inv_natCast hβL.le (by omega)
  have hδD : δ ≤ D := by
    have hα1 : 1 / (2 * (n : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    calc δ = δ ^ (1 : ℝ) := (Real.rpow_one δ).symm
      _ ≤ δ ^ (1 / (2 * (n : ℝ) + 2)) :=
          Real.rpow_le_rpow_of_exponent_ge hδ (by linarith) hα1
      _ = D := hD_def.symm
  have hKball : ∀ (z : EuclideanSpace ℝ (Fin (n + ℓ))) (t : ℝ), 0 < t → t ≤ ρ → closedBall z t ⊆ closedBall 0 ρ →
      V.scaledLpNorm H p z t ≤ ENNReal.ofReal δ := by
    intro z t ht htρ hsub
    have hp0 : 0 < p := lt_of_le_of_lt hn0 hp
    refine le_trans ?_ hK
    unfold Varifold.scaledLpNorm
    exact ENNReal.rpow_le_rpow (mul_le_mul'
      (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal htρ) (sub_pos.2 hp).le)
      (lintegral_mono_set hsub)) (by positivity)
  have hball : ∀ (z : EuclideanSpace ℝ (Fin (n + ℓ))) (t : ℝ), t + ‖z‖ ≤ ρ → closedBall z t ⊆ closedBall 0 ρ :=
    fun z t h => closedBall_subset_closedBall' (by rwa [dist_zero_right])
  have hint : ∀ (T : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))) (z : EuclideanSpace ℝ (Fin (n + ℓ))) (t : ℝ),
      closedBall z t ⊆ closedBall 0 ρ →
      IntegrableOn (fun x => ((Pv x).starProjection - T.starProjection).hilbertSchmidtInner ((Pv x).starProjection - T.starProjection)) (closedBall z t)
        V.weight :=
    fun T z t hsub => integrableOn_tilt_of_eq_map hPm hVP T
      (isCompact_closedBall z t) (hsub.trans hBU)
  have hcmp : ∀ (B : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (S T : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))), MeasurableSet B →
      V.weight B ≠ ∞ →
      IntegrableOn (fun x => ((Pv x).starProjection - S.starProjection).hilbertSchmidtInner ((Pv x).starProjection - S.starProjection)) B V.weight →
      IntegrableOn (fun x => ((Pv x).starProjection - T.starProjection).hilbertSchmidtInner ((Pv x).starProjection - T.starProjection)) B V.weight →
      (S.starProjection - T.starProjection).hilbertSchmidtInner (S.starProjection - T.starProjection) * V.weight.real B ≤
        2 * ∫ x in B, ((Pv x).starProjection - S.starProjection).hilbertSchmidtInner ((Pv x).starProjection - S.starProjection) ∂V.weight +
          2 * ∫ x in B, ((Pv x).starProjection - T.starProjection).hilbertSchmidtInner ((Pv x).starProjection - T.starProjection) ∂V.weight := by
    intro B S T hB hμB hS hT
    have hS2 : IntegrableOn (fun x => 2 * ((Pv x).starProjection - S.starProjection).hilbertSchmidtInner ((Pv x).starProjection - S.starProjection)) B
        V.weight := Integrable.const_mul hS 2
    have hT2 : IntegrableOn (fun x => 2 * ((Pv x).starProjection - T.starProjection).hilbertSchmidtInner ((Pv x).starProjection - T.starProjection)) B
        V.weight := Integrable.const_mul hT 2
    have h : (S.starProjection - T.starProjection).hilbertSchmidtInner (S.starProjection - T.starProjection) * V.weight.real B ≤
        ∫ x in B, (2 * ((Pv x).starProjection - S.starProjection).hilbertSchmidtInner ((Pv x).starProjection - S.starProjection) +
          2 * ((Pv x).starProjection - T.starProjection).hilbertSchmidtInner ((Pv x).starProjection - T.starProjection)) ∂V.weight :=
      setIntegral_ge_of_const_le_real hB hμB
        (fun x _ => hHSsub ((Pv x).starProjection) S.starProjection T.starProjection) (hS2.add hT2)
    rwa [integral_add hS2 hT2, integral_const_mul, integral_const_mul] at h
  have hAff : ∀ ξ ∈ V.supportInDomain ∩ closedBall 0 (δ * ρ), ∀ σ : ℝ, 0 < σ → σ ≤ 2 * δ * ρ →
      ∃ T : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))),
        (∀ x ∈ V.supportInDomain ∩ closedBall ξ σ, infDist (x - ξ) (T : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ C * D * σ) ∧
        ∫ x in closedBall ξ (σ / 2), ((Pv x).starProjection - T.starProjection).hilbertSchmidtInner ((Pv x).starProjection - T.starProjection) ∂V.weight ≤
          C ^ 2 * (C + 1) ^ 2 * D ^ 2 * σ ^ n := by
    intro ξ hξ σ hσ hσ2
    obtain ⟨T, h1, h2⟩ := hAA U V H δ ρ hδ hδ4 hA ξ hξ σ hσ hσ2
    have h1' : ENNReal.ofReal (C⁻¹ * Real.sqrt ((σ ^ n)⁻¹ * ∫ x in closedBall ξ (σ / 2),
        ((Pv x).starProjection - T.toSubmodule.starProjection).hilbertSchmidtInner
          ((Pv x).starProjection - T.toSubmodule.starProjection) ∂V.weight)) ≤
        ENNReal.ofReal σ⁻¹ * V.heightSup ξ σ T + V.scaledLpNorm H p ξ σ := by
      rw [← setIntegral_toMeasure_eq_of_eq_map hPm hVP
        (fun z => (z.2.starProjection - T.toSubmodule.starProjection).hilbertSchmidtInner
          (z.2.starProjection - T.toSubmodule.starProjection)) measurableSet_closedBall]
      exact h1
    rw [← hD_def] at h2
    refine ⟨T.toSubmodule, fun x hx => ?_, ?_⟩
    · have hx' : ENNReal.ofReal (infDist (x - ξ) (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ))))) ≤ V.heightSup ξ σ T :=
        le_iSup₂ (f := fun y (_ : y ∈ V.supportInDomain ∩ closedBall ξ σ) =>
          ENNReal.ofReal (infDist (y - ξ) (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ)))))) x hx
      have h3 : ENNReal.ofReal (σ⁻¹ * infDist (x - ξ) (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ))))) ≤
          ENNReal.ofReal (C * D) := by
        rw [ENNReal.ofReal_mul (inv_nonneg.2 hσ.le)]
        calc ENNReal.ofReal σ⁻¹ * ENNReal.ofReal (infDist (x - ξ) (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ))))) ≤
              ENNReal.ofReal σ⁻¹ * V.heightSup ξ σ T := by gcongr
          _ ≤ ENNReal.ofReal (C * D) := h2
      have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
      rw [inv_mul_le_iff₀ hσ] at h4
      calc infDist (x - ξ) (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ σ * (C * D) := h4
        _ = C * D * σ := by ring
    · have hξn : ‖ξ‖ ≤ δ * ρ := mem_closedBall_zero_iff.1 hξ.2
      have hK' := hKball ξ σ hσ (by linarith) (hball ξ σ (by linarith))
      have h3 : ENNReal.ofReal (C⁻¹ * Real.sqrt ((σ ^ n)⁻¹ * ∫ x in closedBall ξ (σ / 2),
          ((Pv x).starProjection - T.toSubmodule.starProjection).hilbertSchmidtInner ((Pv x).starProjection - T.toSubmodule.starProjection) ∂V.weight)) ≤
            ENNReal.ofReal (C * D + δ) := by
        rw [ENNReal.ofReal_add (by positivity) hδ.le]
        exact h1'.trans (add_le_add h2 hK')
      have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
      rw [inv_mul_le_iff₀ hC] at h4
      have hI0 : 0 ≤ ∫ x in closedBall ξ (σ / 2),
          ((Pv x).starProjection - T.toSubmodule.starProjection).hilbertSchmidtInner ((Pv x).starProjection - T.toSubmodule.starProjection) ∂V.weight :=
        integral_nonneg fun x => hHS0 _
      generalize (∫ x in closedBall ξ (σ / 2),
        ((Pv x).starProjection - T.toSubmodule.starProjection).hilbertSchmidtInner ((Pv x).starProjection - T.toSubmodule.starProjection) ∂V.weight) = I at hI0 h4 ⊢
      have h5 : Real.sqrt ((σ ^ n)⁻¹ * I) ≤ C * (C + 1) * D :=
        calc Real.sqrt ((σ ^ n)⁻¹ * I) ≤ C * (C * D + δ) := h4
          _ ≤ C * (C * D + D) := by gcongr
          _ = C * (C + 1) * D := by ring
      have h6 := (Real.sqrt_le_left (by positivity)).1 h5
      rw [inv_mul_le_iff₀ (pow_pos hσ n)] at h6
      calc I ≤ σ ^ n * (C * (C + 1) * D) ^ 2 := h6
        _ = C ^ 2 * (C + 1) ^ 2 * D ^ 2 * σ ^ n := by ring
  obtain ⟨Ts, hTs_height, hTs_tilt⟩ := hAff 0 ⟨h0, mem_closedBall_self hσ₀.le⟩
    (2 * (δ * ρ)) (by positivity) (le_of_eq (by ring))
  rw [show 2 * (δ * ρ) / 2 = δ * ρ by ring] at hTs_tilt
  have hsub0 : closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (δ * ρ) ⊆ closedBall 0 ρ :=
    closedBall_subset_closedBall (by linarith)
  obtain ⟨hup0, hlow0⟩ := hPD U V H δ ρ hδ hδδP hA 0 (by rw [norm_zero]; positivity)
    (δ * ρ) hσ₀ (by linarith)
  have hne0 : V.weight (closedBall 0 (δ * ρ)) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup0
  have hmeas0 : euclideanUnitBallVolume n * (δ * ρ) ^ n / 2 ≤ V.weight.real (closedBall 0 (δ * ρ)) := by
    rw [measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal hne0).1 (hlow0 h0)
  have hTs_hs : (Ts.starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner (Ts.starProjection - (rotatedPlane q).starProjection) ≤
      4 * (1 + C₁) / euclideanUnitBallVolume n * (β * L) ^ 2 := by
    have hI : ∫ x in closedBall 0 (δ * ρ),
        ((Pv x).starProjection - Ts.starProjection).hilbertSchmidtInner ((Pv x).starProjection - Ts.starProjection) ∂V.weight ≤
          C₁ * (β * L) ^ 2 * (δ * ρ) ^ n :=
      calc _ ≤ C ^ 2 * (C + 1) ^ 2 * D ^ 2 * (2 * (δ * ρ)) ^ n := hTs_tilt
        _ = C₁ * D ^ 2 * (δ * ρ) ^ n := by rw [hC₁_def, mul_pow]; ring
        _ ≤ C₁ * (β * L) ^ 2 * (δ * ρ) ^ n := by gcongr
    have hm : 0 < euclideanUnitBallVolume n * (δ * ρ) ^ n / 2 := by positivity
    have key : (Ts.starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner (Ts.starProjection - (rotatedPlane q).starProjection) *
        (euclideanUnitBallVolume n * (δ * ρ) ^ n / 2) ≤ 2 * (1 + C₁) * (β * L) ^ 2 * (δ * ρ) ^ n :=
      calc _ ≤ (Ts.starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner (Ts.starProjection - (rotatedPlane q).starProjection) *
            V.weight.real (closedBall 0 (δ * ρ)) :=
          mul_le_mul_of_nonneg_left hmeas0 (hHS0 _)
        _ ≤ _ := hcmp _ Ts (rotatedPlane q) measurableSet_closedBall hne0
            (hint Ts 0 (δ * ρ) hsub0) (hint (rotatedPlane q) 0 (δ * ρ) hsub0)
        _ ≤ 2 * (C₁ * (β * L) ^ 2 * (δ * ρ) ^ n) + 2 * (β ^ 2 * L ^ 2 * (δ * ρ) ^ n) := by
          gcongr
        _ = 2 * (1 + C₁) * (β * L) ^ 2 * (δ * ρ) ^ n := by ring
    rw [← le_div_iff₀ hm] at key
    calc _ ≤ _ := key
      _ = 4 * (1 + C₁) / euclideanUnitBallVolume n * (β * L) ^ 2 := by
        field_simp
        ring
  have hTs_norm : Real.sqrt ((Ts.starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner (Ts.starProjection - (rotatedPlane q).starProjection)) ≤ C₂ * (β * L) := by
    rw [hC₂_def]
    exact hsqrt _ _ _ hβL.le hTs_hs
  have hstep2 : ∀ x ∈ V.supportInDomain ∩ closedBall 0 (2 * (δ * ρ)),
      ‖x - (rotatedPlane q).starProjection x‖ ≤ C₃ * (β * L) * (δ * ρ) := by
    intro x hx
    have hxn : ‖x‖ ≤ 2 * (δ * ρ) := mem_closedBall_zero_iff.1 hx.2
    have h1 : ‖x - Ts.starProjection x‖ ≤ C * D * (2 * (δ * ρ)) := by
      have := hTs_height x hx
      rwa [sub_zero, hdist] at this
    have h2 : ‖(Ts.starProjection - (rotatedPlane q).starProjection) x‖ ≤
        C₂ * (β * L) * (2 * (δ * ρ)) :=
      (hHSapply _ _).trans (mul_le_mul hTs_norm hxn (norm_nonneg _) (mul_nonneg hC₂ hβL.le))
    have hdecomp : x - (rotatedPlane q).starProjection x =
        (x - Ts.starProjection x) + (Ts.starProjection - (rotatedPlane q).starProjection) x := by
      rw [sub_apply]
      abel
    calc ‖x - (rotatedPlane q).starProjection x‖ ≤
          ‖x - Ts.starProjection x‖ +
            ‖(Ts.starProjection - (rotatedPlane q).starProjection) x‖ := by
          rw [hdecomp]
          exact norm_add_le _ _
      _ ≤ C * D * (2 * (δ * ρ)) + C₂ * (β * L) * (2 * (δ * ρ)) := add_le_add h1 h2
      _ ≤ C * (β * L) * (2 * (δ * ρ)) + C₂ * (β * L) * (2 * (δ * ρ)) := by gcongr
      _ = C₃ * (β * L) * (δ * ρ) := by rw [hC₃_def]; ring
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [hdist]
    calc ‖x - (rotatedPlane q).starProjection x‖ ≤ C₃ * (β * L) * (δ * ρ) := hstep2 x hx
      _ ≤ max C₆ (4 * C₃) * (β * L) * (δ * ρ) := by
          gcongr
          exact le_max_of_le_right (by linarith)
      _ = max C₆ (4 * C₃) * β * L * (δ * ρ) := by ring
  intro y₁ hy₁ y₂ hy₂ hgood
  have hy₁n : ‖y₁‖ ≤ 3 * (δ * ρ) / 4 := mem_closedBall_zero_iff.1 hy₁.2
  have hy₂n : ‖y₂‖ ≤ 3 * (δ * ρ) / 4 := mem_closedBall_zero_iff.1 hy₂.2
  rcases le_or_gt ‖y₂ - y₁‖ (δ * ρ / 2) with hs | hs
  · rcases (norm_nonneg (y₂ - y₁)).eq_or_lt with hs0 | hs0
    · rw [norm_eq_zero.1 hs0.symm]
      simp
    set s := ‖y₂ - y₁‖ with hs_def
    obtain ⟨T₁, hT₁_height, hT₁_tilt⟩ :=
      hAff y₁ ⟨hy₁.1, mem_closedBall_zero_iff.2 (by linarith)⟩ s hs0 (by linarith)
    have h1 : ‖(y₂ - y₁) - T₁.starProjection (y₂ - y₁)‖ ≤ C * D * s := by
      have := hT₁_height y₂ ⟨hy₂.1, by rw [mem_closedBall, dist_eq_norm]⟩
      rwa [hdist] at this
    have hsub1 : closedBall y₁ (s / 2) ⊆ closedBall 0 ρ := hball y₁ (s / 2) (by linarith)
    obtain ⟨hup1, hlow1⟩ := hPD U V H δ ρ hδ hδδP hA y₁ (by linarith) (s / 2)
      (half_pos hs0) (by linarith)
    have hne1 : V.weight (closedBall y₁ (s / 2)) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup1
    have hmeas1 : euclideanUnitBallVolume n * (s / 2) ^ n / 2 ≤ V.weight.real (closedBall y₁ (s / 2)) := by
      rw [measureReal_def]
      exact (ENNReal.ofReal_le_iff_le_toReal hne1).1 (hlow1 hy₁.1)
    have hT₁_hs : (T₁.starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner (T₁.starProjection - (rotatedPlane q).starProjection) ≤
        2 ^ (n + 2) * (1 + C₁) / euclideanUnitBallVolume n * (β * L) ^ 2 := by
      have hI : ∫ x in closedBall y₁ (s / 2),
          ((Pv x).starProjection - T₁.starProjection).hilbertSchmidtInner ((Pv x).starProjection - T₁.starProjection) ∂V.weight ≤
            C₁ * (β * L) ^ 2 * s ^ n :=
        calc _ ≤ C ^ 2 * (C + 1) ^ 2 * D ^ 2 * s ^ n := hT₁_tilt
          _ ≤ C ^ 2 * (C + 1) ^ 2 * (β * L) ^ 2 * s ^ n := by gcongr
          _ ≤ 2 ^ n * (C ^ 2 * (C + 1) ^ 2 * (β * L) ^ 2 * s ^ n) :=
            le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
          _ = C₁ * (β * L) ^ 2 * s ^ n := by rw [hC₁_def]; ring
      have hm : 0 < euclideanUnitBallVolume n * (s / 2) ^ n / 2 := by positivity
      have key : (T₁.starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner (T₁.starProjection - (rotatedPlane q).starProjection) *
          (euclideanUnitBallVolume n * (s / 2) ^ n / 2) ≤ 2 * (1 + C₁) * (β * L) ^ 2 * s ^ n :=
        calc _ ≤ (T₁.starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner (T₁.starProjection - (rotatedPlane q).starProjection) *
              V.weight.real (closedBall y₁ (s / 2)) :=
            mul_le_mul_of_nonneg_left hmeas1 (hHS0 _)
          _ ≤ _ := hcmp _ T₁ (rotatedPlane q) measurableSet_closedBall hne1
              (hint T₁ y₁ (s / 2) hsub1) (hint (rotatedPlane q) y₁ (s / 2) hsub1)
          _ ≤ 2 * (C₁ * (β * L) ^ 2 * s ^ n) + 2 * (β ^ 2 * L ^ 2 * s ^ n) := by
            gcongr
            exact hgood s hs0 hs
          _ = 2 * (1 + C₁) * (β * L) ^ 2 * s ^ n := by ring
      rw [← le_div_iff₀ hm] at key
      calc _ ≤ _ := key
        _ = 2 ^ (n + 2) * (1 + C₁) / euclideanUnitBallVolume n * (β * L) ^ 2 := by
          rw [div_pow]
          field_simp
          ring
    have hT₁_norm : Real.sqrt ((T₁.starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner (T₁.starProjection - (rotatedPlane q).starProjection)) ≤
        C₅ * (β * L) := by
      rw [hC₅_def]
      exact hsqrt _ _ _ hβL.le hT₁_hs
    have h2 : ‖(T₁.starProjection - (rotatedPlane q).starProjection) (y₂ - y₁)‖ ≤
        C₅ * (β * L) * s :=
      (hHSapply _ _).trans (mul_le_mul_of_nonneg_right hT₁_norm (norm_nonneg _))
    have hdecomp : (y₂ - y₁) - (rotatedPlane q).starProjection (y₂ - y₁) =
        ((y₂ - y₁) - T₁.starProjection (y₂ - y₁)) +
          (T₁.starProjection - (rotatedPlane q).starProjection) (y₂ - y₁) := by
      rw [sub_apply]
      abel
    calc ‖(y₂ - y₁) - (rotatedPlane q).starProjection (y₂ - y₁)‖ ≤
          ‖(y₂ - y₁) - T₁.starProjection (y₂ - y₁)‖ +
            ‖(T₁.starProjection - (rotatedPlane q).starProjection) (y₂ - y₁)‖ := by
          rw [hdecomp]
          exact norm_add_le _ _
      _ ≤ C * D * s + C₅ * (β * L) * s := add_le_add h1 h2
      _ ≤ C * (β * L) * s + C₅ * (β * L) * s := by gcongr
      _ = C₆ * β * L * s := by rw [hC₆_def]; ring
      _ ≤ max C₆ (4 * C₃) * β * L * s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hβ.le) hL.le) (norm_nonneg _)
  · have h1 := hstep2 y₁ ⟨hy₁.1, mem_closedBall_zero_iff.2 (by linarith)⟩
    have h2 := hstep2 y₂ ⟨hy₂.1, mem_closedBall_zero_iff.2 (by linarith)⟩
    have hdecomp : (y₂ - y₁) - (rotatedPlane q).starProjection (y₂ - y₁) =
        (y₂ - (rotatedPlane q).starProjection y₂) - (y₁ - (rotatedPlane q).starProjection y₁) := by
      rw [map_sub]
      abel
    calc ‖(y₂ - y₁) - (rotatedPlane q).starProjection (y₂ - y₁)‖ ≤
          ‖y₂ - (rotatedPlane q).starProjection y₂‖ +
            ‖y₁ - (rotatedPlane q).starProjection y₁‖ := by
          rw [hdecomp]
          exact norm_sub_le _ _
      _ ≤ C₃ * (β * L) * (δ * ρ) + C₃ * (β * L) * (δ * ρ) := add_le_add h2 h1
      _ = 2 * (C₃ * (β * L)) * (δ * ρ) := by ring
      _ ≤ 2 * (C₃ * (β * L)) * (2 * ‖y₂ - y₁‖) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4 * C₃ * β * L * ‖y₂ - y₁‖ := by ring
      _ ≤ max C₆ (4 * C₃) * β * L * ‖y₂ - y₁‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hβ.le) hL.le) (norm_nonneg _)

private theorem hole_bound_of_cone : ∀ (n ℓ : ℕ), 1 ≤ n → ∀ p : ℝ, (n : ℝ) < p → ∃ ε δ₀ C₀ : ℝ, 0 < ε ∧ 0 < δ₀ ∧ 0 < C₀ ∧ ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U) (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (δ ρ : ℝ), 0 < δ → δ ≤ δ₀ → V.allardHypotheses H p δ ρ → ∀ Pv : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))), AEMeasurable Pv V.weight → V.toMeasure = V.weight.map (fun x ↦ (x, Pv x)) → ∀ (T : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))) (F : Set (EuclideanSpace ℝ (Fin (n + ℓ)))), IsClosed F → (∀ x ∈ F, ∀ z ∈ F, ‖(x - z) - T.starProjection (x - z)‖ ≤ ε * ‖x - z‖) → ∀ ζ ∈ F, ‖ζ‖ ≤ 17 * (δ * ρ) / 32 → 0 < infDist ζ V.supportInDomain → infDist ζ V.supportInDomain ≤ δ * ρ / 16 → ENNReal.ofReal ((infDist ζ V.supportInDomain / 2) ^ n) ≤ ENNReal.ofReal C₀ * (V.weight (closedBall ζ (3 * (infDist ζ V.supportInDomain / 2)) \ F) + ENNReal.ofReal (∫ x in closedBall ζ (3 * (infDist ζ V.supportInDomain / 2)), ((Pv x).starProjection - T.starProjection).hilbertSchmidtInner ((Pv x).starProjection - T.starProjection) ∂V.weight)) := by
  have norm_apply_sq_le_hilbertSchmidtInner : ∀ (m k : ℕ) (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)) (v : EuclideanSpace ℝ (Fin m)), ‖A v‖ ^ 2 ≤ A.hilbertSchmidtInner A * ‖v‖ ^ 2 :=
    fun m k A v => (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm v) 2).trans (by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (sq_norm_le_hilbertSchmidtInner_self A) (sq_nonneg _))
  have hole_normal_part_bound : ∀ (n ℓ : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (P : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (T : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))) (F : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (ε r : ℝ) (ζ : EuclideanSpace ℝ (Fin (n + ℓ))), AEStronglyMeasurable P μ → MeasurableSet F → (∀ x ∈ F, ∀ z ∈ F, ‖(x - z) - T.starProjection (x - z)‖ ≤ ε * ‖x - z‖) → ζ ∈ F → μ (closedBall ζ r) < ⊤ → IntegrableOn (fun x => (P x - T.starProjection).hilbertSchmidtInner (P x - T.starProjection)) (closedBall ζ r) μ → IntegrableOn (fun x => ‖(x - ζ) - P x (x - ζ)‖ ^ 2) (closedBall ζ r) μ ∧ ∫ x in closedBall ζ r, ‖(x - ζ) - P x (x - ζ)‖ ^ 2 ∂μ ≤ 2 * r ^ 2 * (ε ^ 2 * μ.real (closedBall ζ r) + μ.real (closedBall ζ r \ F) + ∫ x in closedBall ζ r, (P x - T.starProjection).hilbertSchmidtInner (P x - T.starProjection) ∂μ) := by
    intro n ℓ μ P T F ε r ζ hP hF hcone hζ hfin hτ
    have hB : MeasurableSet (closedBall ζ r) := measurableSet_closedBall
    have hQ : ∀ v : EuclideanSpace ℝ (Fin (n + ℓ)), ‖v - T.starProjection v‖ ≤ ‖v‖ := by
      intro v
      have h := Submodule.norm_sq_eq_add_norm_sq_starProjection v T
      have e2 : Tᗮ.starProjection v = v - T.starProjection v := by
        rw [Submodule.starProjection_orthogonal']; simp
      rw [e2] at h
      have h4 : ‖v - T.starProjection v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        have := sq_nonneg ‖T.starProjection v‖
        linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h4
    have hτnn : ∀ x, 0 ≤ (P x - T.starProjection).hilbertSchmidtInner (P x - T.starProjection) :=
      fun x => hilbertSchmidtInner_self_nonneg _
    have hpt : ∀ x, ‖(x - ζ) - P x (x - ζ)‖ ^ 2 ≤
        2 * ‖(x - ζ) - T.starProjection (x - ζ)‖ ^ 2 +
          2 * ((P x - T.starProjection).hilbertSchmidtInner (P x - T.starProjection) * ‖x - ζ‖ ^ 2) := by
      intro x
      have hdecomp : (x - ζ) - P x (x - ζ) =
          ((x - ζ) - T.starProjection (x - ζ)) - (P x - T.starProjection) (x - ζ) := by
        rw [sub_apply]; abel
      rw [hdecomp]
      have hHS := norm_apply_sq_le_hilbertSchmidtInner _ _ (P x - T.starProjection) (x - ζ)
      have hn := norm_sub_le ((x - ζ) - T.starProjection (x - ζ)) ((P x - T.starProjection) (x - ζ))
      nlinarith [norm_nonneg ((x - ζ) - T.starProjection (x - ζ)),
        norm_nonneg ((P x - T.starProjection) (x - ζ)),
        norm_nonneg (((x - ζ) - T.starProjection (x - ζ)) - (P x - T.starProjection) (x - ζ)),
        sq_nonneg (‖(x - ζ) - T.starProjection (x - ζ)‖ - ‖(P x - T.starProjection) (x - ζ)‖)]
    set g : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ := fun x => 2 * (ε ^ 2 * r ^ 2) + 2 * r ^ 2 * Fᶜ.indicator 1 x +
      2 * r ^ 2 * (P x - T.starProjection).hilbertSchmidtInner (P x - T.starProjection) with hg_def
    have hfg : ∀ x ∈ closedBall ζ r, ‖(x - ζ) - P x (x - ζ)‖ ^ 2 ≤ g x := by
      intro x hx
      have hxr : ‖x - ζ‖ ≤ r := by rw [mem_closedBall, dist_eq_norm] at hx; exact hx
      have hsq : ‖x - ζ‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxr 2
      have hτb : (P x - T.starProjection).hilbertSchmidtInner (P x - T.starProjection) * ‖x - ζ‖ ^ 2 ≤
          (P x - T.starProjection).hilbertSchmidtInner (P x - T.starProjection) * r ^ 2 := mul_le_mul_of_nonneg_left hsq (hτnn x)
      by_cases hxF : x ∈ F
      · have hc := hcone x hxF ζ hζ
        have h1 : ‖(x - ζ) - T.starProjection (x - ζ)‖ ^ 2 ≤ (ε * ‖x - ζ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hc 2
        have h3 : ε ^ 2 * ‖x - ζ‖ ^ 2 ≤ ε ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg ε)
        have hind : Fᶜ.indicator (1 : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) x = 0 :=
          indicator_of_notMem (by simpa using hxF) _
        simp only [hg_def, hind]
        nlinarith [hpt x]
      · have h1 : ‖(x - ζ) - T.starProjection (x - ζ)‖ ^ 2 ≤ ‖x - ζ‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hQ (x - ζ)) 2
        have hind : Fᶜ.indicator (1 : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) x = 1 :=
          indicator_of_mem (by simpa using hxF) _
        simp only [hg_def, hind]
        nlinarith [hpt x, sq_nonneg ε, sq_nonneg r, mul_nonneg (sq_nonneg ε) (sq_nonneg r)]
    have hPv : AEStronglyMeasurable (fun x => P x (x - ζ)) μ :=
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))).aestronglyMeasurable_comp₂ hP
        (continuous_id.sub continuous_const).aestronglyMeasurable
    have hfm : AEStronglyMeasurable (fun x => ‖(x - ζ) - P x (x - ζ)‖ ^ 2) μ :=
      (((continuous_id.sub continuous_const).aestronglyMeasurable.sub hPv).norm).pow 2
    have hfin' : μ (closedBall ζ r) ≠ ⊤ := hfin.ne
    have hc1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin (n + ℓ)) => 2 * (ε ^ 2 * r ^ 2)) (closedBall ζ r) μ :=
      integrableOn_const hfin'
    have hc2 : IntegrableOn (fun x => 2 * r ^ 2 * Fᶜ.indicator (1 : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) x) (closedBall ζ r) μ := by
      have : IntegrableOn (Fᶜ.indicator (fun _ : EuclideanSpace ℝ (Fin (n + ℓ)) => (1 : ℝ))) (closedBall ζ r) μ :=
        (integrableOn_const hfin').indicator hF.compl
      exact this.const_mul _
    have hc3 : IntegrableOn (fun x => 2 * r ^ 2 * (P x - T.starProjection).hilbertSchmidtInner (P x - T.starProjection)) (closedBall ζ r) μ :=
      hτ.const_mul _
    have hgi : IntegrableOn g (closedBall ζ r) μ := (hc1.add hc2).add hc3
    have hfi : IntegrableOn (fun x => ‖(x - ζ) - P x (x - ζ)‖ ^ 2) (closedBall ζ r) μ := by
      refine Integrable.mono' hgi hfm.restrict ?_
      rw [ae_restrict_iff' hB]
      refine Eventually.of_forall fun x hx => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hfg x hx
    refine ⟨hfi, ?_⟩
    have hind : ∫ x in closedBall ζ r, Fᶜ.indicator (1 : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) x ∂μ =
        μ.real (closedBall ζ r \ F) := by
      rw [integral_indicator_one hF.compl, Measure.real, Measure.restrict_apply hF.compl,
        Measure.real]
      congr 1
      rw [inter_comm, sdiff_eq]
    have hint_g : ∫ x in closedBall ζ r, g x ∂μ = 2 * (ε ^ 2 * r ^ 2) * μ.real (closedBall ζ r) +
        2 * r ^ 2 * μ.real (closedBall ζ r \ F) +
        2 * r ^ 2 * ∫ x in closedBall ζ r, (P x - T.starProjection).hilbertSchmidtInner (P x - T.starProjection) ∂μ := by
      have e1 : ∫ x in closedBall ζ r, g x ∂μ =
          ∫ x in closedBall ζ r, (2 * (ε ^ 2 * r ^ 2) + 2 * r ^ 2 * Fᶜ.indicator (1 : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) x) ∂μ +
          ∫ x in closedBall ζ r, 2 * r ^ 2 * (P x - T.starProjection).hilbertSchmidtInner (P x - T.starProjection) ∂μ :=
        integral_add (hc1.add hc2) hc3
      have e2 : ∫ x in closedBall ζ r, (2 * (ε ^ 2 * r ^ 2) + 2 * r ^ 2 * Fᶜ.indicator (1 : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) x) ∂μ =
          ∫ _ in closedBall ζ r, 2 * (ε ^ 2 * r ^ 2) ∂μ +
          ∫ x in closedBall ζ r, 2 * r ^ 2 * Fᶜ.indicator (1 : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) x ∂μ :=
        integral_add hc1 hc2
      rw [e1, e2, setIntegral_const (2 * (ε ^ 2 * r ^ 2)),
        integral_const_mul (2 * r ^ 2) (fun x => Fᶜ.indicator (1 : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) x),
        integral_const_mul (2 * r ^ 2) (fun x => (P x - T.starProjection).hilbertSchmidtInner (P x - T.starProjection)), hind, smul_eq_mul]
      ring
    calc ∫ x in closedBall ζ r, ‖(x - ζ) - P x (x - ζ)‖ ^ 2 ∂μ
        ≤ ∫ x in closedBall ζ r, g x ∂μ := setIntegral_mono_on hfi hgi hB hfg
      _ = _ := hint_g
      _ = 2 * r ^ 2 * (ε ^ 2 * μ.real (closedBall ζ r) + μ.real (closedBall ζ r \ F) +
            ∫ x in closedBall ζ r, (P x - T.starProjection).hilbertSchmidtInner (P x - T.starProjection) ∂μ) := by ring
  have hole_annulus_integral_le : ∀ (n ℓ : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (f : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) (ζ : EuclideanSpace ℝ (Fin (n + ℓ))) (k : ℕ) (s r : ℝ), 0 < s → (∀ x, 0 ≤ f x) → IntegrableOn f (closedBall ζ r) μ → ∫ x in closedBall ζ r \ closedBall ζ s, f x / ‖x - ζ‖ ^ k ∂μ ≤ (s ^ k)⁻¹ * ∫ x in closedBall ζ r, f x ∂μ := by
    intro n ℓ μ f ζ k s r hs hf hfi
    have hA : MeasurableSet (closedBall ζ r \ closedBall ζ s) :=
      measurableSet_closedBall.diff measurableSet_closedBall
    have hsk : 0 < s ^ k := pow_pos hs k
    have hsub : closedBall ζ r \ closedBall ζ s ⊆ closedBall ζ r := sdiff_subset
    have h1 : ∫ x in closedBall ζ r \ closedBall ζ s, f x / ‖x - ζ‖ ^ k ∂μ ≤
        ∫ x in closedBall ζ r \ closedBall ζ s, (s ^ k)⁻¹ * f x ∂μ := by
      refine integral_mono_of_nonneg ?_ ?_ ?_
      · exact Eventually.of_forall fun x => div_nonneg (hf x) (pow_nonneg (norm_nonneg _) _)
      · exact ((hfi.mono_set hsub).const_mul _)
      · rw [EventuallyLE, ae_restrict_iff' hA]
        refine Eventually.of_forall fun x hx => ?_
        have hx' : s < ‖x - ζ‖ := by
          have := hx.2
          rw [mem_closedBall, dist_eq_norm, not_le] at this
          exact this
        have hpow : s ^ k ≤ ‖x - ζ‖ ^ k := pow_le_pow_left₀ hs.le hx'.le k
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hsk hpow) (hf x)
    have h2 : ∫ x in closedBall ζ r \ closedBall ζ s, f x ∂μ ≤ ∫ x in closedBall ζ r, f x ∂μ :=
      setIntegral_mono_set hfi (Eventually.of_forall fun x => hf x) (Eventually.of_forall hsub)
    calc ∫ x in closedBall ζ r \ closedBall ζ s, f x / ‖x - ζ‖ ^ k ∂μ
        ≤ ∫ x in closedBall ζ r \ closedBall ζ s, (s ^ k)⁻¹ * f x ∂μ := h1
      _ = (s ^ k)⁻¹ * ∫ x in closedBall ζ r \ closedBall ζ s, f x ∂μ := integral_const_mul _ _
      _ ≤ (s ^ k)⁻¹ * ∫ x in closedBall ζ r, f x ∂μ :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hsk.le)
  intro n ℓ hn p hp
  obtain ⟨δP, hδP0, hδP8, hpin⟩ := weight_closedBall_bounds_of_allardHypotheses n ℓ hn p hp
  have hω : 0 < euclideanUnitBallVolume n := by
    exact euclideanUnitBallVolume_pos n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpn : 0 < p - n := by linarith
  have hp0 : 0 < p := by linarith
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have h3n : (0 : ℝ) < 3 ^ n := by positivity
  have h5n : (0 : ℝ) < 5 ^ n := by positivity
  obtain ⟨A8, hA8def⟩ : ∃ A8 : ℝ, A8 = 72 * 3 ^ n * Real.exp 1 ^ 2 / euclideanUnitBallVolume n := ⟨_, rfl⟩
  have hA8 : 0 < A8 := by rw [hA8def]; positivity
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = Real.sqrt (1 / (4 * A8 * euclideanUnitBallVolume n * 5 ^ n)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; exact Real.sqrt_pos.mpr (by positivity)
  have hε2 : ε ^ 2 = 1 / (4 * A8 * euclideanUnitBallVolume n * 5 ^ n) := by
    rw [hεdef]; exact Real.sq_sqrt (by positivity)
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = (p - n) / (4 * p) := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; positivity
  obtain ⟨δ₃, hδ₃_def⟩ : ∃ δ₃ : ℝ,
      δ₃ = euclideanUnitBallVolume n * (p - n) / (3 ^ n * 32 * Real.exp 1 * p) := ⟨_, rfl⟩
  have hδ₃ : 0 < δ₃ := by rw [hδ₃_def]; positivity
  refine ⟨ε, min δP (min κ δ₃), 2 * A8, hε, lt_min hδP0 (lt_min hκ hδ₃), by positivity, ?_⟩
  intro U V H δ ρ hδ hδ0 hA Pv hPm hVP T F hFc hcone ζ hζF hζn hd hdle
  have hδP : δ ≤ δP := le_trans hδ0 (min_le_left _ _)
  have hδκ : δ ≤ κ := le_trans hδ0 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ3 : δ ≤ δ₃ := le_trans hδ0 (le_trans (min_le_right _ _) (min_le_right _ _))
  have hδ8 : δ ≤ 1 / 8 := le_trans hδP hδP8
  have hρ : 0 < ρ := hA.1
  have hρU : closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) ρ ⊆ U := hA.2.2.2.2.1
  set d := infDist ζ V.supportInDomain with hd_def
  set s := d / 2 with hs_def
  have hs : 0 < s := by positivity
  have hδρ : 0 < δ * ρ := mul_pos hδ hρ
  have hd2 : d = 2 * s := by rw [hs_def]; ring
  have hδρ8 : δ * ρ ≤ ρ / 8 := by
    have := mul_le_mul_of_nonneg_right hδ8 hρ.le
    linarith
  have tri : ∀ a b : EuclideanSpace ℝ (Fin (n + ℓ)), ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
    intro a b
    have := norm_add_le b (a - b)
    simpa using this
  have hζd : ‖ζ‖ + d < ρ := by linarith
  obtain ⟨y, hyV, hyd', hnull⟩ := exists_closest_support_and_weight_ball_eq_zero n ℓ U V ρ ζ
    hA.2.2.2.1 hρU hζd.le
  have hyζ : ‖y - ζ‖ = d := by rw [← dist_eq_norm]; exact hyd'
  have hBs0 : V.weight (closedBall ζ s) = 0 :=
    measure_mono_null (closedBall_subset_ball (by rw [hs_def]; linarith)) hnull
  have hyn : ‖y‖ ≤ 3 * (δ * ρ) := by
    have := tri y ζ
    linarith
  have hBy_sub : closedBall y s ⊆ closedBall ζ (3 * s) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx ⊢
    have := norm_sub_le_norm_sub_add_norm_sub x y ζ
    linarith
  have hBζ_sub : closedBall ζ (3 * s) ⊆ closedBall y (5 * s) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx ⊢
    have := norm_sub_le_norm_sub_add_norm_sub x ζ y
    have h' : ‖ζ - y‖ = ‖y - ζ‖ := norm_sub_rev ζ y
    linarith
  have hs_le : s ≤ ρ / 2 := by linarith
  have h5s_le : 5 * s ≤ ρ / 2 := by linarith
  have hlow := (hpin U V H δ ρ hδ hδP hA y hyn s hs hs_le).2 hyV
  have hup := (hpin U V H δ ρ hδ hδP hA y hyn (5 * s) (by positivity) h5s_le).1
  have hfin5 : V.weight (closedBall y (5 * s)) < ⊤ := lt_of_le_of_lt hup ENNReal.ofReal_lt_top
  have hfin3 : V.weight (closedBall ζ (3 * s)) < ⊤ := lt_of_le_of_lt (measure_mono hBζ_sub) hfin5
  obtain ⟨Λ, hΛ_def⟩ : ∃ Λ : ℝ, Λ = 4 * p * δ / (p - n) := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ_def]; positivity
  have hΛ1 : Λ ≤ 1 := by
    rw [hΛ_def, div_le_one hpn]
    have h1 : δ ≤ (p - n) / (4 * p) := hκdef ▸ hδκ
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨R, hR_def⟩ : ∃ R : ℝ, R = (1 - 3 * δ) * ρ := ⟨_, rfl⟩
  have hR : 0 < R := by rw [hR_def]; exact mul_pos (by linarith) hρ
  have hRsub : closedBall ζ R ⊆ closedBall 0 ρ := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_closedBall, dist_zero_right]
    have := tri x ζ
    have hRe : R = ρ - 3 * (δ * ρ) := by rw [hR_def]; ring
    rw [hRe] at hx
    linarith
  have h3sR : 3 * s < R := by
    have hRe : R = ρ - 3 * (δ * ρ) := by rw [hR_def]; ring
    rw [hRe]; linarith
  have hmono := (annular_monotonicity_of_allardHypotheses hn hp hδ hA (le_of_eq hΛ_def.symm)
    hΛ1 hR hRsub hs (by linarith) h3sR).2.1
  rw [setIntegral_toMeasure_eq_of_eq_map hPm hVP _
    (measurableSet_closedBall.diff measurableSet_closedBall)] at hmono
  have hnormal : ∀ x, (Pv x).normalProjection (x - ζ) = (x - ζ) - (Pv x).starProjection (x - ζ) :=
    fun x => Submodule.starProjection_orthogonal_val _
  simp only [hnormal] at hmono
  have hmeas : AEStronglyMeasurable (fun x => (Pv x).starProjection) V.weight :=
    Grassmannian.continuous_starProjection.comp_aestronglyMeasurable hPm.aestronglyMeasurable
  have hint : ∀ (T : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))) (K : Set (EuclideanSpace ℝ (Fin (n + ℓ)))),
      IsCompact K → K ⊆ U → IntegrableOn (fun x => ((Pv x).starProjection - T.starProjection).hilbertSchmidtInner
        ((Pv x).starProjection - T.starProjection)) K V.weight :=
    fun T K hK hKU => integrableOn_tilt_of_eq_map hPm hVP T hK hKU
  have hB3sub : closedBall ζ (3 * s) ⊆ U := by
    intro x hx
    apply hρU
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_closedBall, dist_zero_right]
    have := tri x ζ
    linarith
  have hτ := hint T (closedBall ζ (3 * s)) (isCompact_closedBall _ _) hB3sub
  obtain ⟨hIi, hIb⟩ := hole_normal_part_bound n ℓ V.weight (fun x => (Pv x).starProjection) T F ε (3 * s) ζ
    hmeas hFc.measurableSet hcone hζF hfin3 hτ
  have hJ := hole_annulus_integral_le n ℓ V.weight
    (fun x => ‖(x - ζ) - (Pv x).starProjection (x - ζ)‖ ^ 2) ζ (n + 2) s (3 * s) hs
    (fun x => sq_nonneg _) hIi
  beta_reduce at hJ
  set I := ∫ x in closedBall ζ (3 * s), ‖(x - ζ) - (Pv x).starProjection (x - ζ)‖ ^ 2 ∂V.weight with hI_def
  set J := ∫ x in closedBall ζ (3 * s) \ closedBall ζ s,
    ‖(x - ζ) - (Pv x).starProjection (x - ζ)‖ ^ 2 / ‖x - ζ‖ ^ (n + 2) ∂V.weight with hJ_def
  set m3 := V.weight.real (closedBall ζ (3 * s)) with hm3_def
  set M := V.weight.real (closedBall ζ (3 * s) \ F) with hM_def
  set t := ∫ x in closedBall ζ (3 * s), ((Pv x).starProjection - T.starProjection).hilbertSchmidtInner ((Pv x).starProjection - T.starProjection) ∂V.weight
    with ht_def
  clear_value I J m3 M t
  have hBs0' : V.weight.real (closedBall ζ s) = 0 := by simp [Measure.real, hBs0]
  have f1 : m3 / (3 * s) ^ n ≤ 2 * Real.exp Λ * Λ + Real.exp (2 * Λ) * J := by
    have h := hmono
    rw [hBs0', zero_div, mul_zero, zero_add] at h
    exact h
  have f3 : euclideanUnitBallVolume n * s ^ n / 2 ≤ m3 := by
    have h1 : ENNReal.ofReal (euclideanUnitBallVolume n * s ^ n / 2) ≤ V.weight (closedBall ζ (3 * s)) :=
      le_trans hlow (measure_mono hBy_sub)
    rw [hm3_def, Measure.real]
    exact (ENNReal.ofReal_le_iff_le_toReal hfin3.ne).mp h1
  have f4 : m3 ≤ 2 * euclideanUnitBallVolume n * (5 * s) ^ n := by
    have h1 : V.weight (closedBall ζ (3 * s)) ≤ ENNReal.ofReal (2 * euclideanUnitBallVolume n * (5 * s) ^ n) :=
      le_trans (measure_mono hBζ_sub) hup
    rw [hm3_def, Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  have hI0 : 0 ≤ I := by rw [hI_def]; exact integral_nonneg fun x => sq_nonneg _
  have hM0 : 0 ≤ M := by rw [hM_def]; exact ENNReal.toReal_nonneg
  have ht0 : 0 ≤ t := by
    rw [ht_def]; exact integral_nonneg fun x => hilbertSchmidtInner_self_nonneg _
  have f6 : 2 * Real.exp 1 * Λ ≤ euclideanUnitBallVolume n / (4 * 3 ^ n) := by
    have h1 : δ * (3 ^ n * 32 * Real.exp 1 * p) ≤ euclideanUnitBallVolume n * (p - n) := by
      have h2 := hδ3
      rw [hδ₃_def, le_div_iff₀ (by positivity)] at h2
      exact h2
    rw [hΛ_def, le_div_iff₀ (by positivity)]
    have h3 : 2 * Real.exp 1 * (4 * p * δ / (p - n)) * (4 * 3 ^ n) =
        δ * (3 ^ n * 32 * Real.exp 1 * p) / (p - n) := by
      field_simp
      ring
    rw [h3, div_le_iff₀ hpn]
    linarith
  have hexpΛ : Real.exp Λ ≤ Real.exp 1 := Real.exp_le_exp.mpr hΛ1
  have hexp2Λ : Real.exp (2 * Λ) ≤ Real.exp 1 ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
    exact mul_le_mul hexpΛ hexpΛ (Real.exp_pos _).le he.le
  have h3s : (3 * s) ^ n = 3 ^ n * s ^ n := mul_pow 3 s n
  have h5s : (5 * s) ^ n = 5 ^ n * s ^ n := mul_pow 5 s n
  have hsn2 : s ^ (n + 2) = s ^ n * s ^ 2 := pow_add s n 2
  have hX : 0 < s ^ n := pow_pos hs n
  have g1 : m3 / (3 * s) ^ n ≤ 2 * Real.exp 1 * Λ + Real.exp 1 ^ 2 * ((s ^ (n + 2))⁻¹ * I) := by
    have hJ0 : 0 ≤ (s ^ (n + 2))⁻¹ * I := mul_nonneg (inv_nonneg.mpr (by positivity)) hI0
    have k1 : 2 * Real.exp Λ * Λ ≤ 2 * Real.exp 1 * Λ :=
      mul_le_mul_of_nonneg_right (by linarith) hΛ0
    have k2 : Real.exp (2 * Λ) * J ≤ Real.exp (2 * Λ) * ((s ^ (n + 2))⁻¹ * I) :=
      mul_le_mul_of_nonneg_left hJ (Real.exp_pos _).le
    have k3 : Real.exp (2 * Λ) * ((s ^ (n + 2))⁻¹ * I) ≤ Real.exp 1 ^ 2 * ((s ^ (n + 2))⁻¹ * I) :=
      mul_le_mul_of_nonneg_right hexp2Λ hJ0
    linarith
  have g2 : euclideanUnitBallVolume n / (2 * 3 ^ n) ≤ m3 / (3 * s) ^ n := by
    rw [h3s, div_le_div_iff₀ (by positivity) (by positivity)]
    have k := mul_le_mul_of_nonneg_left f3 h3n.le
    have k' : 3 ^ n * (euclideanUnitBallVolume n * s ^ n / 2) * 2 = euclideanUnitBallVolume n * (3 ^ n * s ^ n) := by ring
    linarith [k, k']
  have g3 : euclideanUnitBallVolume n * s ^ (n + 2) ≤ 4 * 3 ^ n * Real.exp 1 ^ 2 * I := by
    have k1 : euclideanUnitBallVolume n / (4 * 3 ^ n) ≤ Real.exp 1 ^ 2 * ((s ^ (n + 2))⁻¹ * I) := by
      have : euclideanUnitBallVolume n / (2 * 3 ^ n) =
          euclideanUnitBallVolume n / (4 * 3 ^ n) + euclideanUnitBallVolume n / (4 * 3 ^ n) := by
        field_simp
        ring
      linarith
    have hpos : 0 < s ^ (n + 2) := by positivity
    rw [div_le_iff₀ (by positivity)] at k1
    have k2 : Real.exp 1 ^ 2 * ((s ^ (n + 2))⁻¹ * I) * (4 * 3 ^ n) =
        4 * 3 ^ n * Real.exp 1 ^ 2 * I / s ^ (n + 2) := by
      field_simp
    rw [k2, le_div_iff₀ hpos] at k1
    linarith
  have g4 : I ≤ 18 * s ^ 2 * (ε ^ 2 * (2 * euclideanUnitBallVolume n * 5 ^ n * s ^ n) + M + t) := by
    have k : ε ^ 2 * m3 ≤ ε ^ 2 * (2 * euclideanUnitBallVolume n * 5 ^ n * s ^ n) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg ε)
      have := f4
      rw [h5s] at this
      linarith
    calc I ≤ 2 * (3 * s) ^ 2 * (ε ^ 2 * m3 + M + t) := hIb
      _ ≤ 2 * (3 * s) ^ 2 * (ε ^ 2 * (2 * euclideanUnitBallVolume n * 5 ^ n * s ^ n) + M + t) := by
        gcongr
      _ = 18 * s ^ 2 * (ε ^ 2 * (2 * euclideanUnitBallVolume n * 5 ^ n * s ^ n) + M + t) := by ring
  have g5 : s ^ n ≤ 2 * A8 * (M + t) := by
    have hs2 : 0 < s ^ 2 := by positivity
    have k : euclideanUnitBallVolume n * s ^ n * s ^ 2 ≤
        72 * 3 ^ n * Real.exp 1 ^ 2 * (ε ^ 2 * (2 * euclideanUnitBallVolume n * 5 ^ n * s ^ n) + M + t) * s ^ 2 := by
      have h1 := g3
      rw [hsn2] at h1
      have h2 : 4 * 3 ^ n * Real.exp 1 ^ 2 * I ≤
          4 * 3 ^ n * Real.exp 1 ^ 2 * (18 * s ^ 2 * (ε ^ 2 * (2 * euclideanUnitBallVolume n * 5 ^ n * s ^ n) + M + t)) :=
        mul_le_mul_of_nonneg_left g4 (by positivity)
      have h3 : euclideanUnitBallVolume n * (s ^ n * s ^ 2) = euclideanUnitBallVolume n * s ^ n * s ^ 2 := by ring
      have h4 : 4 * 3 ^ n * Real.exp 1 ^ 2 *
          (18 * s ^ 2 * (ε ^ 2 * (2 * euclideanUnitBallVolume n * 5 ^ n * s ^ n) + M + t)) =
          72 * 3 ^ n * Real.exp 1 ^ 2 * (ε ^ 2 * (2 * euclideanUnitBallVolume n * 5 ^ n * s ^ n) + M + t) * s ^ 2 := by
        ring
      linarith
    have k2 : euclideanUnitBallVolume n * s ^ n ≤
        72 * 3 ^ n * Real.exp 1 ^ 2 * (ε ^ 2 * (2 * euclideanUnitBallVolume n * 5 ^ n * s ^ n) + M + t) :=
      le_of_mul_le_mul_right k hs2
    have hA8ω : A8 * euclideanUnitBallVolume n = 72 * 3 ^ n * Real.exp 1 ^ 2 := by
      rw [hA8def]; field_simp
    have hhalf : A8 * (ε ^ 2 * (2 * euclideanUnitBallVolume n * 5 ^ n)) = 1 / 2 := by
      rw [hε2]; field_simp; ring
    have k3 : s ^ n ≤ A8 * (ε ^ 2 * (2 * euclideanUnitBallVolume n * 5 ^ n * s ^ n) + M + t) := by
      have k4 : euclideanUnitBallVolume n * s ^ n ≤
          euclideanUnitBallVolume n * (A8 * (ε ^ 2 * (2 * euclideanUnitBallVolume n * 5 ^ n * s ^ n) + M + t)) := by
        calc euclideanUnitBallVolume n * s ^ n
            ≤ 72 * 3 ^ n * Real.exp 1 ^ 2 * (ε ^ 2 * (2 * euclideanUnitBallVolume n * 5 ^ n * s ^ n) + M + t) := k2
          _ = euclideanUnitBallVolume n * (A8 * (ε ^ 2 * (2 * euclideanUnitBallVolume n * 5 ^ n * s ^ n) + M + t)) := by
            rw [← hA8ω]; ring
      exact le_of_mul_le_mul_left k4 hω
    have k5 : A8 * (ε ^ 2 * (2 * euclideanUnitBallVolume n * 5 ^ n * s ^ n) + M + t) =
        s ^ n / 2 + A8 * (M + t) := by
      have : A8 * (ε ^ 2 * (2 * euclideanUnitBallVolume n * 5 ^ n * s ^ n)) = s ^ n / 2 := by
        calc A8 * (ε ^ 2 * (2 * euclideanUnitBallVolume n * 5 ^ n * s ^ n))
            = A8 * (ε ^ 2 * (2 * euclideanUnitBallVolume n * 5 ^ n)) * s ^ n := by ring
          _ = s ^ n / 2 := by rw [hhalf]; ring
      linear_combination this
    linarith
  have hMfin : V.weight (closedBall ζ (3 * s) \ F) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono sdiff_subset) hfin3).ne
  have hMeq : V.weight (closedBall ζ (3 * s) \ F) = ENNReal.ofReal M := by
    rw [hM_def, Measure.real, ENNReal.ofReal_toReal hMfin]
  rw [hMeq, ← ENNReal.ofReal_add hM0 ht0, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal g5

private theorem euclideanHausdorffMeasure_graphOver_diff_support_le : ∀ (n ℓ : ℕ), 1 ≤ n → ∀ p : ℝ, (n : ℝ) < p → ∃ ε δ₀ C₀ : ℝ, 0 < ε ∧ 0 < δ₀ ∧ 0 ≤ C₀ ∧ ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U) (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (δ ρ : ℝ), 0 < δ → δ ≤ δ₀ → V.allardHypotheses H p δ ρ → ∀ Pv : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))), AEMeasurable Pv V.weight → V.toMeasure = V.weight.map (fun x ↦ (x, Pv x)) → ∀ (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)), (∀ x z, ‖f x - f z‖ ≤ ε * ‖x - z‖) → (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ * ρ / 2), ‖f x‖ ≤ δ * ρ / 32) → (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (closedBall 0 (δ * ρ / 2) ∩ (q '' graphOver f (closedBall 0 (δ * ρ / 2)) \ V.supportInDomain)) ≤ ENNReal.ofReal C₀ * (V.weight (closedBall 0 (3 * (δ * ρ) / 4) \ q '' graphOver f univ) + ENNReal.ofReal (∫ x in closedBall 0 (δ * ρ), ((Pv x).starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner ((Pv x).starProjection - (rotatedPlane q).starProjection) ∂V.weight)) := by
  have graph_geometry : ∀ (n ℓ : ℕ) (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (ε : ℝ),
      0 ≤ ε → (∀ x z, ‖f x - f z‖ ≤ ε * ‖x - z‖) →
      (∀ (a a' : EuclideanSpace ℝ (Fin n)) (b b' : EuclideanSpace ℝ (Fin ℓ)),
        (EuclideanSpace.finAddEquivProd.symm (a, b)) - (EuclideanSpace.finAddEquivProd.symm (a', b')) = (EuclideanSpace.finAddEquivProd.symm ((a - a'), (b - b')))) →
      (∀ (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin ℓ)), ‖(EuclideanSpace.finAddEquivProd.symm (a, b))‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2) →
      Continuous (fun a : EuclideanSpace ℝ (Fin n) => q ((EuclideanSpace.finAddEquivProd.symm (a, (f a))))) ∧ IsClosed (q '' graphOver f univ) ∧
      (∀ x ∈ q '' graphOver f univ, ∀ z ∈ q '' graphOver f univ,
        ‖(x - z) - (rotatedPlane q).starProjection (x - z)‖ ≤ ε * ‖x - z‖) ∧
      (∀ (a : EuclideanSpace ℝ (Fin n)) (t : ℝ), q '' graphOver f univ ∩ closedBall (q ((EuclideanSpace.finAddEquivProd.symm (a, (f a))))) t ⊆
        q '' graphOver f (closedBall a t)) ∧
      ∀ (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin ℓ)), ‖q ((EuclideanSpace.finAddEquivProd.symm (a, b)))‖ ≤ ‖a‖ + ‖b‖ := by
    intro n ℓ q f ε hε hf hi hii
    set g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + ℓ)) := fun a => q ((EuclideanSpace.finAddEquivProd.symm (a, (f a)))) with hg_def
    have hdiff : ∀ a a', g a - g a' = q ((EuclideanSpace.finAddEquivProd.symm ((a - a'), (f a - f a')))) := by
      intro a a'
      simp only [hg_def, ← map_sub, hi]
    have hdist : ∀ a a', ‖g a - g a'‖ ^ 2 = ‖a - a'‖ ^ 2 + ‖f a - f a'‖ ^ 2 := by
      intro a a'
      rw [hdiff, LinearIsometryEquiv.norm_map, hii]
    have hlow : ∀ a a', ‖a - a'‖ ≤ ‖g a - g a'‖ := by
      intro a a'
      have h := hdist a a'
      have h' : ‖a - a'‖ ^ 2 ≤ ‖g a - g a'‖ ^ 2 := by nlinarith [sq_nonneg ‖f a - f a'‖]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h'
    have hup : ∀ a a', ‖g a - g a'‖ ≤ (1 + ε) * ‖a - a'‖ := by
      intro a a'
      have h1 := hdist a a'
      have h2 := hf a a'
      have hn1 := norm_nonneg (a - a')
      have hn2 := norm_nonneg (f a - f a')
      have h3 : ‖g a - g a'‖ ^ 2 ≤ ((1 + ε) * ‖a - a'‖) ^ 2 := by
        rw [h1]
        have : ‖f a - f a'‖ ^ 2 ≤ (ε * ‖a - a'‖) ^ 2 := pow_le_pow_left₀ hn2 h2 2
        nlinarith [mul_nonneg hε hn1]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h3
    have hlip : LipschitzWith (Real.toNNReal (1 + ε)) g := by
      apply LipschitzWith.of_dist_le_mul
      intro a a'
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by linarith)]
      exact hup a a'
    have hrange : q '' graphOver f univ = range g := by
      ext w
      simp only [graphOver, image_univ, mem_image, mem_range, hg_def]
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact ⟨a, rfl⟩
      · rintro ⟨a, rfl⟩
        exact ⟨_, ⟨a, rfl⟩, rfl⟩
    have hmem : ∀ x ∈ q '' graphOver f univ, ∃ a, g a = x := by
      intro x hx
      rw [hrange] at hx
      exact hx
    have hfL : LipschitzWith (Real.toNNReal ε) f := LipschitzWith.of_dist_le_mul fun x z => by
      rw [Real.coe_toNNReal _ hε, dist_eq_norm, dist_eq_norm]
      exact hf x z
    have hcl := isClosed_image_graphOver_univ_of_lipschitzWith n ℓ q f hfL
    have hch := norm_sub_starProjection_rotatedPlane_le_of_lipschitzWith n ℓ q f hε hfL
    refine ⟨hlip.continuous, hcl, hch, ?_, ?_⟩
    · intro a t x hx
      obtain ⟨a'', rfl⟩ := hmem x hx.1
      have hd : ‖a'' - a‖ ≤ t := (hlow a'' a).trans (by rw [← dist_eq_norm]; exact hx.2)
      exact ⟨(EuclideanSpace.finAddEquivProd.symm (a'', (f a''))),
        ⟨a'', by rw [mem_closedBall, dist_eq_norm]; exact hd, rfl⟩, rfl⟩
    · intro a b
      rw [LinearIsometryEquiv.norm_map]
      have h := hii a b
      have hab : ‖(EuclideanSpace.finAddEquivProd.symm (a, b))‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
        rw [h]; nlinarith [norm_nonneg a, norm_nonneg b]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hab
  have path_point : ∀ (n ℓ : ℕ) (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)),
      Continuous (fun a : EuclideanSpace ℝ (Fin n) => q ((EuclideanSpace.finAddEquivProd.symm (a, (f a))))) →
      (∀ (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin ℓ)), ‖q ((EuclideanSpace.finAddEquivProd.symm (a, b)))‖ ≤ ‖a‖ + ‖b‖) →
      ∀ (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))), (0 : EuclideanSpace ℝ (Fin (n + ℓ))) ∈ S → ∀ (R c d : ℝ),
      (∀ a ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, ‖f a‖ ≤ c) → c ≤ d →
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, d ≤ infDist (q ((EuclideanSpace.finAddEquivProd.symm (x, (f x))))) S →
      ∃ a ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        infDist (q ((EuclideanSpace.finAddEquivProd.symm (a, (f a))))) S = d ∧ ‖q ((EuclideanSpace.finAddEquivProd.symm (a, (f a))))‖ ≤ R + c := by
    intro n ℓ q f hg hnorm S hS R c d hfc hcd x hx hd
    have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
    have hR : 0 ≤ R := (norm_nonneg x).trans hxR
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
      intro t ht
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ = ‖x‖ := one_mul _
        _ ≤ R := hxR
    have hcont : Continuous (fun t : ℝ => infDist (q ((EuclideanSpace.finAddEquivProd.symm ((t • x), (f (t • x)))))) S) :=
      (continuous_infDist_pt S).comp (hg.comp (continuous_id.smul continuous_const))
    have h0 : infDist (q ((EuclideanSpace.finAddEquivProd.symm (((0 : ℝ) • x), (f ((0 : ℝ) • x)))))) S ≤ d := by
      rw [zero_smul]
      calc infDist (q ((EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), (f 0))))) S ≤ dist (q ((EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), (f 0))))) 0 :=
            infDist_le_dist_of_mem hS
        _ = ‖q ((EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), (f 0))))‖ := dist_zero_right _
        _ ≤ ‖(0 : EuclideanSpace ℝ (Fin n))‖ + ‖f 0‖ := hnorm 0 (f 0)
        _ ≤ c := by rw [norm_zero, zero_add]; exact hfc 0 (mem_closedBall_self hR)
        _ ≤ d := hcd
    have h1 : d ≤ infDist (q ((EuclideanSpace.finAddEquivProd.symm (((1 : ℝ) • x), (f ((1 : ℝ) • x)))))) S := by
      rw [one_smul]; exact hd
    obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn ⟨h0, h1⟩
    refine ⟨t • x, hseg t ht, hteq, ?_⟩
    calc ‖q ((EuclideanSpace.finAddEquivProd.symm ((t • x), (f (t • x)))))‖ ≤ ‖t • x‖ + ‖f (t • x)‖ := hnorm _ _
      _ ≤ R + c := add_le_add (mem_closedBall_zero_iff.mp (hseg t ht)) (hfc _ (hseg t ht))
  intro n ℓ hn p hp
  obtain ⟨εh, δh, Ch, hεh, hδh, hCh, hhole⟩ := hole_bound_of_cone n ℓ hn p hp
  have hω : 0 < euclideanUnitBallVolume n := by
    exact euclideanUnitBallVolume_pos n
  set K : ℝ := 2 ^ ((n : ℝ) / 2) * euclideanUnitBallVolume n
  have hK : 0 ≤ K := by positivity
  refine ⟨min εh 1, min δh (1 / 8), K * 16 ^ n * Ch, lt_min hεh one_pos, lt_min hδh (by norm_num),
    by positivity, ?_⟩
  intro U V H δ ρ hδ hδ₀ hA Pv hPm hVP q f hf hfb
  have hA' := hA
  obtain ⟨hρ, -, -, h0, hρU, -, -⟩ := hA'
  have hδ8 : δ ≤ 1 / 8 := le_trans hδ₀ (min_le_right _ _)
  have hδh' : δ ≤ δh := le_trans hδ₀ (min_le_left _ _)
  set σ : ℝ := δ * ρ with hσ_def
  have hσ : 0 < σ := mul_pos hδ hρ
  have hσρ : σ ≤ ρ := by
    have : δ * ρ ≤ 1 / 8 * ρ := mul_le_mul_of_nonneg_right hδ8 hρ.le
    linarith
  set μ := V.weight
  set P := (rotatedPlane q).starProjection
  set τ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ := fun x => ((Pv x).starProjection - P).hilbertSchmidtInner ((Pv x).starProjection - P) with hτ_def
  have hτ : ∀ x, 0 ≤ τ x := by
    intro x
    exact hilbertSchmidtInner_self_nonneg _
  have hint : ∀ (T : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))) (K : Set (EuclideanSpace ℝ (Fin (n + ℓ)))),
      IsCompact K → K ⊆ U → IntegrableOn (fun x => ((Pv x).starProjection - T.starProjection).hilbertSchmidtInner
        ((Pv x).starProjection - T.starProjection)) K V.weight :=
    fun T K hK hKU => integrableOn_tilt_of_eq_map hPm hVP T hK hKU
  have hintB : ∀ (c : EuclideanSpace ℝ (Fin (n + ℓ))) (r : ℝ), closedBall c r ⊆ closedBall 0 ρ →
      IntegrableOn τ (closedBall c r) μ :=
    fun c r h => hint (rotatedPlane q) _ (isCompact_closedBall c r) (h.trans hρU)
  set I : ℝ := ∫ x in closedBall 0 σ, τ x ∂μ
  have hImono : ∀ (c : EuclideanSpace ℝ (Fin (n + ℓ))) (r : ℝ), closedBall c r ⊆ closedBall 0 σ →
      ∫ x in closedBall c r, τ x ∂μ ≤ I := by
    intro c r h
    exact setIntegral_mono_set (hintB 0 σ (closedBall_subset_closedBall hσρ))
      (ae_of_all _ hτ) (LE.le.eventuallySubset h)
  set ε := min εh 1
  have hε0 : 0 ≤ ε := (lt_min hεh one_pos).le
  have hεh' : ε ≤ εh := min_le_left _ _
  have hε1 : ε ≤ 1 := min_le_right _ _
  obtain ⟨gi, gii, -, -⟩ := graph_coordinates n ℓ q
  obtain ⟨gcont, gclosed, gcone, gloc, gnorm⟩ := graph_geometry n ℓ q f ε hε0 hf gi gii
  set Fhat := q '' graphOver f univ
  have hcone_h : ∀ x ∈ Fhat, ∀ z ∈ Fhat, ‖(x - z) - P (x - z)‖ ≤ εh * ‖x - z‖ :=
    fun x hx z hz => (gcone x hx z hz).trans (mul_le_mul_of_nonneg_right hεh' (norm_nonneg _))
  have hf1 : ∀ x z, ‖f x - f z‖ ≤ ‖x - z‖ :=
    fun x z => (hf x z).trans (mul_le_of_le_one_left (norm_nonneg _) hε1)
  have hmemF : ∀ a : EuclideanSpace ℝ (Fin n), q ((EuclideanSpace.finAddEquivProd.symm (a, (f a)))) ∈ Fhat :=
    fun a => ⟨(EuclideanSpace.finAddEquivProd.symm (a, (f a))), ⟨a, mem_univ _, rfl⟩, rfl⟩
  set F := q '' graphOver f (closedBall 0 (σ / 2))
  set Z := closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (σ / 2) ∩ (F \ V.supportInDomain)
  have hZF : ∀ ζ ∈ Z, ∃ a ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (σ / 2), q ((EuclideanSpace.finAddEquivProd.symm (a, (f a)))) = ζ := by
    intro ζ hζ
    obtain ⟨w, ⟨a, ha, hw⟩, hqw⟩ := hζ.2.1
    exact ⟨a, ha, by subst hw; exact hqw⟩
  have hZpos : ∀ ζ ∈ Z, 0 < infDist ζ V.supportInDomain := by
    intro ζ hζ
    have hζU : ζ ∈ U := hρU (closedBall_subset_closedBall (by linarith) hζ.1)
    have hsub : V.supportInDomain ⊆ V.weight.support := fun x hx => hx.2
    have hζ' : ζ ∉ V.weight.support := fun h => hζ.2.2 ⟨hζU, h⟩
    have hne : V.supportInDomain.Nonempty := ⟨0, h0⟩
    have hpos : 0 < infDist ζ V.weight.support :=
      (infDist_pos_iff_notMem_closure (hne.mono hsub)).mp
        (by rwa [Measure.isClosed_support.closure_eq])
    exact hpos.trans_le (infDist_le_infDist_of_subset hsub hne)
  by_cases hfar : ∃ ζ ∈ Z, σ / 16 < infDist ζ V.supportInDomain
  · obtain ⟨ζ, hζZ, hζfar⟩ := hfar
    obtain ⟨x, hx, hxζ⟩ := hZF ζ hζZ
    obtain ⟨a, ha, hda, hna⟩ := path_point n ℓ q f gcont gnorm V.supportInDomain h0
      (σ / 2) (σ / 32) (σ / 16) hfb (by linarith) x hx (by rw [hxζ]; exact hζfar.le)
    have hhn : ‖q ((EuclideanSpace.finAddEquivProd.symm (a, (f a))))‖ ≤ 17 * σ / 32 := by linarith
    have hh := hhole U V H δ ρ hδ hδh' hA Pv hPm hVP (rotatedPlane q) Fhat gclosed hcone_h
      (q ((EuclideanSpace.finAddEquivProd.symm (a, (f a))))) (hmemF a) hhn (by rw [hda]; positivity) (by rw [hda])
    rw [hda] at hh
    have hsub1 : closedBall (q ((EuclideanSpace.finAddEquivProd.symm (a, (f a))))) (3 * (σ / 16 / 2)) ⊆
        closedBall 0 (3 * σ / 4) := by
      apply closedBall_subset_closedBall'
      rw [dist_zero_right]
      linarith
    have hsub2 : closedBall (q ((EuclideanSpace.finAddEquivProd.symm (a, (f a))))) (3 * (σ / 16 / 2)) ⊆ closedBall 0 σ := by
      apply closedBall_subset_closedBall'
      rw [dist_zero_right]
      linarith
    have hgm := euclideanHausdorffMeasure_rotated_graphOver_le n ℓ hn q f hf1 0 (σ / 2) (by positivity)
    calc (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) Z ≤ (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) F :=
          measure_mono (fun y hy => hy.2.1)
      _ ≤ ENNReal.ofReal (K * (σ / 2) ^ n) := hgm
      _ = ENNReal.ofReal (K * 16 ^ n) * ENNReal.ofReal ((σ / 16 / 2) ^ n) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show σ / 2 = 16 * (σ / 16 / 2) by ring, mul_pow]
          ring
      _ ≤ ENNReal.ofReal (K * 16 ^ n) * (ENNReal.ofReal Ch *
            (μ (closedBall (q ((EuclideanSpace.finAddEquivProd.symm (a, (f a))))) (3 * (σ / 16 / 2)) \ Fhat) +
              ENNReal.ofReal
                (∫ x in closedBall (q ((EuclideanSpace.finAddEquivProd.symm (a, (f a))))) (3 * (σ / 16 / 2)), τ x ∂μ))) := by
          gcongr
      _ ≤ ENNReal.ofReal (K * 16 ^ n) * (ENNReal.ofReal Ch *
            (μ (closedBall 0 (3 * σ / 4) \ Fhat) + ENNReal.ofReal I)) := by
          have h2 := hImono _ _ hsub2
          gcongr
      _ = ENNReal.ofReal (K * 16 ^ n * Ch) *
            (μ (closedBall 0 (3 * σ / 4) \ Fhat) + ENNReal.ofReal I) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  · push Not at hfar
    set W := closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (3 * σ / 4)
    set Ψ : Measure (EuclideanSpace ℝ (Fin (n + ℓ))) := μ.restrict Fhatᶜ + μ.withDensity (fun x => ENNReal.ofReal (τ x))
      with hΨ_def
    have hΨapp : ∀ B : Set (EuclideanSpace ℝ (Fin (n + ℓ))), MeasurableSet B → IntegrableOn τ B μ →
        Ψ B = μ (B \ Fhat) + ENNReal.ofReal (∫ x in B, τ x ∂μ) := by
      intro B hB hintB'
      rw [hΨ_def, Measure.add_apply, Measure.restrict_apply hB, withDensity_apply _ hB, ← Set.sdiff_eq,
        ofReal_integral_eq_lintegral_ofReal hintB' (ae_of_all _ hτ)]
    set r : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ := fun y => 3 * (infDist y V.supportInDomain / 2) with hr_def
    set M : ℝ≥0∞ := ENNReal.ofReal (K * 15 ^ n * Ch) with hM_def
    have hv := measure_le_of_vitali_closedBall_bound (n + ℓ) (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) Ψ Z W r (3 * σ / 32)
      M ?_
    · have hWρ : W ⊆ closedBall 0 ρ := closedBall_subset_closedBall (by linarith)
      have hΨW : Ψ W = μ (W \ Fhat) + ENNReal.ofReal (∫ x in W, τ x ∂μ) :=
        hΨapp W measurableSet_closedBall (hintB 0 _ hWρ)
      calc (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) Z ≤ M * Ψ W := hv
        _ = M * (μ (W \ Fhat) + ENNReal.ofReal (∫ x in W, τ x ∂μ)) := by rw [hΨW]
        _ ≤ ENNReal.ofReal (K * 16 ^ n * Ch) * (μ (W \ Fhat) + ENNReal.ofReal I) := by
          gcongr
          · rw [hM_def]
            apply ENNReal.ofReal_le_ofReal
            gcongr
            norm_num
          · exact hImono _ _ (closedBall_subset_closedBall (by linarith))
    · intro y hy
      have hd0 := hZpos y hy
      have hd1 := hfar y hy
      have hyn : dist y 0 ≤ σ / 2 := hy.1
      obtain ⟨a, ha, hay⟩ := hZF y hy
      refine ⟨by simp only [hr_def]; positivity, by simp only [hr_def]; linarith, ?_, ?_⟩
      · apply closedBall_subset_closedBall'
        simp only [hr_def]
        linarith
      · have hball : closedBall y (r y) ⊆ closedBall 0 ρ := by
          apply closedBall_subset_closedBall'
          simp only [hr_def]
          linarith
        have hΨy : Ψ (closedBall y (r y)) = μ (closedBall y (r y) \ Fhat) +
            ENNReal.ofReal (∫ x in closedBall y (r y), τ x ∂μ) :=
          hΨapp _ measurableSet_closedBall (hintB y _ hball)
        have hyF : y ∈ Fhat := by rw [← hay]; exact hmemF a
        have hhy := hhole U V H δ ρ hδ hδh' hA Pv hPm hVP (rotatedPlane q) Fhat gclosed hcone_h
          y hyF (by have := mem_closedBall_zero_iff.mp hy.1; linarith [hσ_def]) hd0
          (by linarith [hσ_def])
        have hsubZ : Z ∩ closedBall y (5 * r y) ⊆ q '' graphOver f (closedBall a (5 * r y)) := by
          intro w hw
          have hwF : w ∈ Fhat := image_mono (image_mono (subset_univ _)) hw.1.2.1
          exact gloc a (5 * r y) ⟨hwF, by rw [hay]; exact hw.2⟩
        have hgm := euclideanHausdorffMeasure_rotated_graphOver_le n ℓ hn q f hf1 a (5 * r y)
          (by simp only [hr_def]; positivity)
        calc (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (Z ∩ closedBall y (5 * r y))
            ≤ (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (q '' graphOver f (closedBall a (5 * r y))) :=
              measure_mono hsubZ
          _ ≤ ENNReal.ofReal (K * (5 * r y) ^ n) := hgm
          _ = ENNReal.ofReal (K * 15 ^ n) * ENNReal.ofReal ((infDist y V.supportInDomain / 2) ^ n) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              simp only [hr_def]
              rw [show 5 * (3 * (infDist y V.supportInDomain / 2)) = 15 * (infDist y V.supportInDomain / 2) by ring,
                mul_pow]
              ring
          _ ≤ ENNReal.ofReal (K * 15 ^ n) * (ENNReal.ofReal Ch *
                (μ (closedBall y (3 * (infDist y V.supportInDomain / 2)) \ Fhat) +
                  ENNReal.ofReal
                    (∫ x in closedBall y (3 * (infDist y V.supportInDomain / 2)), τ x ∂μ))) := by
              gcongr
          _ = M * Ψ (closedBall y (r y)) := by
              rw [hΨy, hM_def, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

theorem lipschitz_approximation {n ℓ : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : (n : ℝ) < p) :
    ∃ β C : ℝ, 0 < β ∧ β ≤ 1 / 4 ∧ ∀ L K : ℝ, 0 < L → L ≤ 1 → 0 ≤ K →
      ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U)
        (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (δ ρ : ℝ),
        0 < δ → δ ≤ (β * L) ^ (2 * n + 2) → V.allardHypotheses H p δ ρ →
        ∀ q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)),
          (∀ x ∈ V.supportInDomain ∩ closedBall 0 (2 * (δ * ρ)),
            infDist x (rotatedPlane q : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤
              K * δ ^ (1 / (2 * (n : ℝ) + 2)) * (δ * ρ)) →
          ∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ),
            LipschitzOnWith (Real.toNNReal L) f (closedBall 0 (δ * ρ / 2)) ∧
            (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ * ρ / 2),
              ‖f x‖ ≤ K * δ ^ (1 / (2 * (n : ℝ) + 2)) * (δ * ρ)) ∧
            V.weight (closedBall 0 (δ * ρ / 2) ∩
                (V.supportInDomain \ q '' graphOver f (closedBall 0 (δ * ρ / 2)))) +
              (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (closedBall 0 (δ * ρ / 2) ∩
                (q '' graphOver f (closedBall 0 (δ * ρ / 2)) \ V.supportInDomain)) ≤
              ENNReal.ofReal (C * (L ^ 2)⁻¹ * ∫ z in closedBall 0 (δ * ρ) ×ˢ
                  (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))),
                (z.2.starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner
                  (z.2.starProjection - (rotatedPlane q).starProjection) ∂V.toMeasure) := by
  obtain ⟨δP, hδP, -, hPD⟩ := weight_closedBall_bounds_of_allardHypotheses n ℓ hn p hp
  obtain ⟨δ₇, C₇, hδ₇, hC₇, hGC⟩ := weight_badTiltSet_le n ℓ hn p hp
  obtain ⟨C₈, δ₈, hC₈, hδ₈, hGF⟩ :=
    height_and_chord_le_of_small_tilt n ℓ hn p hp
  obtain ⟨ε₁₀, δ₁₀, C₁₀, hε₁₀, hδ₁₀, hC₁₀, hGH⟩ :=
    euclideanHausdorffMeasure_graphOver_diff_support_le n ℓ hn p hp
  have hω : 0 < euclideanUnitBallVolume n :=
    euclideanUnitBallVolume_pos n
  obtain ⟨β, hβ0, hβ4, hβD, hβC₈, hβc⟩ : ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 4 ∧
      β ≤ min (min δP δ₇) (min δ₈ δ₁₀) ∧ C₈ * β ≤ 1 / 32 ∧
      2 * Real.sqrt ℓ * C₈ * β ≤ min 1 ε₁₀ := by
    have hc : 0 ≤ 2 * Real.sqrt ℓ * C₈ := by positivity
    have hm : 0 < min 1 ε₁₀ := lt_min one_pos hε₁₀
    obtain ⟨β, hβ0, hβ1, hβ2, hβ3⟩ : ∃ β : ℝ, 0 < β ∧
        β ≤ min (1 / 4) (min (min δP δ₇) (min δ₈ δ₁₀)) ∧ β ≤ 1 / (32 * C₈) ∧
        β ≤ min 1 ε₁₀ / (2 * Real.sqrt ℓ * C₈ + 1) :=
      ⟨min (min (1 / 4) (min (min δP δ₇) (min δ₈ δ₁₀)))
          (min (1 / (32 * C₈)) (min 1 ε₁₀ / (2 * Real.sqrt ℓ * C₈ + 1))),
        lt_min (lt_min (by norm_num) (lt_min (lt_min hδP hδ₇) (lt_min hδ₈ hδ₁₀)))
          (lt_min (by positivity) (by positivity)),
        min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _)⟩
    refine ⟨β, hβ0, hβ1.trans (min_le_left _ _), hβ1.trans (min_le_right _ _), ?_, ?_⟩
    · have h' := (le_div_iff₀ (by positivity)).1 hβ2
      linarith
    · have h' := (le_div_iff₀ (by positivity)).1 hβ3
      linarith
  refine ⟨β, max ((2 * euclideanUnitBallVolume n + 2 ^ ((n : ℝ) / 2) * euclideanUnitBallVolume n) / β ^ 2)
    ((1 + C₁₀) * (C₇ / β ^ 2) + C₁₀), hβ0, hβ4, ?_⟩
  intro L K hL hL1 hK U V H δ ρ hδ hδβL hAll q hK'
  have hAll' := hAll
  obtain ⟨-, -, ⟨M, θ, hVM, -⟩, -⟩ := hAll'
  obtain ⟨Pv, hPm, -, hVP⟩ := hVM.exists_aemeasurable_toMeasure_eq_map
  rw [setIntegral_toMeasure_eq_of_eq_map hPm hVP _ measurableSet_closedBall]
  have hρ : 0 < ρ := hAll.1
  have hσ : 0 < δ * ρ := mul_pos hδ hρ
  have hδβ : δ ≤ β := by
    have h1 : β * L ≤ β := mul_le_of_le_one_right hβ0.le hL1
    have h2 : (β * L) ^ (2 * n + 2) ≤ β * L :=
      pow_le_of_le_one (by positivity) (h1.trans (by linarith)) (by omega)
    linarith
  have hδP' : δ ≤ δP := hδβ.trans (hβD.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδ₇' : δ ≤ δ₇ := hδβ.trans (hβD.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδ₈' : δ ≤ δ₈ := hδβ.trans (hβD.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ₁₀' : δ ≤ δ₁₀ := hδβ.trans (hβD.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδ1 : δ ≤ 1 := by linarith
  set tilt : ℝ := ∫ x in closedBall 0 (δ * ρ),
    ((Pv x).starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner ((Pv x).starProjection - (rotatedPlane q).starProjection) ∂V.weight with htilt
  have ht0 : 0 ≤ tilt := integral_nonneg fun x => hilbertSchmidtInner_self_nonneg _
  have hu1 : 1 ≤ (L ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hL.le hL1)
  by_cases hB : tilt ≤ β ^ 2 * L ^ 2 * (δ * ρ) ^ n
  · obtain ⟨hH, hFlat⟩ := hGF β L hβ0 hL hL1 U V H δ ρ hδ hδ₈' hδβL hAll Pv hPm hVP q hB
    obtain ⟨hsub, hnorm, hsurj, hproj⟩ := graph_coordinates n ℓ q
    have hsurj' : ∀ y : EuclideanSpace ℝ (Fin (n + ℓ)), ∃ (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin ℓ)), y = q ((EuclideanSpace.finAddEquivProd.symm (u, v))) := by
      intro y
      obtain ⟨u, v, h⟩ := hsurj (q.symm y)
      exact ⟨u, v, by rw [← h, LinearIsometryEquiv.apply_symm_apply]⟩
    choose a b hab using hsurj'
    have hgp0 : ∀ v : EuclideanSpace ℝ (Fin ℓ), ‖(EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), v))‖ = ‖v‖ := fun v =>
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by simp)
    have hQy : ∀ y, y - (rotatedPlane q).starProjection y = q ((EuclideanSpace.finAddEquivProd.symm (0, (b y)))) := by
      intro y
      calc y - (rotatedPlane q).starProjection y
          = q ((EuclideanSpace.finAddEquivProd.symm ((a y), (b y)))) -
              (rotatedPlane q).starProjection (q ((EuclideanSpace.finAddEquivProd.symm ((a y), (b y))))) := by rw [← hab y]
        _ = q ((EuclideanSpace.finAddEquivProd.symm ((a y), (b y)))) - q ((EuclideanSpace.finAddEquivProd.symm ((a y), 0))) := by rw [hproj]
        _ = q ((EuclideanSpace.finAddEquivProd.symm ((a y), (b y))) - (EuclideanSpace.finAddEquivProd.symm ((a y), 0))) := (q.map_sub _ _).symm
        _ = q ((EuclideanSpace.finAddEquivProd.symm (0, (b y)))) := by rw [hsub, sub_self, sub_zero]
    have hQdiff : ∀ y z, (y - z) - (rotatedPlane q).starProjection (y - z) =
        q ((EuclideanSpace.finAddEquivProd.symm (0, (b y - b z)))) := by
      intro y z
      rw [map_sub, sub_sub_sub_comm, hQy, hQy, ← q.map_sub, hsub, sub_self]
    have hnormy : ∀ y, ‖y‖ ^ 2 = ‖a y‖ ^ 2 + ‖b y‖ ^ 2 := by
      intro y
      calc ‖y‖ ^ 2 = ‖q ((EuclideanSpace.finAddEquivProd.symm ((a y), (b y))))‖ ^ 2 := by rw [← hab y]
        _ = ‖a y‖ ^ 2 + ‖b y‖ ^ 2 := by rw [q.norm_map, hnorm]
    have hnormdiff : ∀ y z, ‖y - z‖ ^ 2 = ‖a y - a z‖ ^ 2 + ‖b y - b z‖ ^ 2 := by
      intro y z
      have hyz : y - z = q ((EuclideanSpace.finAddEquivProd.symm ((a y - a z), (b y - b z)))) := by
        rw [← hsub, q.map_sub, ← hab y, ← hab z]
      rw [hyz, q.norm_map, hnorm]
    have hbdist : ∀ y, infDist y (rotatedPlane q : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) = ‖b y‖ := by
      intro y
      rw [← (rotatedPlane q).dist_starProjection_eq_infDist y, dist_eq_norm, hQy y, q.norm_map,
        hgp0]
    set G : Set (EuclideanSpace ℝ (Fin (n + ℓ))) := {y | y ∈ V.supportInDomain ∧ ∀ s : ℝ, 0 < s → s ≤ δ * ρ / 2 →
      ∫ x in closedBall y (s / 2), ((Pv x).starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner ((Pv x).starProjection - (rotatedPlane q).starProjection)
        ∂V.weight ≤ β ^ 2 * L ^ 2 * s ^ n}
    set Gb : Set (EuclideanSpace ℝ (Fin (n + ℓ))) := G ∩ closedBall 0 (3 * (δ * ρ) / 4)
    have hκ0 : 0 ≤ C₈ * β * L := by positivity
    have hκ : C₈ * β * L ≤ 1 / 32 := by
      have : C₈ * β * L ≤ C₈ * β := mul_le_of_le_one_right (by positivity) hL1
      linarith
    have hLipG : ∀ y₁ ∈ Gb, ∀ y₂ ∈ Gb, ‖b y₁ - b y₂‖ ≤ 2 * (C₈ * β * L) * ‖a y₁ - a y₂‖ := by
      rintro y₁ ⟨⟨hy₁s, hy₁g⟩, hy₁b⟩ y₂ ⟨⟨hy₂s, -⟩, hy₂b⟩
      have h1 := hFlat y₁ ⟨hy₁s, hy₁b⟩ y₂ ⟨hy₂s, hy₂b⟩ hy₁g
      rw [hQdiff, q.norm_map, hgp0] at h1
      have hA := norm_nonneg (a y₂ - a y₁)
      have hB' := norm_nonneg (b y₂ - b y₁)
      have hX := norm_nonneg (y₂ - y₁)
      have h2 : ‖y₂ - y₁‖ ≤ ‖a y₂ - a y₁‖ + ‖b y₂ - b y₁‖ := by
        have h := hnormdiff y₂ y₁
        exact (pow_le_pow_iff_left₀ hX (by positivity) two_ne_zero).1
          (by rw [add_sq]; linarith [mul_nonneg hA hB'])
      rw [norm_sub_rev (b y₁), norm_sub_rev (a y₁)]
      linarith [mul_le_mul_of_nonneg_left h2 hκ0,
        mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 2 * (C₈ * β * L)) hB']
    let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ) := fun x => b (Classical.epsilon fun y => y ∈ Gb ∧ a y = x)
    have hgval : ∀ y ∈ Gb, g (a y) = b y := by
      intro y hy
      obtain ⟨hy'G, hy'a⟩ : Classical.epsilon (fun y' => y' ∈ Gb ∧ a y' = a y) ∈ Gb ∧
          a (Classical.epsilon fun y' => y' ∈ Gb ∧ a y' = a y) = a y :=
        Classical.epsilon_spec (p := fun y' => y' ∈ Gb ∧ a y' = a y) ⟨y, hy, rfl⟩
      have h' := hLipG _ hy'G y hy
      rw [hy'a, sub_self, norm_zero, mul_zero] at h'
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h')
    have hgLip : ∀ x ∈ a '' Gb, ∀ z ∈ a '' Gb,
        ‖g x - g z‖ ≤ 2 * (C₈ * β * L) * ‖x - z‖ := by
      rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
      rw [hgval y₁ hy₁, hgval y₂ hy₂]
      exact hLipG y₁ hy₁ y₂ hy₂
    have hR₀ : 0 ≤ min (K * δ ^ (1 / (2 * (n : ℝ) + 2)) * (δ * ρ)) (C₈ * β * L * (δ * ρ)) :=
      le_min (by positivity) (by positivity)
    have hgbd : ∀ x ∈ a '' Gb,
        ‖g x‖ ≤ min (K * δ ^ (1 / (2 * (n : ℝ) + 2)) * (δ * ρ)) (C₈ * β * L * (δ * ρ)) := by
      rintro _ ⟨y, hy, rfl⟩
      rw [hgval y hy, ← hbdist y]
      have hy2 : y ∈ V.supportInDomain ∩ closedBall 0 (2 * (δ * ρ)) := by
        refine ⟨hy.1.1, ?_⟩
        have := hy.2
        rw [mem_closedBall] at this ⊢
        linarith
      exact le_min (hK' y hy2) (hH y hy2)
    obtain ⟨f, hfg, hfLip, hfbd⟩ := exists_lipschitz_extension_of_norm_le n ℓ (a '' Gb) g
      (2 * (C₈ * β * L)) _ (by positivity) hR₀ hgLip hgbd
    have hcL : 2 * Real.sqrt ℓ * C₈ * β * L ≤ min 1 ε₁₀ * L :=
      mul_le_mul_of_nonneg_right hβc hL.le
    have hcL1 : 2 * Real.sqrt ℓ * C₈ * β * L ≤ L :=
      hcL.trans (mul_le_of_le_one_left hL.le (min_le_left _ _))
    have hcLε : 2 * Real.sqrt ℓ * C₈ * β * L ≤ ε₁₀ :=
      hcL.trans ((mul_le_of_le_one_right (le_min zero_le_one hε₁₀.le) hL1).trans
        (min_le_right _ _))
    have hfLip' : ∀ x z, ‖f x - f z‖ ≤ 2 * Real.sqrt ℓ * C₈ * β * L * ‖x - z‖ := by
      intro x z
      calc ‖f x - f z‖ ≤ Real.sqrt ℓ * (2 * (C₈ * β * L)) * ‖x - z‖ := hfLip x z
        _ = 2 * Real.sqrt ℓ * C₈ * β * L * ‖x - z‖ := by ring
    have hfa : ∀ y ∈ Gb, f (a y) = b y := fun y hy => (hfg _ ⟨y, hy, rfl⟩).trans (hgval y hy)
    have hGbF : ∀ y ∈ Gb, y = q ((EuclideanSpace.finAddEquivProd.symm ((a y), (f (a y))))) := by
      intro y hy
      rw [hfa y hy]
      exact hab y
    refine ⟨f, ?_, fun x _ => (hfbd x).trans (min_le_left _ _), ?_⟩
    · refine LipschitzOnWith.of_dist_le' fun x _ z _ => ?_
      rw [dist_eq_norm, dist_eq_norm]
      calc ‖f x - f z‖ ≤ 2 * Real.sqrt ℓ * C₈ * β * L * ‖x - z‖ := hfLip' x z
        _ ≤ L * ‖x - z‖ := mul_le_mul_of_nonneg_right hcL1 (norm_nonneg _)
    · have hb0 : 0 < β ^ 2 * L ^ 2 := by positivity
      have hC7 := hGC U V H δ ρ hδ hδ₇' hAll Pv hPm hVP (rotatedPlane q) (β ^ 2 * L ^ 2) hb0
      rw [← htilt] at hC7
      have hT1 : V.weight (closedBall 0 (δ * ρ / 2) ∩
          (V.supportInDomain \ q '' graphOver f (closedBall 0 (δ * ρ / 2)))) ≤
            V.weight (closedBall 0 (3 * (δ * ρ) / 4) \ G) := by
        apply measure_mono
        rintro y ⟨hyb, -, hyF⟩
        have hyb' : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (3 * (δ * ρ) / 4) := by
          rw [mem_closedBall] at hyb ⊢
          linarith
        refine ⟨hyb', fun hyG => hyF ?_⟩
        have hyGb : y ∈ Gb := ⟨hyG, hyb'⟩
        refine ⟨(EuclideanSpace.finAddEquivProd.symm ((a y), (f (a y)))), ⟨a y, ?_, rfl⟩, (hGbF y hyGb).symm⟩
        rw [mem_closedBall, dist_zero_right] at hyb ⊢
        have h := hnormy y
        have hay : ‖a y‖ ≤ ‖y‖ :=
          (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
            (by linarith [sq_nonneg ‖b y‖])
        linarith
      have hfε : ∀ x z, ‖f x - f z‖ ≤ ε₁₀ * ‖x - z‖ := fun x z =>
        (hfLip' x z).trans (mul_le_mul_of_nonneg_right hcLε (norm_nonneg _))
      have hfsmall : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ * ρ / 2), ‖f x‖ ≤ δ * ρ / 32 := by
        intro x _
        refine (hfbd x).trans ((min_le_right _ _).trans ?_)
        have := mul_le_mul_of_nonneg_right hκ hσ.le
        linarith
      have hT2 := hGH U V H δ ρ hδ hδ₁₀' hAll Pv hPm hVP q f hfε hfsmall
      rw [← htilt] at hT2
      have hT2' : V.weight (closedBall 0 (3 * (δ * ρ) / 4) \ q '' graphOver f univ) ≤
          V.weight (closedBall 0 (3 * (δ * ρ) / 4) \ G) := by
        apply measure_mono
        rintro y ⟨hyb, hyF⟩
        exact ⟨hyb, fun hyG => hyF ⟨(EuclideanSpace.finAddEquivProd.symm ((a y), (f (a y)))), ⟨a y, mem_univ _, rfl⟩,
          (hGbF y ⟨hyG, hyb⟩).symm⟩⟩
      have hk : 0 ≤ C₇ / (β ^ 2 * L ^ 2) * tilt := mul_nonneg (by positivity) ht0
      calc _ ≤ ENNReal.ofReal (C₇ / (β ^ 2 * L ^ 2) * tilt) + ENNReal.ofReal C₁₀ *
              (ENNReal.ofReal (C₇ / (β ^ 2 * L ^ 2) * tilt) + ENNReal.ofReal tilt) :=
            add_le_add (hT1.trans hC7)
              (hT2.trans (mul_le_mul' le_rfl (add_le_add (hT2'.trans hC7) le_rfl)))
        _ = ENNReal.ofReal (C₇ / (β ^ 2 * L ^ 2) * tilt +
              C₁₀ * (C₇ / (β ^ 2 * L ^ 2) * tilt + tilt)) := by
            rw [ENNReal.ofReal_add hk (mul_nonneg hC₁₀ (add_nonneg hk ht0)),
              ENNReal.ofReal_mul hC₁₀, ENNReal.ofReal_add hk ht0]
        _ ≤ _ := by
            apply ENNReal.ofReal_le_ofReal
            rw [div_mul_eq_div_div, div_eq_mul_inv (C₇ / β ^ 2)]
            have hmax := le_max_right
              ((2 * euclideanUnitBallVolume n + 2 ^ ((n : ℝ) / 2) * euclideanUnitBallVolume n) / β ^ 2)
              ((1 + C₁₀) * (C₇ / β ^ 2) + C₁₀)
            linarith [mul_le_mul_of_nonneg_right hmax
                (mul_nonneg (by positivity : (0 : ℝ) ≤ (L ^ 2)⁻¹) ht0),
              mul_nonneg (mul_nonneg hC₁₀ ht0) (sub_nonneg.2 hu1)]
  · replace hB := not_le.1 hB
    refine ⟨fun _ => 0, LipschitzOnWith.of_dist_le' fun x _ z _ => ?_, fun x _ => ?_, ?_⟩
    · rw [dist_self]
      positivity
    · rw [norm_zero]
      positivity
    · have hs0 : (0 : ℝ) < δ * ρ / 2 := by positivity
      have hσρ : δ * ρ ≤ ρ := mul_le_of_le_one_left hρ.le hδ1
      have h1 := (hPD U V H δ ρ hδ hδP' hAll 0 (by rw [norm_zero]; positivity) (δ * ρ / 2)
        hs0 (by linarith)).1
      have h2 := euclideanHausdorffMeasure_rotated_graphOver_le n ℓ hn q (fun _ => (0 : EuclideanSpace ℝ (Fin ℓ)))
        (fun x z => by simp) 0 (δ * ρ / 2) hs0.le
      calc _ ≤ V.weight (closedBall 0 (δ * ρ / 2)) + (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))
              (q '' graphOver (fun _ => (0 : EuclideanSpace ℝ (Fin ℓ))) (closedBall 0 (δ * ρ / 2))) :=
            add_le_add (measure_mono inter_subset_left)
              (measure_mono (inter_subset_right.trans sdiff_subset))
        _ ≤ ENNReal.ofReal (2 * euclideanUnitBallVolume n * (δ * ρ / 2) ^ n) +
            ENNReal.ofReal (2 ^ ((n : ℝ) / 2) * euclideanUnitBallVolume n * (δ * ρ / 2) ^ n) :=
            add_le_add h1 h2
        _ = ENNReal.ofReal (2 * euclideanUnitBallVolume n * (δ * ρ / 2) ^ n +
            2 ^ ((n : ℝ) / 2) * euclideanUnitBallVolume n * (δ * ρ / 2) ^ n) :=
            (ENNReal.ofReal_add (by positivity) (by positivity)).symm
        _ ≤ _ := by
            apply ENNReal.ofReal_le_ofReal
            have hσn : (δ * ρ / 2) ^ n ≤ (δ * ρ) ^ n := pow_le_pow_left₀ hs0.le (by linarith) n
            have hA0 : 0 ≤ 2 * euclideanUnitBallVolume n + 2 ^ ((n : ℝ) / 2) * euclideanUnitBallVolume n := by
              positivity
            calc 2 * euclideanUnitBallVolume n * (δ * ρ / 2) ^ n +
                  2 ^ ((n : ℝ) / 2) * euclideanUnitBallVolume n * (δ * ρ / 2) ^ n
                = (2 * euclideanUnitBallVolume n + 2 ^ ((n : ℝ) / 2) * euclideanUnitBallVolume n) *
                    (δ * ρ / 2) ^ n := by ring
              _ ≤ (2 * euclideanUnitBallVolume n + 2 ^ ((n : ℝ) / 2) * euclideanUnitBallVolume n) * (δ * ρ) ^ n :=
                  mul_le_mul_of_nonneg_left hσn hA0
              _ = (2 * euclideanUnitBallVolume n + 2 ^ ((n : ℝ) / 2) * euclideanUnitBallVolume n) / β ^ 2 *
                    (L ^ 2)⁻¹ * (β ^ 2 * L ^ 2 * (δ * ρ) ^ n) := by
                  field_simp
              _ ≤ (2 * euclideanUnitBallVolume n + 2 ^ ((n : ℝ) / 2) * euclideanUnitBallVolume n) / β ^ 2 *
                    (L ^ 2)⁻¹ * tilt := mul_le_mul_of_nonneg_left hB.le (by positivity)
              _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
                    (by positivity)) ht0

end DifferentialGeometry.Analysis.GeometricMeasure.Allard
