/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Allard.LipschitzApproximation
public import DifferentialGeometry.Analysis.GeometricMeasure.Allard.TiltExcessHeightEstimate

@[expose] public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.Allard

open Varifold
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

private theorem hilbertSchmidtInner_bounds {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    0 ≤ A.hilbertSchmidtInner A ∧ A.hilbertSchmidtInner A ≤ (m : ℝ) * ‖A‖ ^ 2 ∧
      ∀ v, ‖A v‖ ^ 2 ≤ A.hilbertSchmidtInner A * ‖v‖ ^ 2 := by
  refine ⟨hilbertSchmidtInner_self_nonneg A, ?_, fun v => ?_⟩
  · have h := ContinuousLinearMap.hilbertSchmidtInner_self_le_finrank_mul_norm_sq A
    rwa [finrank_euclideanSpace_fin] at h
  · calc ‖A v‖ ^ 2 ≤ (‖A‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm v) 2
      _ = ‖A‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (sq_norm_le_hilbertSchmidtInner_self A) (sq_nonneg _)

private theorem continuous_hilbertSchmidtInner_self {m : ℕ} :
    Continuous (fun A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) =>
      A.hilbertSchmidtInner A) :=
  ContinuousLinearMap.continuous_hilbertSchmidtInner.comp (continuous_id.prodMk continuous_id)

private theorem radius_pow_le_integral_normal_sq_of_annular_bound : ∀ (n ℓ : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (p : EuclideanSpace ℝ (Fin (n + ℓ)) → (EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))) (ζ y : EuclideanSpace ℝ (Fin (n + ℓ))) (s ω c : ℝ), 0 < s → 0 < ω → AEStronglyMeasurable p μ → (∀ x, ‖p x‖ ≤ 1) → μ (closedBall ζ s) = 0 → μ (closedBall ζ (3 * s)) ≠ ⊤ → dist y ζ ≤ 2 * s → ENNReal.ofReal (ω * s ^ n / 2) ≤ μ (closedBall y s) → c ≤ ω / (4 * 3 ^ n) → ((3 * s) ^ n)⁻¹ * (μ (closedBall ζ (3 * s))).toReal ≤ Real.exp 2 * ((s ^ n)⁻¹ * (μ (closedBall ζ s)).toReal) + c + Real.exp 2 * ∫ x in closedBall ζ (3 * s) \ closedBall ζ s, ‖(x - ζ) - p x (x - ζ)‖ ^ 2 / ‖x - ζ‖ ^ (n + 2) ∂μ → s ^ (n + 2) ≤ 4 * 3 ^ n * Real.exp 2 / ω * ∫ x in closedBall ζ (3 * s), ‖(x - ζ) - p x (x - ζ)‖ ^ 2 ∂μ := by
  intro n ℓ μ p ζ y s ω c hs hω hp hpb hhole hfin hy hlow hc hmono
  have hgm : AEStronglyMeasurable (fun x => ‖(x - ζ) - p x (x - ζ)‖ ^ 2) μ := by
    have h1 : AEStronglyMeasurable (fun x => p x (x - ζ)) μ :=
      Continuous.comp_aestronglyMeasurable₂
        (g := fun (L : EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (v : EuclideanSpace ℝ (Fin (n + ℓ))) => L v)
        (continuous_fst.clm_apply continuous_snd) hp
        (continuous_id.sub continuous_const).aestronglyMeasurable
    exact (((continuous_id.sub continuous_const).aestronglyMeasurable.sub h1).norm.pow 2)
  have hgb : ∀ x ∈ closedBall ζ (3 * s), ‖‖(x - ζ) - p x (x - ζ)‖ ^ 2‖ ≤ 36 * s ^ 2 := by
    intro x hx
    have hxz : ‖x - ζ‖ ≤ 3 * s := by rw [← dist_eq_norm]; exact hx
    have h1 : ‖(x - ζ) - p x (x - ζ)‖ ≤ 6 * s := by
      calc ‖(x - ζ) - p x (x - ζ)‖ ≤ ‖x - ζ‖ + ‖p x (x - ζ)‖ := norm_sub_le _ _
        _ ≤ ‖x - ζ‖ + ‖p x‖ * ‖x - ζ‖ := by gcongr; exact (p x).le_opNorm _
        _ ≤ 3 * s + 1 * (3 * s) := by gcongr; exact hpb x
        _ = 6 * s := by ring
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖(x - ζ) - p x (x - ζ)‖ ^ 2 ≤ (6 * s) ^ 2 := by gcongr
      _ = 36 * s ^ 2 := by ring
  have hgi : IntegrableOn (fun x => ‖(x - ζ) - p x (x - ζ)‖ ^ 2) (closedBall ζ (3 * s)) μ :=
    Measure.integrableOn_of_bounded hfin hgm
      (ae_restrict_of_forall_mem measurableSet_closedBall hgb)
  have hAm : MeasurableSet (closedBall ζ (3 * s) \ closedBall ζ s) :=
    measurableSet_closedBall.diff measurableSet_closedBall
  have hpos : 0 < s ^ (n + 2) := by positivity
  have hJ : ∫ x in closedBall ζ (3 * s) \ closedBall ζ s,
        ‖(x - ζ) - p x (x - ζ)‖ ^ 2 / ‖x - ζ‖ ^ (n + 2) ∂μ ≤
      (s ^ (n + 2))⁻¹ * ∫ x in closedBall ζ (3 * s), ‖(x - ζ) - p x (x - ζ)‖ ^ 2 ∂μ := by
    calc ∫ x in closedBall ζ (3 * s) \ closedBall ζ s,
          ‖(x - ζ) - p x (x - ζ)‖ ^ 2 / ‖x - ζ‖ ^ (n + 2) ∂μ
        ≤ ∫ x in closedBall ζ (3 * s) \ closedBall ζ s,
            (s ^ (n + 2))⁻¹ * ‖(x - ζ) - p x (x - ζ)‖ ^ 2 ∂μ := by
          apply integral_mono_of_nonneg
          · exact Eventually.of_forall (fun x => by positivity)
          · exact (hgi.mono_set sdiff_subset).const_mul _
          · filter_upwards [ae_restrict_mem hAm] with x hx
            have hxs : s < ‖x - ζ‖ := by
              have := hx.2
              rw [mem_closedBall, not_le, dist_eq_norm] at this
              exact this
            have hpow : s ^ (n + 2) ≤ ‖x - ζ‖ ^ (n + 2) := pow_le_pow_left₀ hs.le hxs.le _
            rw [div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_right (inv_anti₀ hpos hpow) (by positivity)
      _ = (s ^ (n + 2))⁻¹ * ∫ x in closedBall ζ (3 * s) \ closedBall ζ s,
            ‖(x - ζ) - p x (x - ζ)‖ ^ 2 ∂μ := integral_const_mul _ _
      _ ≤ (s ^ (n + 2))⁻¹ * ∫ x in closedBall ζ (3 * s), ‖(x - ζ) - p x (x - ζ)‖ ^ 2 ∂μ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact setIntegral_mono_set hgi (Eventually.of_forall (fun x => by positivity))
            (Eventually.of_forall sdiff_subset)
  have hsub : closedBall y s ⊆ closedBall ζ (3 * s) := by
    intro x hx
    rw [mem_closedBall] at hx ⊢
    calc dist x ζ ≤ dist x y + dist y ζ := dist_triangle _ _ _
      _ ≤ s + 2 * s := add_le_add hx hy
      _ = 3 * s := by ring
  have hmB : ω * s ^ n / 2 ≤ (μ (closedBall ζ (3 * s))).toReal := by
    have h1 : ENNReal.ofReal (ω * s ^ n / 2) ≤ μ (closedBall ζ (3 * s)) :=
      hlow.trans (measure_mono hsub)
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 h1
  rw [hhole, ENNReal.toReal_zero, mul_zero, mul_zero, zero_add] at hmono
  have h3n : ((3 * s) ^ n)⁻¹ * (ω * s ^ n / 2) = ω / (2 * 3 ^ n) := by
    rw [mul_pow]; field_simp
  have hlow2 : ω / (2 * 3 ^ n) ≤ c + Real.exp 2 * ((s ^ (n + 2))⁻¹ *
      ∫ x in closedBall ζ (3 * s), ‖(x - ζ) - p x (x - ζ)‖ ^ 2 ∂μ) := by
    calc ω / (2 * 3 ^ n) = ((3 * s) ^ n)⁻¹ * (ω * s ^ n / 2) := h3n.symm
      _ ≤ ((3 * s) ^ n)⁻¹ * (μ (closedBall ζ (3 * s))).toReal :=
          mul_le_mul_of_nonneg_left hmB (by positivity)
      _ ≤ _ := hmono
      _ ≤ _ := by gcongr
  have hkey : ω / (4 * 3 ^ n) ≤ Real.exp 2 * ((s ^ (n + 2))⁻¹ *
      ∫ x in closedBall ζ (3 * s), ‖(x - ζ) - p x (x - ζ)‖ ^ 2 ∂μ) := by
    have : ω / (2 * 3 ^ n) = ω / (4 * 3 ^ n) + ω / (4 * 3 ^ n) := by field_simp; ring
    linarith
  have h4 : 0 < 4 * 3 ^ n / ω := by positivity
  calc s ^ (n + 2) = (4 * 3 ^ n / ω) * (ω / (4 * 3 ^ n)) * s ^ (n + 2) := by field_simp
    _ ≤ (4 * 3 ^ n / ω) * (Real.exp 2 * ((s ^ (n + 2))⁻¹ *
          ∫ x in closedBall ζ (3 * s), ‖(x - ζ) - p x (x - ζ)‖ ^ 2 ∂μ)) * s ^ (n + 2) := by
        gcongr
    _ = 4 * 3 ^ n * Real.exp 2 / ω *
          ∫ x in closedBall ζ (3 * s), ‖(x - ζ) - p x (x - ζ)‖ ^ 2 ∂μ := by
        field_simp

private theorem integral_normal_sq_le_of_cone : ∀ (n ℓ : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (p : EuclideanSpace ℝ (Fin (n + ℓ)) → (EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))) (T : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))) (F : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (ζ : EuclideanSpace ℝ (Fin (n + ℓ))) (s ε : ℝ), 0 < s → AEStronglyMeasurable p μ → (∀ x, ‖p x‖ ≤ 1) → MeasurableSet F → μ (closedBall ζ (3 * s)) ≠ ⊤ → (∀ x ∈ F, ‖(x - ζ) - T.starProjection (x - ζ)‖ ≤ ε * ‖x - ζ‖) → ∫ x in closedBall ζ (3 * s), ‖(x - ζ) - p x (x - ζ)‖ ^ 2 ∂μ ≤ 18 * s ^ 2 * (ε ^ 2 * (μ (closedBall ζ (3 * s))).toReal + (μ (closedBall ζ (3 * s) \ F)).toReal + ∫ x in closedBall ζ (3 * s), (p x - T.starProjection).hilbertSchmidtInner (p x - T.starProjection) ∂μ) := by
  intro n ℓ μ p T F ζ s ε hs hp hpb hF hfin hslope
  have hcont := continuous_hilbertSchmidtInner_self (m := n + ℓ)
  have hHS := hilbertSchmidtInner_bounds (m := n + ℓ)
  have hPn : ‖T.starProjection‖ ≤ 1 := Submodule.starProjection_norm_le T
  have hhm : AEStronglyMeasurable (fun x => (p x - T.starProjection).hilbertSchmidtInner (p x - T.starProjection)) μ :=
    hcont.comp_aestronglyMeasurable (hp.sub aestronglyMeasurable_const)
  have hhb : ∀ x, ‖(p x - T.starProjection).hilbertSchmidtInner (p x - T.starProjection)‖ ≤ 4 * ((n + ℓ : ℕ) : ℝ) := by
    intro x
    obtain ⟨h0, h1, -⟩ := hHS (p x - T.starProjection)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    have h2 : ‖p x - T.starProjection‖ ≤ 2 := by
      calc ‖p x - T.starProjection‖ ≤ ‖p x‖ + ‖T.starProjection‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (hpb x) hPn
        _ = 2 := by norm_num
    calc (p x - T.starProjection).hilbertSchmidtInner (p x - T.starProjection) ≤ ((n + ℓ : ℕ) : ℝ) * ‖p x - T.starProjection‖ ^ 2 := h1
      _ ≤ ((n + ℓ : ℕ) : ℝ) * 2 ^ 2 := by gcongr
      _ = 4 * ((n + ℓ : ℕ) : ℝ) := by ring
  have hhi : IntegrableOn (fun x => (p x - T.starProjection).hilbertSchmidtInner (p x - T.starProjection)) (closedBall ζ (3 * s)) μ :=
    Measure.integrableOn_of_bounded hfin hhm (Eventually.of_forall hhb)
  have hci : IntegrableOn (fun _ => (1:ℝ)) (closedBall ζ (3 * s)) μ :=
    integrableOn_const hfin
  have hii : IntegrableOn (Fᶜ.indicator (fun _ => (1:ℝ))) (closedBall ζ (3 * s)) μ :=
    hci.indicator hF.compl
  have hpt : ∀ x ∈ closedBall ζ (3 * s), ‖(x - ζ) - p x (x - ζ)‖ ^ 2 ≤
      18 * s ^ 2 * (ε ^ 2 + Fᶜ.indicator (fun _ => (1:ℝ)) x + (p x - T.starProjection).hilbertSchmidtInner (p x - T.starProjection)) := by
    intro x hx
    have hxz : ‖x - ζ‖ ≤ 3 * s := by rw [← dist_eq_norm]; exact hx
    have hsplit : (x - ζ) - p x (x - ζ) =
        ((x - ζ) - T.starProjection (x - ζ)) + (-((p x - T.starProjection) (x - ζ))) := by
      simp only [sub_apply]
      abel
    have h1 : ‖(x - ζ) - p x (x - ζ)‖ ^ 2 ≤
        2 * ‖(x - ζ) - T.starProjection (x - ζ)‖ ^ 2 + 2 * ‖(p x - T.starProjection) (x - ζ)‖ ^ 2 := by
      rw [hsplit]
      have h := norm_add_le ((x - ζ) - T.starProjection (x - ζ)) (-((p x - T.starProjection) (x - ζ)))
      rw [norm_neg] at h
      have hn := norm_nonneg ((x - ζ) - T.starProjection (x - ζ) + -((p x - T.starProjection) (x - ζ)))
      have hsq := pow_le_pow_left₀ hn h 2
      nlinarith [sq_nonneg (‖(x - ζ) - T.starProjection (x - ζ)‖ -
        ‖(p x - T.starProjection) (x - ζ)‖)]
    have h2 : ‖(p x - T.starProjection) (x - ζ)‖ ^ 2 ≤ (p x - T.starProjection).hilbertSchmidtInner (p x - T.starProjection) * (9 * s ^ 2) := by
      obtain ⟨h0, -, h3⟩ := hHS (p x - T.starProjection)
      calc ‖(p x - T.starProjection) (x - ζ)‖ ^ 2
          ≤ (p x - T.starProjection).hilbertSchmidtInner (p x - T.starProjection) * ‖x - ζ‖ ^ 2 := h3 (x - ζ)
        _ ≤ (p x - T.starProjection).hilbertSchmidtInner (p x - T.starProjection) * (3 * s) ^ 2 := by gcongr
        _ = (p x - T.starProjection).hilbertSchmidtInner (p x - T.starProjection) * (9 * s ^ 2) := by ring
    have hQ : ‖(x - ζ) - T.starProjection (x - ζ)‖ ≤ ‖x - ζ‖ := by
      rw [← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]
      have := infDist_le_dist_of_mem (x := x - ζ) (Submodule.zero_mem T)
      rwa [dist_zero_right] at this
    by_cases hxF : x ∈ F
    · have hind : Fᶜ.indicator (fun _ => (1:ℝ)) x = 0 :=
        indicator_of_notMem (by simpa using hxF) _
      have h3 : ‖(x - ζ) - T.starProjection (x - ζ)‖ ^ 2 ≤ ε ^ 2 * (9 * s ^ 2) := by
        have h0 : 0 ≤ ‖(x - ζ) - T.starProjection (x - ζ)‖ := norm_nonneg _
        calc ‖(x - ζ) - T.starProjection (x - ζ)‖ ^ 2 ≤ (ε * ‖x - ζ‖) ^ 2 :=
              pow_le_pow_left₀ h0 (hslope x hxF) 2
          _ = ε ^ 2 * ‖x - ζ‖ ^ 2 := by ring
          _ ≤ ε ^ 2 * (3 * s) ^ 2 := by gcongr
          _ = ε ^ 2 * (9 * s ^ 2) := by ring
      rw [hind]
      nlinarith
    · have hind : Fᶜ.indicator (fun _ => (1:ℝ)) x = 1 := indicator_of_mem hxF _
      have h3 : ‖(x - ζ) - T.starProjection (x - ζ)‖ ^ 2 ≤ 9 * s ^ 2 := by
        calc ‖(x - ζ) - T.starProjection (x - ζ)‖ ^ 2 ≤ ‖x - ζ‖ ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hQ 2
          _ ≤ (3 * s) ^ 2 := by gcongr
          _ = 9 * s ^ 2 := by ring
      rw [hind]
      nlinarith [sq_nonneg ε, sq_nonneg s]
  have hsum : IntegrableOn (fun x => ε ^ 2 + Fᶜ.indicator (fun _ => (1:ℝ)) x +
      (p x - T.starProjection).hilbertSchmidtInner (p x - T.starProjection)) (closedBall ζ (3 * s)) μ :=
    ((integrableOn_const hfin).add hii).add hhi
  calc ∫ x in closedBall ζ (3 * s), ‖(x - ζ) - p x (x - ζ)‖ ^ 2 ∂μ
      ≤ ∫ x in closedBall ζ (3 * s), 18 * s ^ 2 * (ε ^ 2 + Fᶜ.indicator (fun _ => (1:ℝ)) x +
          (p x - T.starProjection).hilbertSchmidtInner (p x - T.starProjection)) ∂μ := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
          (hsum.const_mul (18 * s ^ 2))
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
        exact hpt x hx
    _ = 18 * s ^ 2 * (ε ^ 2 * (μ (closedBall ζ (3 * s))).toReal +
          (μ (closedBall ζ (3 * s) \ F)).toReal +
          ∫ x in closedBall ζ (3 * s), (p x - T.starProjection).hilbertSchmidtInner (p x - T.starProjection) ∂μ) := by
        have h12 : IntegrableOn (fun x => ε ^ 2 + Fᶜ.indicator (fun _ => (1:ℝ)) x)
            (closedBall ζ (3 * s)) μ := (integrableOn_const hfin).add hii
        have hc2 : IntegrableOn (fun _ => ε ^ 2) (closedBall ζ (3 * s)) μ := integrableOn_const hfin
        have e1 : ∫ x in closedBall ζ (3 * s), (ε ^ 2 + Fᶜ.indicator (fun _ => (1:ℝ)) x +
              (p x - T.starProjection).hilbertSchmidtInner (p x - T.starProjection)) ∂μ =
            ∫ x in closedBall ζ (3 * s), (ε ^ 2 + Fᶜ.indicator (fun _ => (1:ℝ)) x) ∂μ +
              ∫ x in closedBall ζ (3 * s), (p x - T.starProjection).hilbertSchmidtInner (p x - T.starProjection) ∂μ :=
          integral_add h12 hhi
        have e2 : ∫ x in closedBall ζ (3 * s), (ε ^ 2 + Fᶜ.indicator (fun _ => (1:ℝ)) x) ∂μ =
            ∫ x in closedBall ζ (3 * s), ε ^ 2 ∂μ +
              ∫ x in closedBall ζ (3 * s), Fᶜ.indicator (fun _ => (1:ℝ)) x ∂μ :=
          integral_add hc2 hii
        have e3 : ∫ x in closedBall ζ (3 * s), ε ^ 2 ∂μ = ε ^ 2 * (μ (closedBall ζ (3 * s))).toReal := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
        have e4 : ∫ x in closedBall ζ (3 * s), Fᶜ.indicator (fun _ => (1:ℝ)) x ∂μ =
            (μ (closedBall ζ (3 * s) \ F)).toReal := by
          rw [integral_indicator hF.compl, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
            Measure.restrict_apply hF.compl, inter_comm, ← sdiff_eq]
        rw [integral_const_mul, e1, e2, e3, e4]

private theorem density_bounds_and_annular_monotonicity : ∀ (n ℓ : ℕ), 1 ≤ n → ∀ p : ℝ, (n : ℝ) < p → ∃ δ₀ C₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 8 ∧ 0 ≤ C₀ ∧ ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U) (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (δ ρ : ℝ), 0 < δ → δ ≤ δ₀ → V.allardHypotheses H p δ ρ → ∀ P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))), AEMeasurable P V.weight → V.toMeasure = V.weight.map (fun x ↦ (x, P x)) → (∀ y : EuclideanSpace ℝ (Fin (n + ℓ)), ‖y‖ ≤ 3 * δ * ρ → ∀ s : ℝ, 0 < s → s ≤ ρ / 2 → V.weight (closedBall y s) ≤ ENNReal.ofReal (2 * euclideanUnitBallVolume n * s ^ n)) ∧ (∀ y ∈ V.supportInDomain, ‖y‖ ≤ 3 * δ * ρ → ∀ s : ℝ, 0 < s → s ≤ ρ / 2 → ENNReal.ofReal (euclideanUnitBallVolume n * s ^ n / 2) ≤ V.weight (closedBall y s)) ∧ (∀ y : EuclideanSpace ℝ (Fin (n + ℓ)), ‖y‖ ≤ 3 * δ * ρ → ∀ s r : ℝ, 0 < s → s ≤ r → r ≤ ρ / 2 → (r ^ n)⁻¹ * (V.weight (closedBall y r)).toReal ≤ Real.exp 2 * ((s ^ n)⁻¹ * (V.weight (closedBall y s)).toReal) + C₀ * δ + Real.exp 2 * ∫ x in closedBall y r \ closedBall y s, ‖(x - y) - (P x).starProjection (x - y)‖ ^ 2 / ‖x - y‖ ^ (n + 2) ∂V.weight) := by
  intro n ℓ hn p hp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : 0 < p := hn'.trans hp
  have hpn : 0 < p - n := sub_pos.2 hp
  obtain ⟨δP, hδP, hδP8, hdens⟩ := weight_closedBall_bounds_of_allardHypotheses n ℓ hn p hp
  set κ : ℝ := (p - n) / (4 * p) with hκ
  have hκ0 : 0 < κ := div_pos hpn (by positivity)
  have hω : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  refine ⟨min δP κ, 2 * Real.exp 1 * (4 * p / (p - n)), lt_min hδP hκ0,
    (min_le_left _ _).trans hδP8, by positivity, ?_⟩
  intro U V H δ ρ hδ hδ₀ hA P hPm hVP
  have hδP' : δ ≤ δP := hδ₀.trans (min_le_left _ _)
  have hδκ : δ ≤ κ := hδ₀.trans (min_le_right _ _)
  have hδ8 : δ ≤ 1 / 8 := hδP'.trans hδP8
  have hρ : 0 < ρ := hA.1
  refine ⟨fun y hy s hs hsρ => (hdens U V H δ ρ hδ hδP' hA y (by rw [← mul_assoc]; exact hy) s hs
      hsρ).1, fun y hyV hy s hs hsρ => (hdens U V H δ ρ hδ hδP' hA y (by rw [← mul_assoc]; exact hy)
      s hs hsρ).2 hyV, fun y hy s r hs hsr hrρ => ?_⟩
  · set Λ : ℝ := 4 * p * δ / (p - n) with hΛ
    have hΛ0 : 0 ≤ Λ := by positivity
    have hΛ1 : Λ ≤ 1 := by
      rw [hΛ, div_le_one hpn]
      have h := mul_le_mul_of_nonneg_left hδκ (by positivity : (0 : ℝ) ≤ 4 * p)
      have h' : 4 * p * κ = p - n := by rw [hκ]; field_simp
      linarith
    have hR : 0 < 9 * ρ / 16 := by positivity
    have hyR : closedBall y (9 * ρ / 16) ⊆ closedBall 0 ρ := by
      intro z hz
      rw [mem_closedBall, dist_zero_right]
      rw [mem_closedBall, dist_eq_norm] at hz
      have h1 := norm_le_insert' z y
      have h2 : 3 * δ * ρ ≤ 3 * ρ / 8 := by nlinarith
      linarith
    obtain ⟨-, h2, -⟩ := annular_monotonicity_of_allardHypotheses hn hp hδ hA le_rfl hΛ1 hR hyR
      hs hsr (by linarith)
    have hA' : MeasurableSet (closedBall y r \ closedBall y s) :=
      measurableSet_closedBall.diff measurableSet_closedBall
    rw [setIntegral_toMeasure_eq_of_eq_map hPm hVP _ hA'] at h2
    have hnormal : ∀ x, (P x).normalProjection (x - y) = (x - y) - (P x).starProjection (x - y) :=
      fun x => Submodule.starProjection_orthogonal_val _
    simp only [hnormal] at h2
    set I := ∫ x in closedBall y r \ closedBall y s,
      ‖(x - y) - (P x).starProjection (x - y)‖ ^ 2 / ‖x - y‖ ^ (n + 2) ∂V.weight with hI
    have hI0 : 0 ≤ I := integral_nonneg fun x => by positivity
    have ha : 0 ≤ V.weight.real (closedBall y s) / s ^ n :=
      div_nonneg measureReal_nonneg (pow_pos hs n).le
    have hE2 : Real.exp (2 * Λ) ≤ Real.exp 2 := Real.exp_le_exp.2 (by linarith)
    have hE1 : Real.exp Λ ≤ Real.exp 1 := Real.exp_le_exp.2 hΛ1
    have hΛδ : 2 * Real.exp Λ * Λ ≤ 2 * Real.exp 1 * (4 * p / (p - n)) * δ := by
      have hΛe : Λ = 4 * p / (p - n) * δ := by rw [hΛ]; ring
      have := mul_le_mul_of_nonneg_right hE1 hΛ0
      calc 2 * Real.exp Λ * Λ ≤ 2 * (Real.exp 1 * Λ) := by linarith
        _ = 2 * Real.exp 1 * (4 * p / (p - n)) * δ := by rw [hΛe]; ring
    have e1 : (r ^ n)⁻¹ * (V.weight (closedBall y r)).toReal =
        V.weight.real (closedBall y r) / r ^ n := by
      rw [measureReal_def, div_eq_inv_mul]
    have e2 : (s ^ n)⁻¹ * (V.weight (closedBall y s)).toReal =
        V.weight.real (closedBall y s) / s ^ n := by
      rw [measureReal_def, div_eq_inv_mul]
    rw [e1, e2]
    have h3 := mul_le_mul_of_nonneg_right hE2 ha
    have h4 := mul_le_mul_of_nonneg_right hE2 hI0
    linarith

private theorem exists_height_and_cone_of_tiltExcess_le : ∀ (n ℓ : ℕ), 1 ≤ n → ∀ p : ℝ, (n : ℝ) < p → ∃ δ₁ C₁ : ℝ, 0 < δ₁ ∧ 0 < C₁ ∧ ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U) (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (δ ρ : ℝ), 0 < δ → δ ≤ δ₁ → V.allardHypotheses H p δ ρ → ∀ (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (τ : ℝ), δ ^ (1 / (2 * (n : ℝ) + 2)) ≤ τ → (∀ ξ ∈ V.supportInDomain ∩ closedBall 0 (δ * ρ / 2), ∀ σ : ℝ, 0 < σ → σ ≤ δ * ρ / 2 → V.tiltExcess ξ σ ⟨rotatedPlane q, finrank_rotatedPlane q⟩ ≤ ENNReal.ofReal (τ ^ 2)) → (∀ x ∈ V.supportInDomain ∩ closedBall 0 (δ * ρ), infDist x (rotatedPlane q : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ C₁ * τ * (δ * ρ)) ∧ (∀ y ∈ V.supportInDomain ∩ closedBall 0 (δ * ρ / 2), ∀ z ∈ V.supportInDomain ∩ closedBall 0 (δ * ρ / 2), infDist (y - z) (rotatedPlane q : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ C₁ * τ * ‖y - z‖) := by
  intro n ℓ hn p hp
  obtain ⟨C, hC, hAff⟩ := affine_approximation (ℓ := ℓ) hn hp
  obtain ⟨δ₀, C₀, hδ₀, hδ₀8, -, hdens⟩ := density_bounds_and_annular_monotonicity n ℓ hn p hp
  obtain ⟨CA, hCA⟩ : ∃ CA : ℝ, CA = max C 1 := ⟨_, rfl⟩
  have hCA1 : 1 ≤ CA := hCA ▸ le_max_right _ _
  have hCCA : C ≤ CA := hCA ▸ le_max_left _ _
  have hω : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ,
      C₂ = Real.sqrt (4 * (1 + 2 ^ n * (CA * (CA + 1)) ^ 2) / euclideanUnitBallVolume n) := ⟨_, rfl⟩
  have hC₂0 : 0 ≤ C₂ := hC₂ ▸ Real.sqrt_nonneg _
  have hC₂sq : C₂ ^ 2 = 4 * (1 + 2 ^ n * (CA * (CA + 1)) ^ 2) / euclideanUnitBallVolume n := by
    rw [hC₂, Real.sq_sqrt (by positivity)]
  refine ⟨δ₀, CA + C₂, hδ₀, by linarith, ?_⟩
  intro U V H δ ρ hδ hδδ₀ hA q τ hτ htilt
  have hA' := hA
  obtain ⟨-, -, ⟨M, θ, hVM, -⟩, -⟩ := hA'
  obtain ⟨P, hPm, -, hVP⟩ := hVM.exists_aemeasurable_toMeasure_eq_map
  have hconv : ∀ (B : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
      (A : EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))), MeasurableSet B →
      ∫ z in B ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))),
        (z.2.starProjection - A).hilbertSchmidtInner (z.2.starProjection - A) ∂V.toMeasure =
      ∫ x in B, ((P x).starProjection - A).hilbertSchmidtInner ((P x).starProjection - A)
        ∂V.weight := fun B A hB =>
    setIntegral_toMeasure_eq_of_eq_map hPm hVP
      (fun z => (z.2.starProjection - A).hilbertSchmidtInner (z.2.starProjection - A)) hB
  have hρ : 0 < ρ := hA.1
  have hδ4 : δ ≤ 1 / 4 := by linarith
  have hδρ : 0 < δ * ρ := mul_pos hδ hρ
  have hδρ4 : δ * ρ ≤ ρ / 4 := by
    have := mul_le_mul_of_nonneg_right hδ4 hρ.le
    linarith
  have hd0 : 0 < δ ^ (1 / (2 * (n : ℝ) + 2)) := Real.rpow_pos_of_pos hδ _
  have hτ0 : 0 < τ := hd0.trans_le hτ
  have hδd : δ ≤ δ ^ (1 / (2 * (n : ℝ) + 2)) := by
    have hα1 : 1 / (2 * (n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have := Real.rpow_le_rpow_of_exponent_ge hδ (by linarith) hα1
    rwa [Real.rpow_one] at this
  have hCdτ : C * δ ^ (1 / (2 * (n : ℝ) + 2)) ≤ CA * τ :=
    mul_le_mul hCCA hτ hd0.le (by linarith)
  have hmeas : AEStronglyMeasurable (fun x => (P x).starProjection) V.weight :=
    Grassmannian.continuous_starProjection.comp_aestronglyMeasurable hPm.aestronglyMeasurable
  have hpx : ∀ x, ‖(P x).starProjection‖ ≤ 1 := fun x => Submodule.starProjection_norm_le _
  have hhs0 : ∀ A : EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)),
      0 ≤ A.hilbertSchmidtInner A := fun A => hilbertSchmidtInner_self_nonneg A
  have hhsapply : ∀ (A : EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
      (w : EuclideanSpace ℝ (Fin (n + ℓ))), ‖A w‖ ≤ Real.sqrt (A.hilbertSchmidtInner A) * ‖w‖ :=
    fun A w => (A.le_opNorm w).trans (mul_le_mul_of_nonneg_right
      (Real.le_sqrt_of_sq_le (sq_norm_le_hilbertSchmidtInner_self A)) (norm_nonneg w))
  have hhsop : ∀ A : EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)),
      A.hilbertSchmidtInner A ≤ (n + ℓ : ℕ) * ‖A‖ ^ 2 := fun A => (hilbertSchmidtInner_bounds A).2.1
  have hhssub : ∀ A₁ A₂ P : EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)),
      (A₁ - A₂).hilbertSchmidtInner (A₁ - A₂) ≤
        2 * (P - A₁).hilbertSchmidtInner (P - A₁) + 2 * (P - A₂).hilbertSchmidtInner (P - A₂) := by
    intro A₁ A₂ P
    have h := hilbertSchmidtInner_sub_self_le (P - A₂) (P - A₁)
    rw [sub_sub_sub_cancel_left] at h
    linarith
  have hcmp : ∀ (B : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (A₁ A₂ : EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (m a b : ℝ), 0 < m →
      ENNReal.ofReal m ≤ V.weight B → V.weight B ≠ ∞ →
      ∫ x in B, ((P x).starProjection - A₁).hilbertSchmidtInner ((P x).starProjection - A₁) ∂V.weight ≤ a →
      ∫ x in B, ((P x).starProjection - A₂).hilbertSchmidtInner ((P x).starProjection - A₂) ∂V.weight ≤ b →
      (A₁ - A₂).hilbertSchmidtInner (A₁ - A₂) ≤ 2 * (a + b) / m := by
    intro B A₁ A₂ m a b hm hmB hBfin ha hb
    have : IsFiniteMeasure (V.weight.restrict B) := isFiniteMeasure_restrict.2 hBfin
    have hint : ∀ A : EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)),
        Integrable (fun x => ((P x).starProjection - A).hilbertSchmidtInner ((P x).starProjection - A)) (V.weight.restrict B) := by
      intro A
      have hcont : Continuous (fun P : EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)) => (P - A).hilbertSchmidtInner (P - A)) :=
        continuous_hilbertSchmidtInner_self.comp (continuous_id.sub continuous_const)
      refine Integrable.of_bound (hcont.comp_aestronglyMeasurable hmeas.restrict)
        ((n + ℓ : ℕ) * (1 + ‖A‖) ^ 2) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hhs0 _)]
      refine (hhsop _).trans ?_
      gcongr
      exact (norm_sub_le _ _).trans (by linarith [hpx x])
    have hle : ∫ _ in B, (A₁ - A₂).hilbertSchmidtInner (A₁ - A₂) ∂V.weight ≤ ∫ x in B,
        (2 * ((P x).starProjection - A₁).hilbertSchmidtInner ((P x).starProjection - A₁) + 2 * ((P x).starProjection - A₂).hilbertSchmidtInner ((P x).starProjection - A₂)) ∂V.weight :=
      integral_mono (integrable_const _) (((hint A₁).const_mul 2).add ((hint A₂).const_mul 2))
        fun x => hhssub A₁ A₂ (P x).starProjection
    rw [integral_add ((hint A₁).const_mul 2) ((hint A₂).const_mul 2), integral_const_mul,
      integral_const_mul, setIntegral_const, smul_eq_mul] at hle
    have hmreal : m ≤ V.weight.real B := by
      rw [Measure.real]
      exact (ENNReal.ofReal_le_iff_le_toReal hBfin).1 hmB
    have h0 := hhs0 (A₁ - A₂)
    rw [le_div_iff₀ hm]
    calc (A₁ - A₂).hilbertSchmidtInner (A₁ - A₂) * m ≤ V.weight.real B * (A₁ - A₂).hilbertSchmidtInner (A₁ - A₂) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hmreal h0
      _ ≤ 2 * (a + b) := by linarith
  have key : ∀ ξ ∈ V.supportInDomain ∩ closedBall 0 (δ * ρ / 2), ∀ σ : ℝ, 0 < σ → σ ≤ δ * ρ →
      ∀ x ∈ V.supportInDomain ∩ closedBall ξ σ,
        infDist (x - ξ) (rotatedPlane q : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ (CA + C₂) * τ * σ := by
    intro ξ hξ σ hσ hσδρ x hx
    have hξ' : ‖ξ‖ ≤ δ * ρ / 2 := mem_closedBall_zero_iff.1 hξ.2
    have hξ1 : ξ ∈ V.supportInDomain ∩ closedBall 0 (δ * ρ) :=
      ⟨hξ.1, mem_closedBall_zero_iff.2 (by linarith)⟩
    obtain ⟨T, hT1, hT2⟩ := hAff U V H δ ρ hδ hδ4 hA ξ hξ1 σ hσ (by linarith)
    have hball : closedBall ξ σ ⊆ closedBall 0 ρ := by
      apply closedBall_subset_closedBall'
      rw [dist_zero_right]
      linarith
    have hK : V.scaledLpNorm H p ξ σ ≤ ENNReal.ofReal δ := by
      refine le_trans ?_ hA.2.2.2.2.2.2
      unfold Varifold.scaledLpNorm
      have hpn : 0 ≤ p - n := (sub_pos.2 hp).le
      have hp0 : 0 ≤ 1 / p := (one_div_pos.2 ((Nat.cast_nonneg n).trans_lt hp)).le
      have hσρ : σ ≤ ρ := by linarith
      gcongr
    have hCd : 0 ≤ C * δ ^ (1 / (2 * (n : ℝ) + 2)) := by positivity
    have hheight : infDist (x - ξ) (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ CA * τ * σ := by
      have h1 : ENNReal.ofReal (infDist (x - ξ) (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ))))) ≤ V.heightSup ξ σ T := by
        unfold Varifold.heightSup
        exact le_iSup₂ (f := fun x (_ : x ∈ V.supportInDomain ∩ closedBall ξ σ) =>
          ENNReal.ofReal (infDist (x - ξ) (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ)))))) x hx
      have h2 : ENNReal.ofReal (σ⁻¹ * infDist (x - ξ) (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ))))) ≤
          ENNReal.ofReal (C * δ ^ (1 / (2 * (n : ℝ) + 2))) := by
        rw [ENNReal.ofReal_mul (inv_nonneg.2 hσ.le)]
        calc ENNReal.ofReal σ⁻¹ * ENNReal.ofReal (infDist (x - ξ) (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ)))))
            ≤ ENNReal.ofReal σ⁻¹ * V.heightSup ξ σ T := by gcongr
          _ ≤ _ := hT2
      rw [ENNReal.ofReal_le_ofReal_iff hCd, inv_mul_le_iff₀ hσ] at h2
      calc infDist (x - ξ) (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ σ * (C * δ ^ (1 / (2 * (n : ℝ) + 2))) := h2
        _ ≤ σ * (CA * τ) := mul_le_mul_of_nonneg_left hCdτ hσ.le
        _ = CA * τ * σ := by ring
    have hσn : 0 < σ ^ n := pow_pos hσ n
    have hX : ∫ x in closedBall ξ (σ / 2), ((P x).starProjection - T.starProjection).hilbertSchmidtInner ((P x).starProjection - T.starProjection) ∂V.weight
        ≤ (CA * (CA + 1)) ^ 2 * τ ^ 2 * σ ^ n := by
      have h1 : ENNReal.ofReal (C⁻¹ * Real.sqrt ((σ ^ n)⁻¹ * ∫ x in closedBall ξ (σ / 2),
            ((P x).starProjection - T.starProjection).hilbertSchmidtInner ((P x).starProjection - T.starProjection) ∂V.weight)) ≤
          ENNReal.ofReal (C * δ ^ (1 / (2 * (n : ℝ) + 2)) + δ) := by
        rw [ENNReal.ofReal_add hCd hδ.le, ← hconv _ _ measurableSet_closedBall]
        exact hT1.trans (add_le_add hT2 hK)
      rw [ENNReal.ofReal_le_ofReal_iff (by positivity), inv_mul_le_iff₀ hC] at h1
      have h2 : Real.sqrt ((σ ^ n)⁻¹ * ∫ x in closedBall ξ (σ / 2),
          ((P x).starProjection - T.starProjection).hilbertSchmidtInner ((P x).starProjection - T.starProjection) ∂V.weight) ≤ CA * (CA + 1) * τ :=
        calc _ ≤ C * (C * δ ^ (1 / (2 * (n : ℝ) + 2)) + δ) := h1
          _ ≤ CA * (CA * τ + τ) :=
            mul_le_mul hCCA (by linarith) (by positivity) (by linarith)
          _ = CA * (CA + 1) * τ := by ring
      have h3 := (Real.sqrt_le_left (by positivity)).1 h2
      rw [inv_mul_le_iff₀ hσn] at h3
      exact h3.trans_eq (by ring)
    have hσ2n : 0 < (σ / 2) ^ n := pow_pos (half_pos hσ) n
    have hBU2 : closedBall ξ (σ / 2) ⊆ U :=
      ((closedBall_subset_closedBall (by linarith)).trans hball).trans hA.2.2.2.2.1
    have hY0 := htilt ξ hξ (σ / 2) (half_pos hσ) (by linarith)
    rw [tiltExcess_eq_ofReal_integral V (half_pos hσ) hBU2,
      ENNReal.ofReal_le_ofReal_iff (sq_nonneg τ), hconv _ _ measurableSet_closedBall] at hY0
    have hY := (inv_mul_le_iff₀ hσ2n).1 hY0
    have hmass := (hdens U V H δ ρ hδ hδδ₀ hA P hPm hVP).2.1 ξ hξ.1 (by linarith) (σ / 2)
      (half_pos hσ) (by linarith)
    have hBfin : V.weight (closedBall ξ (σ / 2)) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((measure_mono ((closedBall_subset_closedBall (by linarith)).trans hball)).trans
          hA.2.2.2.2.2.1)
    have hc := hcmp _ T.starProjection (rotatedPlane q).starProjection _ _ _
      (by positivity) hmass hBfin hX hY
    have hc' : (T.starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner (T.starProjection - (rotatedPlane q).starProjection) ≤ (C₂ * τ) ^ 2 := by
      refine hc.trans (le_of_eq ?_)
      rw [mul_pow C₂ τ 2, hC₂sq]
      have : σ ^ n = 2 ^ n * (σ / 2) ^ n := by rw [← mul_pow]; ring_nf
      rw [this]
      field_simp
      ring
    have hsq : Real.sqrt ((T.starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner (T.starProjection - (rotatedPlane q).starProjection)) ≤ C₂ * τ :=
      Real.sqrt_le_iff.2 ⟨by positivity, hc'⟩
    have hxξ : ‖x - ξ‖ ≤ σ := by rw [← dist_eq_norm]; exact hx.2
    rw [← (rotatedPlane q).dist_starProjection_eq_infDist, dist_eq_norm]
    rw [← T.toSubmodule.dist_starProjection_eq_infDist, dist_eq_norm] at hheight
    change ‖x - ξ - T.starProjection (x - ξ)‖ ≤ CA * τ * σ at hheight
    calc ‖x - ξ - (rotatedPlane q).starProjection (x - ξ)‖
        ≤ ‖x - ξ - T.starProjection (x - ξ)‖ +
            ‖T.starProjection (x - ξ) - (rotatedPlane q).starProjection (x - ξ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ CA * τ * σ + C₂ * τ * σ := by
          gcongr
          calc ‖T.starProjection (x - ξ) - (rotatedPlane q).starProjection (x - ξ)‖
              ≤ Real.sqrt ((T.starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner (T.starProjection - (rotatedPlane q).starProjection)) *
                  ‖x - ξ‖ := by
                simpa using hhsapply (T.starProjection - (rotatedPlane q).starProjection) (x - ξ)
            _ ≤ C₂ * τ * σ := by gcongr
      _ = (CA + C₂) * τ * σ := by ring
  have h0 : (0 : EuclideanSpace ℝ (Fin (n + ℓ))) ∈ V.supportInDomain := hA.2.2.2.1
  refine ⟨fun x hx => ?_, fun y hy z hz => ?_⟩
  · have h := key 0 ⟨h0, mem_closedBall_self (by positivity)⟩ (δ * ρ) hδρ le_rfl x hx
    rwa [sub_zero] at h
  · rcases eq_or_ne y z with rfl | hyz
    · rw [sub_self, norm_zero, mul_zero]
      exact (infDist_zero_of_mem (Submodule.zero_mem _)).le
    have hs : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hyz)
    have hy' : ‖y‖ ≤ δ * ρ / 2 := mem_closedBall_zero_iff.1 hy.2
    have hz' : ‖z‖ ≤ δ * ρ / 2 := mem_closedBall_zero_iff.1 hz.2
    have hsle : ‖y - z‖ ≤ δ * ρ := (norm_sub_le y z).trans (by linarith)
    exact key z hz ‖y - z‖ hs hsle y ⟨hy.1, by rw [mem_closedBall, dist_eq_norm]⟩

private theorem exists_hole_bound_of_lipschitzWith : ∀ (n ℓ : ℕ), 1 ≤ n → ∀ p : ℝ, (n : ℝ) < p → ∃ δ₂ ε₂ C₂ : ℝ, 0 < δ₂ ∧ 0 < ε₂ ∧ 0 < C₂ ∧ ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U) (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (δ ρ : ℝ), 0 < δ → δ ≤ δ₂ → V.allardHypotheses H p δ ρ → ∀ (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ → LipschitzWith (Real.toNNReal ε) f → ∀ ζ ∈ q '' graphOver f univ, ‖ζ‖ ≤ 2 * (δ * ρ) → 0 < infDist ζ V.supportInDomain → infDist ζ V.supportInDomain ≤ δ * ρ → ∃ y ∈ V.supportInDomain, dist y ζ = infDist ζ V.supportInDomain ∧ (infDist ζ V.supportInDomain / 2) ^ n ≤ C₂ * ((V.weight (closedBall ζ (3 * (infDist ζ V.supportInDomain / 2)) \ q '' graphOver f univ)).toReal + ∫ z in closedBall ζ (3 * (infDist ζ V.supportInDomain / 2)) ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))), (z.2.starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner (z.2.starProjection - (rotatedPlane q).starProjection) ∂V.toMeasure) := by
  intro n ℓ hn p hp
  obtain ⟨δ₀, C₀, hδ₀, hδ₀8, hC₀, hD⟩ := density_bounds_and_annular_monotonicity n ℓ hn p hp
  have hω : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  set ω := euclideanUnitBallVolume n with hω_def
  have hK : 0 < Real.exp 2 := Real.exp_pos 2
  set K := Real.exp 2 with hK_def
  have hX : 0 < 288 * 15 ^ n * K := by positivity
  refine ⟨min δ₀ (ω / (4 * 3 ^ n * (C₀ + 1))), (Real.sqrt (288 * 15 ^ n * K))⁻¹,
    144 * 3 ^ n * K / ω, ?_, ?_, ?_, ?_⟩
  · exact lt_min hδ₀ (by positivity)
  · have : 0 < Real.sqrt (288 * 15 ^ n * K) := Real.sqrt_pos.2 hX
    positivity
  · positivity
  intro U V H δ ρ hδ hδ₂ hAH q f ε hε hε₂ hf ζ hζF hζn hd0 hdle
  have hAH' := hAH
  obtain ⟨-, -, ⟨M, θ, hVM, -⟩, -⟩ := hAH'
  obtain ⟨P, hPm, -, hVP⟩ := hVM.exists_aemeasurable_toMeasure_eq_map
  have hδ₀' : δ ≤ δ₀ := hδ₂.trans (min_le_left _ _)
  have hδc : δ ≤ ω / (4 * 3 ^ n * (C₀ + 1)) := hδ₂.trans (min_le_right _ _)
  obtain ⟨hDi, hDii, hDiii⟩ := hD U V H δ ρ hδ hδ₀' hAH P hPm hVP
  obtain ⟨hρ, -, -, h0, hBall, -, -⟩ := hAH
  set d := infDist ζ V.supportInDomain with hd_def
  set s := d / 2 with hs_def
  have hs : 0 < s := by positivity
  have hδρ : 0 < δ * ρ := mul_pos hδ hρ
  have hδ8 : δ ≤ 1 / 8 := hδ₀'.trans hδ₀8
  have hρδ : δ * ρ ≤ ρ / 8 := by nlinarith
  have hsum : ‖ζ‖ + d ≤ ρ := by linarith
  obtain ⟨y, hyV, hyd, hball0⟩ := exists_closest_support_and_weight_ball_eq_zero n ℓ U V ρ ζ h0 hBall hsum
  have hhole : V.weight (closedBall ζ s) = 0 :=
    measure_mono_null (closedBall_subset_ball (by linarith)) hball0
  have hζ3 : ‖ζ‖ ≤ 3 * δ * ρ := by linarith
  have hy3 : ‖y‖ ≤ 3 * δ * ρ := by
    have h1 : ‖y‖ ≤ ‖ζ‖ + dist y ζ := by
      rw [dist_eq_norm]
      calc ‖y‖ = ‖ζ + (y - ζ)‖ := by rw [add_sub_cancel]
        _ ≤ ‖ζ‖ + ‖y - ζ‖ := norm_add_le _ _
    linarith
  have hs_le : s ≤ ρ / 2 := by linarith
  have h3s_le : 3 * s ≤ ρ / 2 := by linarith
  have hfin : V.weight (closedBall ζ (3 * s)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hDi ζ hζ3 (3 * s) (by positivity) h3s_le)
  have hlow := hDii y hyV hy3 s hs hs_le
  have hmono := hDiii ζ hζ3 s (3 * s) hs (by linarith) h3s_le
  have hmeas : AEStronglyMeasurable (fun x => (P x).starProjection) V.weight :=
    Grassmannian.continuous_starProjection.comp_aestronglyMeasurable hPm.aestronglyMeasurable
  have hpb : ∀ x, ‖(fun x => (P x).starProjection) x‖ ≤ 1 := fun x =>
    Submodule.starProjection_norm_le _
  have hc : C₀ * δ ≤ ω / (4 * 3 ^ n) := by
    have h4 : (0:ℝ) < 4 * 3 ^ n := by positivity
    have hC1 : 0 < C₀ + 1 := by linarith
    calc C₀ * δ ≤ C₀ * (ω / (4 * 3 ^ n * (C₀ + 1))) := mul_le_mul_of_nonneg_left hδc hC₀
      _ = ω / (4 * 3 ^ n) * (C₀ / (C₀ + 1)) := by field_simp
      _ ≤ ω / (4 * 3 ^ n) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_one hC1]; linarith
      _ = ω / (4 * 3 ^ n) := mul_one _
  have hL := radius_pow_le_integral_normal_sq_of_annular_bound n ℓ V.weight
    (fun x => (P x).starProjection) ζ y s ω (C₀ * δ) hs hω hmeas hpb
    hhole hfin (by rw [hyd]; linarith) hlow hc hmono
  have hFcl := isClosed_image_graphOver_univ_of_lipschitzWith n ℓ q f hf
  have hslope := norm_sub_starProjection_rotatedPlane_le_of_lipschitzWith n ℓ q f hε hf
  have hU2 := integral_normal_sq_le_of_cone n ℓ V.weight (fun x => (P x).starProjection)
    (rotatedPlane q)
    (q '' graphOver f univ) ζ s ε hs hmeas hpb hFcl.measurableSet hfin
    (fun x hx => hslope x hx ζ hζF)
  have hm3 : (V.weight (closedBall ζ (3 * s))).toReal ≤ 2 * ω * (3 * s) ^ n :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hDi ζ hζ3 (3 * s) (by positivity) h3s_le)
  refine ⟨y, hyV, hyd, ?_⟩
  rw [setIntegral_toMeasure_eq_of_eq_map hPm hVP _ measurableSet_closedBall]
  set m3 := (V.weight (closedBall ζ (3 * s))).toReal with hm3_def
  set I := ∫ x in closedBall ζ (3 * s), ‖(x - ζ) - (P x).starProjection (x - ζ)‖ ^ 2 ∂V.weight
    with hI_def
  set A := (V.weight (closedBall ζ (3 * s) \ q '' graphOver f univ)).toReal with hA_def
  set B := ∫ x in closedBall ζ (3 * s),
    ((P x).starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner ((P x).starProjection - (rotatedPlane q).starProjection) ∂V.weight with hB_def
  have hε2 : ε ^ 2 ≤ 1 / (288 * 15 ^ n * K) := by
    have := pow_le_pow_left₀ hε hε₂ 2
    rwa [inv_pow, Real.sq_sqrt hX.le, ← one_div] at this
  have hK1 : 0 ≤ 4 * 3 ^ n * K / ω := by positivity
  have h1 : s ^ n * s ^ 2 ≤ 4 * 3 ^ n * K / ω * (18 * s ^ 2 * (ε ^ 2 * m3 + A + B)) := by
    calc s ^ n * s ^ 2 = s ^ (n + 2) := (pow_add s n 2).symm
      _ ≤ 4 * 3 ^ n * K / ω * I := hL
      _ ≤ _ := mul_le_mul_of_nonneg_left hU2 hK1
  have hs2 : 0 < s ^ 2 := by positivity
  have h2 : s ^ n ≤ 4 * 3 ^ n * K / ω * 18 * (ε ^ 2 * m3 + A + B) := by
    have : s ^ n * s ^ 2 ≤ (4 * 3 ^ n * K / ω * 18 * (ε ^ 2 * m3 + A + B)) * s ^ 2 := by
      calc s ^ n * s ^ 2 ≤ _ := h1
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hs2
  have h3 : ε ^ 2 * m3 ≤ ε ^ 2 * (2 * ω * 3 ^ n * s ^ n) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg ε)
    calc m3 ≤ 2 * ω * (3 * s) ^ n := hm3
      _ = 2 * ω * 3 ^ n * s ^ n := by rw [mul_pow]; ring
  have h4 : 4 * 3 ^ n * K / ω * 18 * (ε ^ 2 * (2 * ω * 3 ^ n * s ^ n)) =
      144 * 9 ^ n * K * ε ^ 2 * s ^ n := by
    rw [show (9:ℝ) ^ n = 3 ^ n * 3 ^ n by rw [← mul_pow]; norm_num]
    field_simp
    ring
  have h5 : 144 * 9 ^ n * K * ε ^ 2 * s ^ n ≤ s ^ n / 2 := by
    have h9 : (9:ℝ) ^ n ≤ 15 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h' : 144 * 9 ^ n * K * ε ^ 2 ≤ 1 / 2 := by
      calc 144 * 9 ^ n * K * ε ^ 2 ≤ 144 * 15 ^ n * K * ε ^ 2 := by gcongr
        _ ≤ 144 * 15 ^ n * K * (1 / (288 * 15 ^ n * K)) := by gcongr
        _ = 1 / 2 := by field_simp; ring
    calc 144 * 9 ^ n * K * ε ^ 2 * s ^ n ≤ 1 / 2 * s ^ n :=
          mul_le_mul_of_nonneg_right h' (by positivity)
      _ = s ^ n / 2 := by ring
  have h6 : s ^ n ≤ s ^ n / 2 + 72 * 3 ^ n * K / ω * (A + B) := by
    calc s ^ n ≤ 4 * 3 ^ n * K / ω * 18 * (ε ^ 2 * m3 + A + B) := h2
      _ = 4 * 3 ^ n * K / ω * 18 * (ε ^ 2 * m3) + 72 * 3 ^ n * K / ω * (A + B) := by ring
      _ ≤ 4 * 3 ^ n * K / ω * 18 * (ε ^ 2 * (2 * ω * 3 ^ n * s ^ n)) +
            72 * 3 ^ n * K / ω * (A + B) := by gcongr
      _ = 144 * 9 ^ n * K * ε ^ 2 * s ^ n + 72 * 3 ^ n * K / ω * (A + B) := by rw [h4]
      _ ≤ s ^ n / 2 + 72 * 3 ^ n * K / ω * (A + B) := by gcongr
  have e : 144 * 3 ^ n * K / ω * (A + B) = 2 * (72 * 3 ^ n * K / ω * (A + B)) := by ring
  rw [e]
  linarith

private theorem exists_lipschitzWith_graph_of_cone : ∀ (n ℓ : ℕ) (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (ε R₀ : ℝ), 0 ≤ ε → ε ≤ 1 / 2 → 0 ≤ R₀ → (∀ y ∈ S, ∀ z ∈ S, infDist (y - z) (rotatedPlane q : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ ε * ‖y - z‖) → (∀ y ∈ S, infDist y (rotatedPlane q : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ R₀) → ∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ), LipschitzWith (Real.toNNReal (2 * Real.sqrt ℓ * ε)) f ∧ (∀ x, ‖f x‖ ≤ R₀) ∧ ∀ y ∈ S, ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ ‖y‖ ∧ q ((EuclideanSpace.finAddEquivProd.symm (x, (f x)))) = y := by
  intro n ℓ q S ε R₀ hε0 hε1 hR hcone hheight
  classical
  let a : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin n) := fun w =>
    (EuclideanSpace.finAddEquivProd (q.symm w)).1
  let b : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin ℓ) := fun w =>
    (EuclideanSpace.finAddEquivProd (q.symm w)).2
  have hab : ∀ w, EuclideanSpace.finAddEquivProd.symm (a w, b w) = q.symm w := by
    intro w
    simp only [a, b, Prod.mk.eta]
    exact EuclideanSpace.finAddEquivProd.symm_apply_apply _
  have hasub : ∀ y z, a (y - z) = a y - a z := by
    intro y z
    simp only [a, map_sub, Prod.fst_sub]
  have hbsub : ∀ y z, b (y - z) = b y - b z := by
    intro y z
    simp only [b, map_sub, Prod.snd_sub]
  have hnorm : ∀ w, ‖w‖ ^ 2 = ‖a w‖ ^ 2 + ‖b w‖ ^ 2 := by
    intro w
    rw [← norm_sq_finAddEquivProd_symm, hab, LinearIsometryEquiv.norm_map]
  have hbdist : ∀ w, ‖b w‖ ≤ infDist w (rotatedPlane q : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) := by
    intro w
    rw [← infDist_rotatedPlane q (a w) (b w), hab, LinearIsometryEquiv.apply_symm_apply]
  have hlipS : ∀ y ∈ S, ∀ z ∈ S, ‖b y - b z‖ ≤ 2 * ε * ‖a y - a z‖ := by
    intro y hy z hz
    have h1 : ‖b y - b z‖ ≤ ε * ‖y - z‖ := by
      rw [← hbsub]
      exact (hbdist (y - z)).trans (hcone y hy z hz)
    have h2 : ‖y - z‖ ^ 2 = ‖a y - a z‖ ^ 2 + ‖b y - b z‖ ^ 2 := by
      rw [hnorm, hasub, hbsub]
    have h3 : ‖y - z‖ ≤ ‖a y - a z‖ + ‖b y - b z‖ := by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
      nlinarith [norm_nonneg (a y - a z), norm_nonneg (b y - b z)]
    have h4 : ε * ‖y - z‖ ≤ ε * (‖a y - a z‖ + ‖b y - b z‖) :=
      mul_le_mul_of_nonneg_left h3 hε0
    have h5 : 0 ≤ (1 / 2 - ε) * ‖b y - b z‖ :=
      mul_nonneg (sub_nonneg.mpr hε1) (norm_nonneg _)
    nlinarith
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ) := fun x => b (Function.invFunOn a S x)
  have hgS : ∀ y ∈ S, g (a y) = b y := by
    intro y hy
    have hex : ∃ y' ∈ S, a y' = a y := ⟨y, hy, rfl⟩
    have := hlipS _ (Function.invFunOn_mem hex) y hy
    rw [Function.invFunOn_eq hex, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  have hglip : ∀ x ∈ a '' S, ∀ x' ∈ a '' S, ‖g x - g x'‖ ≤ 2 * ε * ‖x - x'‖ := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    rw [hgS y hy, hgS z hz]
    exact hlipS y hy z hz
  have hgb : ∀ y ∈ S, ‖b y‖ ≤ R₀ := fun y hy => (hbdist y).trans (hheight y hy)
  obtain ⟨F, hFA, hFL, hFb⟩ := exists_lipschitz_extension_of_norm_le n ℓ (a '' S) g (2 * ε) R₀
    (by linarith) hR hglip (by rintro _ ⟨y, hy, rfl⟩; rw [hgS y hy]; exact hgb y hy)
  refine ⟨F, ?_, hFb, ?_⟩
  · have hK : 0 ≤ 2 * Real.sqrt ℓ * ε := by positivity
    refine LipschitzWith.of_dist_le_mul fun x z => ?_
    rw [Real.coe_toNNReal _ hK, dist_eq_norm, dist_eq_norm]
    calc ‖F x - F z‖ ≤ Real.sqrt ℓ * (2 * ε) * ‖x - z‖ := hFL x z
      _ = 2 * Real.sqrt ℓ * ε * ‖x - z‖ := by ring
  · intro y hy
    refine ⟨a y, ?_, ?_⟩
    · have := hnorm y
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
        (by nlinarith [sq_nonneg ‖b y‖])
    · rw [hFA (a y) ⟨y, hy, rfl⟩, hgS y hy, hab, q.apply_symm_apply]

theorem support_eq_rotated_graphOver_of_small_tiltExcess {n ℓ : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : (n : ℝ) < p) : ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 4 ∧ ∀ L K : ℝ, 0 < L → L ≤ 1 → 0 ≤ K →
      ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U)
        (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (δ ρ : ℝ),
        0 < δ → δ ≤ (β * L) ^ (2 * n + 2) → V.allardHypotheses H p δ ρ →
        ∀ q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)),
          (∀ x ∈ V.supportInDomain ∩ closedBall 0 (2 * (δ * ρ)),
            infDist x (rotatedPlane q : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤
              K * δ ^ (1 / (2 * (n : ℝ) + 2)) * (δ * ρ)) →
          (∀ ξ ∈ V.supportInDomain ∩ closedBall 0 (δ * ρ / 2), ∀ σ : ℝ, 0 < σ →
            σ ≤ δ * ρ / 2 → V.tiltExcess ξ σ ⟨rotatedPlane q, finrank_rotatedPlane q⟩ ≤
              ENNReal.ofReal (β ^ 2 * L ^ 2)) →
          ∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ),
            LipschitzOnWith (Real.toNNReal L) f (closedBall 0 (δ * ρ / 4)) ∧
            (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ * ρ / 4),
              ‖f x‖ ≤ K * δ ^ (1 / (2 * (n : ℝ) + 2)) * (δ * ρ)) ∧
            V.supportInDomain ∩ closedBall 0 (δ * ρ / 4) =
              q '' graphOver f (closedBall 0 (δ * ρ / 4)) ∩ closedBall 0 (δ * ρ / 4) := by
  obtain ⟨δ₁, C₁, hδ₁, hC₁, hHC⟩ :=
    exists_height_and_cone_of_tiltExcess_le n ℓ hn p hp
  obtain ⟨δ₂, ε₂, C₂, hδ₂, hε₂, hC₂, hHE⟩ := exists_hole_bound_of_lipschitzWith n ℓ hn p hp
  have hgpNorm : ∀ (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin ℓ)),
      ‖EuclideanSpace.finAddEquivProd.symm (x, y)‖ ≤ ‖x‖ + ‖y‖ := by
    intro x y
    have h := norm_sq_finAddEquivProd_symm x y
    nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (EuclideanSpace.finAddEquivProd.symm (x, y)),
      mul_nonneg (norm_nonneg x) (norm_nonneg y)]
  have hgpCont : ∀ (g : ℝ → EuclideanSpace ℝ (Fin n)) (h : ℝ → EuclideanSpace ℝ (Fin ℓ)),
      Continuous g → Continuous h →
      Continuous fun t => EuclideanSpace.finAddEquivProd.symm (g t, h t) := fun g h hg hh =>
    EuclideanSpace.finAddEquivProd.symm.continuous.comp (hg.prodMk hh)
  have hhsCont := continuous_hilbertSchmidtInner_self (m := n + ℓ)
  have hhsB := hilbertSchmidtInner_bounds (m := n + ℓ)
  obtain ⟨β, hβpos, hβ4, hβδ₁, hβδ₂, hβC₁, hβA, hβD⟩ : ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 4 ∧
      β ≤ δ₁ ∧ β ≤ δ₂ ∧ β ≤ 1 / (64 * C₁) ∧ β ≤ min 1 ε₂ / (2 * Real.sqrt ℓ * C₁ + 1) ∧
      β ≤ 1 / (C₂ * 5 ^ n + 1) := by
    refine ⟨min (1 / 4) (min δ₁ (min δ₂ (min (1 / (64 * C₁))
      (min (min 1 ε₂ / (2 * Real.sqrt ℓ * C₁ + 1)) (1 / (C₂ * 5 ^ n + 1)))))), by positivity,
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [min_le_iff, le_refl, true_or, or_true]
  rw [le_div_iff₀ (by positivity)] at hβC₁ hβA hβD
  refine ⟨β, hβpos, hβ4, ?_⟩
  intro L K hL hL1 hK U V H δ ρ hδ hδβ hAH q hheight htilt
  have hAH' := hAH
  obtain ⟨-, -, ⟨M, θ, hVM, -⟩, -⟩ := hAH'
  obtain ⟨P, hPm, -, hVP⟩ := hVM.exists_aemeasurable_toMeasure_eq_map
  have hmeas : AEStronglyMeasurable (fun x => (P x).starProjection) V.weight :=
    Grassmannian.continuous_starProjection.comp_aestronglyMeasurable hPm.aestronglyMeasurable
  obtain ⟨hρ, -, -, h0, hBU, hmass, -⟩ := id hAH
  have hσ₀ : 0 < δ * ρ := mul_pos hδ hρ
  have hβL : β * L ≤ β := mul_le_of_le_one_right hβpos.le hL1
  have hδβL : δ ≤ β * L :=
    hδβ.trans (pow_le_of_le_one (by positivity) (by linarith) (by omega))
  have hδβ' : δ ≤ β := hδβL.trans hβL
  have hσρ : δ * ρ ≤ ρ / 4 := by nlinarith
  have hτ : δ ^ (1 / (2 * (n : ℝ) + 2)) ≤ β * L := by
    have hα : (1 / (2 * (n : ℝ) + 2)) = ((2 * n + 2 : ℕ) : ℝ)⁻¹ := by push_cast; ring
    rw [hα]
    calc δ ^ ((2 * n + 2 : ℕ) : ℝ)⁻¹ ≤ ((β * L) ^ (2 * n + 2)) ^ ((2 * n + 2 : ℕ) : ℝ)⁻¹ :=
          Real.rpow_le_rpow hδ.le hδβ (by positivity)
      _ = β * L := Real.pow_rpow_inv_natCast (by positivity) (by omega)
  have htilt' : ∀ ξ ∈ V.supportInDomain ∩ closedBall 0 (δ * ρ / 2), ∀ σ : ℝ, 0 < σ →
      σ ≤ δ * ρ / 2 → V.tiltExcess ξ σ ⟨rotatedPlane q, finrank_rotatedPlane q⟩ ≤
        ENNReal.ofReal ((β * L) ^ 2) := by
    intro ξ hξ σ hσ hσle
    rw [mul_pow]
    exact htilt ξ hξ σ hσ hσle
  obtain ⟨hH1, hH2⟩ := hHC U V H δ ρ hδ (hδβ'.trans hβδ₁) hAH q (β * L) hτ htilt'
  have hC₁βL : C₁ * (β * L) ≤ 1 / 64 := by
    have h : C₁ * (β * L) ≤ C₁ * β := mul_le_mul_of_nonneg_left hβL hC₁.le
    linarith
  have hSh : ∀ y ∈ V.supportInDomain ∩ closedBall 0 (δ * ρ / 2),
      infDist y (rotatedPlane q : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤
        min (K * δ ^ (1 / (2 * (n : ℝ) + 2)) * (δ * ρ)) (C₁ * (β * L) * (δ * ρ)) := by
    intro y hy
    have hy0 : ‖y‖ ≤ δ * ρ / 2 := mem_closedBall_zero_iff.1 hy.2
    exact le_min (hheight y ⟨hy.1, mem_closedBall_zero_iff.2 (by linarith)⟩)
      (hH1 y ⟨hy.1, mem_closedBall_zero_iff.2 (by linarith)⟩)
  obtain ⟨f, hfLip, hfR, hfS⟩ := exists_lipschitzWith_graph_of_cone n ℓ q
    (V.supportInDomain ∩ closedBall 0 (δ * ρ / 2)) (C₁ * (β * L))
    (min (K * δ ^ (1 / (2 * (n : ℝ) + 2)) * (δ * ρ)) (C₁ * (β * L) * (δ * ρ)))
    (by positivity) (by linarith) (le_min (by positivity) (by positivity)) hH2 hSh
  have hsq : 2 * Real.sqrt ℓ * C₁ * β ≤ 1 - β := by
    have := min_le_left 1 ε₂
    linarith
  have hsqε : 2 * Real.sqrt ℓ * C₁ * β ≤ ε₂ := by
    have := min_le_right 1 ε₂
    linarith
  have hLipL : 2 * Real.sqrt ℓ * (C₁ * (β * L)) ≤ L := by
    have h := mul_le_mul_of_nonneg_right hsq hL.le
    have hβL0 : 0 < β * L := mul_pos hβpos hL
    nlinarith
  have hLipε : 2 * Real.sqrt ℓ * (C₁ * (β * L)) ≤ ε₂ := by
    have h : 2 * Real.sqrt ℓ * C₁ * β * L ≤ 2 * Real.sqrt ℓ * C₁ * β :=
      mul_le_of_le_one_right (by positivity) hL1
    nlinarith
  have hf64 : ∀ x, ‖f x‖ ≤ δ * ρ / 64 := fun x => by
    have h := (hfR x).trans (min_le_right _ _)
    have h' : C₁ * (β * L) * (δ * ρ) ≤ 1 / 64 * (δ * ρ) :=
      mul_le_mul_of_nonneg_right hC₁βL hσ₀.le
    linarith
  refine ⟨f, (hfLip.weaken (Real.toNNReal_le_toNNReal hLipL)).lipschitzOnWith,
    fun x _ => (hfR x).trans (min_le_left _ _), Set.Subset.antisymm ?_ ?_⟩
  · rintro y ⟨hyV, hyB⟩
    have hy0 : ‖y‖ ≤ δ * ρ / 4 := mem_closedBall_zero_iff.1 hyB
    obtain ⟨x, hxy, hqx⟩ := hfS y ⟨hyV, mem_closedBall_zero_iff.2 (by linarith)⟩
    exact ⟨⟨(EuclideanSpace.finAddEquivProd.symm (x, (f x))), ⟨x, mem_closedBall_zero_iff.2 (hxy.trans hy0), rfl⟩, hqx⟩, hyB⟩
  · rintro ζ ⟨⟨g, ⟨xz, hxz, rfl⟩, rfl⟩, hζB⟩
    refine ⟨?_, hζB⟩
    by_contra hζV
    have hxz0 : ‖xz‖ ≤ δ * ρ / 4 := mem_closedBall_zero_iff.1 hxz
    have hζ0 : ‖q ((EuclideanSpace.finAddEquivProd.symm (xz, (f xz))))‖ ≤ δ * ρ / 4 := mem_closedBall_zero_iff.1 hζB
    have hζU : q ((EuclideanSpace.finAddEquivProd.symm (xz, (f xz)))) ∈ U :=
      hBU (mem_closedBall_zero_iff.2 (by linarith))
    have hsuppV : V.supportInDomain ⊆ V.weight.support := fun x hx => hx.2
    have hζpos : 0 < infDist (q ((EuclideanSpace.finAddEquivProd.symm (xz, (f xz))))) V.supportInDomain :=
      lt_of_lt_of_le ((Measure.isClosed_support.notMem_iff_infDist_pos ⟨0, hsuppV h0⟩).1
        fun h => hζV ⟨hζU, h⟩) (infDist_le_infDist_of_subset hsuppV ⟨0, h0⟩)
    obtain ⟨ζ', hζ'mem, hζ'norm, hdpos, hdle⟩ : ∃ ζ' ∈ q '' graphOver f univ,
        ‖ζ'‖ ≤ δ * ρ / 4 + δ * ρ / 64 ∧ 0 < infDist ζ' V.supportInDomain ∧
          infDist ζ' V.supportInDomain ≤ δ * ρ / 64 := by
      have hγc : Continuous fun t : ℝ => q ((EuclideanSpace.finAddEquivProd.symm ((t • xz), (f (t • xz))))) :=
        q.continuous.comp (hgpCont _ _ (continuous_id.smul continuous_const)
          (hfLip.continuous.comp (continuous_id.smul continuous_const)))
      have hφc : Continuous fun t : ℝ =>
          infDist (q ((EuclideanSpace.finAddEquivProd.symm ((t • xz), (f (t • xz)))))) V.supportInDomain :=
        (continuous_infDist_pt _).comp hγc
      have hφ0 : infDist (q ((EuclideanSpace.finAddEquivProd.symm (((0 : ℝ) • xz), (f ((0 : ℝ) • xz)))))) V.supportInDomain ≤
          δ * ρ / 64 := by
        calc infDist (q ((EuclideanSpace.finAddEquivProd.symm (((0 : ℝ) • xz), (f ((0 : ℝ) • xz)))))) V.supportInDomain
            ≤ dist (q ((EuclideanSpace.finAddEquivProd.symm (((0 : ℝ) • xz), (f ((0 : ℝ) • xz)))))) 0 :=
              infDist_le_dist_of_mem h0
          _ = ‖(EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), (f 0)))‖ := by
              rw [dist_zero_right, LinearIsometryEquiv.norm_map, zero_smul]
          _ ≤ ‖(0 : EuclideanSpace ℝ (Fin n))‖ + ‖f 0‖ := hgpNorm _ _
          _ ≤ δ * ρ / 64 := by rw [norm_zero, zero_add]; exact hf64 0
      have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
          q ((EuclideanSpace.finAddEquivProd.symm ((t • xz), (f (t • xz))))) ∈ q '' graphOver f univ ∧
            ‖q ((EuclideanSpace.finAddEquivProd.symm ((t • xz), (f (t • xz)))))‖ ≤ δ * ρ / 4 + δ * ρ / 64 := by
        intro t ht
        refine ⟨⟨_, ⟨t • xz, mem_univ _, rfl⟩, rfl⟩, ?_⟩
        rw [LinearIsometryEquiv.norm_map]
        have htx : ‖t • xz‖ ≤ δ * ρ / 4 := by
          rw [norm_smul, Real.norm_of_nonneg ht.1]
          calc t * ‖xz‖ ≤ 1 * ‖xz‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
            _ ≤ δ * ρ / 4 := by rw [one_mul]; exact hxz0
        calc ‖(EuclideanSpace.finAddEquivProd.symm ((t • xz), (f (t • xz))))‖ ≤ ‖t • xz‖ + ‖f (t • xz)‖ :=
              hgpNorm _ _
          _ ≤ δ * ρ / 4 + δ * ρ / 64 := add_le_add htx (hf64 _)
      by_cases h1 : infDist (q ((EuclideanSpace.finAddEquivProd.symm (xz, (f xz))))) V.supportInDomain ≤ δ * ρ / 64
      · obtain ⟨hm, hm'⟩ := hpt 1 ⟨zero_le_one, le_rfl⟩
        rw [one_smul] at hm hm'
        exact ⟨_, hm, hm', hζpos, h1⟩
      · rw [not_le] at h1
        obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc zero_le_one hφc.continuousOn
          ⟨hφ0, by simpa only [one_smul] using h1.le⟩
        have hteq' : infDist (q ((EuclideanSpace.finAddEquivProd.symm ((t • xz), (f (t • xz)))))) V.supportInDomain = δ * ρ / 64 :=
          hteq
        obtain ⟨hm, hm'⟩ := hpt t ht
        exact ⟨_, hm, hm', by rw [hteq']; positivity, hteq'.le⟩
    obtain ⟨y, hyV, hyd, hineq⟩ := hHE U V H δ ρ hδ (hδβ'.trans hβδ₂) hAH q f
      (2 * Real.sqrt ℓ * (C₁ * (β * L))) (by positivity) hLipε hfLip ζ' hζ'mem (by linarith)
      hdpos (by linarith)
    rw [setIntegral_toMeasure_eq_of_eq_map hPm hVP _ measurableSet_closedBall] at hineq
    set d := infDist ζ' V.supportInDomain
    have hnull : V.weight (closedBall ζ' (3 * (d / 2)) \ q '' graphOver f univ) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (Measure.measure_compl_support (μ := V.weight))
      obtain ⟨hxB, hxF⟩ := hx
      rw [Set.mem_compl_iff]
      intro hxμ
      apply hxF
      have hxζ : dist x ζ' ≤ 3 * (d / 2) := mem_closedBall.1 hxB
      have hx0 : ‖x‖ ≤ δ * ρ / 2 := by
        have h := norm_sub_norm_le x ζ'
        rw [← dist_eq_norm] at h
        linarith
      have hxU : x ∈ U := hBU (mem_closedBall_zero_iff.2 (by linarith))
      obtain ⟨x', -, hx'⟩ := hfS x ⟨⟨hxU, hxμ⟩, mem_closedBall_zero_iff.2 hx0⟩
      exact ⟨(EuclideanSpace.finAddEquivProd.symm (x', (f x'))), ⟨x', mem_univ _, rfl⟩, hx'⟩
    rw [hnull, ENNReal.toReal_zero, zero_add] at hineq
    have hy0 : ‖y‖ ≤ δ * ρ / 2 := by
      have h := norm_sub_norm_le y ζ'
      rw [← dist_eq_norm, hyd] at h
      linarith
    have hsub : closedBall ζ' (3 * (d / 2)) ⊆ closedBall y (5 * (d / 2)) := by
      intro x hx
      rw [mem_closedBall] at hx ⊢
      calc dist x y ≤ dist x ζ' + dist ζ' y := dist_triangle _ _ _
        _ ≤ 3 * (d / 2) + d := by rw [dist_comm ζ' y, hyd]; linarith
        _ = 5 * (d / 2) := by ring
    have hB5 : closedBall y (5 * (d / 2)) ⊆ closedBall 0 ρ :=
      closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)
    have hfin : V.weight (closedBall y (5 * (d / 2))) ≠ ⊤ :=
      ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmass) (measure_mono hB5)
    have hint : IntegrableOn (fun x => ((P x).starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner ((P x).starProjection - (rotatedPlane q).starProjection))
        (closedBall y (5 * (d / 2))) V.weight := by
      refine Measure.integrableOn_of_bounded (M := ((n + ℓ : ℕ) : ℝ) * 2 ^ 2) hfin
        (hhsCont.comp_aestronglyMeasurable (hmeas.sub aestronglyMeasurable_const))
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (hhsB _).1]
      refine (hhsB _).2.1.trans ?_
      have hpx : ‖(P x).starProjection‖ ≤ 1 := Submodule.starProjection_norm_le _
      gcongr
      calc ‖(P x).starProjection - (rotatedPlane q).starProjection‖
          ≤ ‖(P x).starProjection‖ + ‖(rotatedPlane q).starProjection‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add hpx (rotatedPlane q).starProjection_norm_le
        _ = 2 := by norm_num
    have hmono : ∫ x in closedBall ζ' (3 * (d / 2)),
          ((P x).starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner ((P x).starProjection - (rotatedPlane q).starProjection) ∂V.weight ≤
        ∫ x in closedBall y (5 * (d / 2)),
          ((P x).starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner ((P x).starProjection - (rotatedPlane q).starProjection) ∂V.weight :=
      setIntegral_mono_set hint (Filter.Eventually.of_forall fun x => (hhsB _).1)
        (Filter.Eventually.of_forall fun x hx => hsub hx)
    have h5s : 0 < 5 * (d / 2) := by positivity
    have htiltY : ((5 * (d / 2)) ^ n)⁻¹ * ∫ x in closedBall y (5 * (d / 2)),
          ((P x).starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner ((P x).starProjection - (rotatedPlane q).starProjection) ∂V.weight ≤
        β ^ 2 * L ^ 2 := by
      have h := htilt y ⟨hyV, mem_closedBall_zero_iff.2 hy0⟩ (5 * (d / 2)) h5s (by linarith)
      rwa [tiltExcess_eq_ofReal_integral V h5s (hB5.trans hBU),
        ENNReal.ofReal_le_ofReal_iff (by positivity),
        setIntegral_toMeasure_eq_of_eq_map hPm hVP _ measurableSet_closedBall] at h
    rw [inv_mul_le_iff₀ (by positivity)] at htiltY
    have hs : 0 < (d / 2) ^ n := by positivity
    have hβ2 : β ^ 2 * L ^ 2 ≤ β := by
      have hL2 : L ^ 2 ≤ 1 := pow_le_one₀ hL.le hL1
      calc β ^ 2 * L ^ 2 ≤ β ^ 2 * 1 := mul_le_mul_of_nonneg_left hL2 (by positivity)
        _ = β * β := by ring
        _ ≤ β * 1 := mul_le_mul_of_nonneg_left (by linarith) hβpos.le
        _ = β := mul_one β
    have hlt : C₂ * 5 ^ n * β < 1 := by linarith
    have hkey : C₂ * ((5 * (d / 2)) ^ n * (β ^ 2 * L ^ 2)) ≤
        (C₂ * 5 ^ n * β) * (d / 2) ^ n := by
      rw [mul_pow]
      calc C₂ * (5 ^ n * (d / 2) ^ n * (β ^ 2 * L ^ 2)) ≤ C₂ * (5 ^ n * (d / 2) ^ n * β) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβ2 (by positivity)) hC₂.le
        _ = (C₂ * 5 ^ n * β) * (d / 2) ^ n := by ring
    have hfinal : (C₂ * 5 ^ n * β) * (d / 2) ^ n < (d / 2) ^ n := by
      calc (C₂ * 5 ^ n * β) * (d / 2) ^ n < 1 * (d / 2) ^ n := mul_lt_mul_of_pos_right hlt hs
        _ = (d / 2) ^ n := one_mul _
    have hchain := mul_le_mul_of_nonneg_left (hmono.trans htiltY) hC₂.le
    linarith

end DifferentialGeometry.Analysis.GeometricMeasure.Allard
