/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Allard.TiltExcessDecay
public import DifferentialGeometry.Analysis.GeometricMeasure.Allard.AffineApproximation
public import DifferentialGeometry.Analysis.GeometricMeasure.Allard.LipschitzGraph
public import DifferentialGeometry.Analysis.GeometricMeasure.Allard.TiltIteration
public import DifferentialGeometry.Analysis.GeometricMeasure.Allard.TiltExcessHeightEstimate
public import DifferentialGeometry.Analysis.GeometricMeasure.Allard.GraphCampanato
public import DifferentialGeometry.Analysis.GeometricMeasure.Allard.AnyRadiusCone

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.Allard

open Varifold
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

private abbrev Amb (n ℓ : ℕ) := EuclideanSpace ℝ (Fin (n + ℓ))

private theorem hsSq_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E →L[ℝ] E) :
    (-A).hilbertSchmidtInner (-A) = A.hilbertSchmidtInner A := by
  rw [ContinuousLinearMap.hilbertSchmidtInner, ContinuousLinearMap.hilbertSchmidtInner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [neg_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_neg]

private theorem hsSq_add_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A B : E →L[ℝ] E) :
    (A + B).hilbertSchmidtInner (A + B) ≤
      2 * A.hilbertSchmidtInner A + 2 * B.hilbertSchmidtInner B := by
  have h := hilbertSchmidtInner_sub_self_le A (-B)
  rw [hsSq_neg B, sub_neg_eq_add] at h
  exact h

private theorem integrableOn_tilt_weight {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : Set E} {V : Varifold n U} {P : E → Grassmannian n E} (hP : AEMeasurable P V.weight)
    (hVP : V.toMeasure = V.weight.map (fun x => (x, P x))) {K : Set E} (hK : IsCompact K)
    (hKU : K ⊆ U) (T : Grassmannian n E) :
    IntegrableOn (fun x => ((P x).starProjection - T.starProjection).hilbertSchmidtInner
      ((P x).starProjection - T.starProjection)) K V.weight :=
  (integrableOn_toMeasure_iff_of_eq_map hP hVP
    (fun z : E × Grassmannian n E => ((z.2.starProjection - T.starProjection).hilbertSchmidtInner
      (z.2.starProjection - T.starProjection))) K).mp
    (integrableOn_hilbertSchmidtInner_tilt V hK hKU T.toSubmodule)

private noncomputable def tiltReal {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : Set E} (V : Varifold n U) (P : E → Grassmannian n E) (ξ : E) (s : ℝ)
    (T : Grassmannian n E) : ℝ :=
  (s ^ n)⁻¹ * ∫ x in closedBall ξ s,
    ((P x).starProjection - T.starProjection).hilbertSchmidtInner
      ((P x).starProjection - T.starProjection) ∂V.weight

private theorem tiltExcess_eq_ofReal_tiltReal {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : Set E} {V : Varifold n U} {P : E → Grassmannian n E}
    (hP : AEMeasurable P V.weight) (hVP : V.toMeasure = V.weight.map (fun x => (x, P x)))
    {ξ : E} {s : ℝ} (hs : 0 < s) (hsU : closedBall ξ s ⊆ U) (T : Grassmannian n E) :
    V.tiltExcess ξ s T = ENNReal.ofReal (tiltReal V P ξ s T) := by
  rw [tiltExcess_eq_ofReal_integral V hs hsU T]
  unfold tiltReal
  rw [setIntegral_toMeasure_eq_of_eq_map (F := ℝ) hP hVP
    (fun z : E × Grassmannian n E =>
      ((z.2.starProjection - T.starProjection).hilbertSchmidtInner
        (z.2.starProjection - T.starProjection))) measurableSet_closedBall]

private theorem tiltReal_mono_set {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : Set E} {V : Varifold n U} {P : E → Grassmannian n E} (hP : AEMeasurable P V.weight)
    (hVP : V.toMeasure = V.weight.map (fun x => (x, P x))) {A B : Set E} (hsub : A ⊆ B)
    (hK : IsCompact B) (hKU : B ⊆ U) (T : Grassmannian n E) :
    ∫ x in A, ((P x).starProjection - T.starProjection).hilbertSchmidtInner
        ((P x).starProjection - T.starProjection) ∂V.weight ≤
      ∫ x in B, ((P x).starProjection - T.starProjection).hilbertSchmidtInner
        ((P x).starProjection - T.starProjection) ∂V.weight :=
  setIntegral_mono_set (integrableOn_tilt_weight hP hVP hK hKU T)
    (Eventually.of_forall fun _ => hilbertSchmidtInner_self_nonneg _) hsub.eventuallyLE

private theorem tiltReal_triangle {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : Set E} {V : Varifold n U} {P : E → Grassmannian n E} (hP : AEMeasurable P V.weight)
    (hVP : V.toMeasure = V.weight.map (fun x => (x, P x))) {ξ : E} {s : ℝ} (hs : 0 < s)
    (hsU : closedBall ξ s ⊆ U) (S₁ S₂ : Grassmannian n E) :
    tiltReal V P ξ s S₂ ≤ 2 * tiltReal V P ξ s S₁ +
      2 * ((s ^ n)⁻¹ * (V.weight (closedBall ξ s)).toReal) *
        ((S₁.starProjection - S₂.starProjection).hilbertSchmidtInner
          (S₁.starProjection - S₂.starProjection)) := by
  have hfin : V.weight (closedBall ξ s) ≠ ∞ :=
    V.weight_finite_on_compact _ (isCompact_closedBall ξ s) hsU
  have hint1 : IntegrableOn (fun x => ((P x).starProjection - S₁.starProjection).hilbertSchmidtInner
      ((P x).starProjection - S₁.starProjection)) (closedBall ξ s) V.weight :=
    integrableOn_tilt_weight hP hVP (isCompact_closedBall ξ s) hsU S₁
  have hint2 : IntegrableOn (fun x => ((P x).starProjection - S₂.starProjection).hilbertSchmidtInner
      ((P x).starProjection - S₂.starProjection)) (closedBall ξ s) V.weight :=
    integrableOn_tilt_weight hP hVP (isCompact_closedBall ξ s) hsU S₂
  have hconst : IntegrableOn (fun _ : E =>
      (S₁.starProjection - S₂.starProjection).hilbertSchmidtInner
        (S₁.starProjection - S₂.starProjection)) (closedBall ξ s) V.weight :=
    integrableOn_const hfin
  have hle : ∫ x in closedBall ξ s,
        ((P x).starProjection - S₂.starProjection).hilbertSchmidtInner
          ((P x).starProjection - S₂.starProjection) ∂V.weight ≤
      ∫ x in closedBall ξ s, (2 * ((P x).starProjection - S₁.starProjection).hilbertSchmidtInner
          ((P x).starProjection - S₁.starProjection) +
        2 * ((S₁.starProjection - S₂.starProjection).hilbertSchmidtInner
          (S₁.starProjection - S₂.starProjection))) ∂V.weight := by
    refine integral_mono hint2 ((hint1.const_mul 2).add (hconst.const_mul 2)) fun x => ?_
    have h := hsSq_add_le ((P x).starProjection - S₁.starProjection)
      (S₁.starProjection - S₂.starProjection)
    rwa [sub_add_sub_cancel] at h
  rw [integral_add (hint1.const_mul 2) (hconst.const_mul 2), integral_const_mul,
    integral_const_mul, setIntegral_const, smul_eq_mul] at hle
  unfold tiltReal
  calc (s ^ n)⁻¹ * ∫ x in closedBall ξ s,
        ((P x).starProjection - S₂.starProjection).hilbertSchmidtInner
          ((P x).starProjection - S₂.starProjection) ∂V.weight
      ≤ (s ^ n)⁻¹ * (2 * (∫ x in closedBall ξ s,
            ((P x).starProjection - S₁.starProjection).hilbertSchmidtInner
              ((P x).starProjection - S₁.starProjection) ∂V.weight) +
          2 * ((V.weight (closedBall ξ s)).toReal *
            ((S₁.starProjection - S₂.starProjection).hilbertSchmidtInner
              (S₁.starProjection - S₂.starProjection)))) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.2 (pow_nonneg hs.le n))
    _ = 2 * ((s ^ n)⁻¹ * ∫ x in closedBall ξ s,
          ((P x).starProjection - S₁.starProjection).hilbertSchmidtInner
            ((P x).starProjection - S₁.starProjection) ∂V.weight) +
        2 * ((s ^ n)⁻¹ * (V.weight (closedBall ξ s)).toReal) *
          ((S₁.starProjection - S₂.starProjection).hilbertSchmidtInner
            (S₁.starProjection - S₂.starProjection)) := by ring

private theorem translate_weight_closedBall {n ℓ : ℕ} {U : Set (Amb n ℓ)}
    (V : Varifold n U) (ξ : Amb n ℓ) (s : ℝ) :
    (V.translate (-ξ)).weight (closedBall 0 s) = V.weight (closedBall ξ s) := by
  rw [translate_weight]
  rw [Measure.map_apply (measurable_add_const (-ξ)) measurableSet_closedBall]
  congr 1
  ext y
  simp only [Set.mem_preimage, mem_closedBall, dist_eq_norm, sub_eq_add_neg,
    neg_zero, add_zero]

private theorem translate_tiltExcess_zero {n ℓ : ℕ} {U : Set (Amb n ℓ)}
    (V : Varifold n U) (ξ : Amb n ℓ) (s : ℝ) (T : Grassmannian n (Amb n ℓ)) :
    (V.translate (-ξ)).tiltExcess 0 s T = V.tiltExcess ξ s T := by
  obtain ⟨-, -, -, ht, -⟩ := translate_tiltExcess_and_scaledLpNorm V ξ
  simpa using ht 0 s T

private theorem tiltExcessStar_translate {n ℓ : ℕ} {U : Set (Amb n ℓ)}
    (V : Varifold n U) (ξ : Amb n ℓ) (H : Amb n ℓ → Amb n ℓ) (p δ : ℝ)
    (z : Amb n ℓ) (s : ℝ) (T : Grassmannian n (Amb n ℓ)) :
    (V.translate (-ξ)).tiltExcessStar (fun y => H (y + ξ)) p δ z s T =
      V.tiltExcessStar H p δ (z + ξ) s T := by
  obtain ⟨-, -, -, ht, hsc⟩ := translate_tiltExcess_and_scaledLpNorm V ξ
  unfold Varifold.tiltExcessStar
  rw [ht z s T, hsc H p z s]

theorem exists_tiltExcess_decay_plane {n ℓ : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : (n : ℝ) < p) :
    ∃ δI CII CIII : ℝ, 0 < δI ∧ 0 < CII ∧ 0 < CIII ∧
      ∀ {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} (V : Varifold n U)
        (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (δ ρ : ℝ),
        0 < δ → δ ≤ δI → V.allardHypotheses H p δ ρ →
        ∀ ξ ∈ V.supportInDomain ∩ closedBall 0 (δ * ρ), ∀ σ : ℝ, 0 < σ → σ ≤ δ * ρ / 2 →
        ∀ S₀ : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))),
          ∃ S : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))),
          ENNReal.ofReal ((S.starProjection - S₀.starProjection).hilbertSchmidtInner
              (S.starProjection - S₀.starProjection)) ≤
            ENNReal.ofReal CII * V.tiltExcessStar H p δ ξ σ S₀ ∧
          ∀ s : ℝ, 0 < s → s ≤ σ →
            V.tiltExcess ξ s S ≤
              ENNReal.ofReal (CIII * (s / σ) ^ (2 * (1 - (n : ℝ) / p))) *
                V.tiltExcessStar H p δ ξ σ S₀ := by
  obtain ⟨η, δd, hη0, hη4, hδd0, hδd4, hdecay⟩ := tilt_excess_decay (ℓ := ℓ) hn hp
  obtain ⟨C0, δP, hC00, hδP0, hδP8, hC0δP, hdens⟩ :=
    density_and_multiplicity_bounds_of_allardHypotheses ℓ hn hp
  obtain ⟨CII, CIII, hCII, hCIII, hiter⟩ :=
    exists_tiltExcess_le_rpow_of_tiltExcessStar_decay (n := n) hp hη0
      (hη4.trans_lt (by norm_num)) (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨min δP δd, CII, CIII, lt_min hδP0 hδd0, hCII, hCIII, ?_⟩
  intro U V H δ ρ hδ hδI hA ξ hξ σ hσ hσδ S₀
  have hδP : δ ≤ δP := hδI.trans (min_le_left _ _)
  have hδd : δ ≤ δd := hδI.trans (min_le_right _ _)
  have hρ : 0 < ρ := hA.1
  have hξn : ‖ξ‖ ≤ δ * ρ := mem_closedBall_zero_iff.1 hξ.2
  have hδρ0 : 0 < δ * ρ := mul_pos hδ hρ
  have hδ8 : δ ≤ 1 / 8 := hδP.trans hδP8
  have hδρρ : δ * ρ ≤ ρ / 8 := by nlinarith [hρ.le, hδ8]
  have hσρ : σ ≤ ρ / 2 := by nlinarith [hσδ, hδρρ]
  have hU' : closedBall (0 : Amb n ℓ) σ ⊆ (fun y : Amb n ℓ => y + -ξ) '' U := by
    intro y hy
    have hyn : ‖y‖ ≤ σ := mem_closedBall_zero_iff.1 hy
    have hyU : y + ξ ∈ U := by
      refine hA.2.2.2.2.1 (mem_closedBall_zero_iff.2 ?_)
      calc ‖y + ξ‖ ≤ ‖y‖ + ‖ξ‖ := norm_add_le _ _
        _ ≤ σ + δ * ρ := by linarith
        _ ≤ ρ := by nlinarith [hσδ, hδρρ]
    exact ⟨y + ξ, hyU, by simp⟩
  have hdensW : ∀ s : ℝ, 0 < s → s ≤ σ →
      ENNReal.ofReal ((1 / 2 : ℝ) * euclideanUnitBallVolume n * s ^ n) ≤
        (V.translate (-ξ)).weight (closedBall 0 s) ∧
      (V.translate (-ξ)).weight (closedBall 0 s) ≤
        ENNReal.ofReal (2 * euclideanUnitBallVolume n * s ^ n) := by
    intro s hs hsσ
    have hsρ : s ≤ ρ / 2 := hsσ.trans hσρ
    have hy : ‖ξ‖ ≤ 3 * δ * ρ := by linarith
    obtain ⟨hup, hlow, -⟩ := hdens U V H δ ρ hδ hδP hA
    rw [translate_weight_closedBall]
    have hCδ : C0 * δ ≤ 1 / 2 := by
      calc C0 * δ = δ * C0 := by ring
        _ ≤ δP * C0 := mul_le_mul_of_nonneg_right hδP hC00.le
        _ = C0 * δP := by ring
        _ ≤ 1 / 2 := hC0δP
    have hωs : 0 ≤ euclideanUnitBallVolume n * s ^ n :=
      mul_nonneg (euclideanUnitBallVolume_pos n).le (pow_nonneg hs.le n)
    refine ⟨ENNReal.ofReal_le_ofReal ?_ |>.trans (hlow ξ hξ.1 hy s hs hsρ), ?_⟩
    · nlinarith
    · refine (hup ξ hy s hs hsρ).trans (ENNReal.ofReal_le_ofReal ?_)
      nlinarith
  have hdecayW : ∀ s : ℝ, 0 < s → s ≤ σ → ∀ T : Grassmannian n (Amb n ℓ),
      ∃ S : Grassmannian n (Amb n ℓ),
        (V.translate (-ξ)).tiltExcessStar (fun y => H (y + ξ)) p δ 0 (η * s) S ≤
          ENNReal.ofReal (η ^ (2 * (1 - (n : ℝ) / p))) *
            (V.translate (-ξ)).tiltExcessStar (fun y => H (y + ξ)) p δ 0 s T := by
    intro s hs hsσ T
    obtain ⟨S, hS⟩ := hdecay U V.isOpen_domain V H δ ρ hδ hδd hA s hs (hsσ.trans hσδ) ξ hξ T
    refine ⟨S, ?_⟩
    simpa only [tiltExcessStar_translate V ξ H p δ 0 (η * s) S,
      tiltExcessStar_translate V ξ H p δ 0 s T, zero_add] using hS
  obtain ⟨S, hS1, hS2⟩ := hiter (V := V.translate (-ξ)) (H := fun y => H (y + ξ))
    (δ := δ) (σ := σ) hσ hU' hdensW hdecayW S₀
  refine ⟨S, ?_, ?_⟩
  · simpa only [tiltExcessStar_translate V ξ H p δ 0 σ S₀, zero_add] using hS1
  · intro s hs hsσ
    simpa only [translate_tiltExcess_zero V ξ s S,
      tiltExcessStar_translate V ξ H p δ 0 σ S₀, zero_add] using hS2 s hs hsσ

private theorem scaledLpNorm_le_of_subset {n ℓ : ℕ} {U : Set (Amb n ℓ)} (V : Varifold n U)
    (H : Amb n ℓ → Amb n ℓ) {p : ℝ} {z w : Amb n ℓ} {s t : ℝ}
    (hp : 0 < p) (hs : 0 < s) (hst : s ≤ t) (hsub : closedBall z s ⊆ closedBall w t) :
    V.scaledLpNorm H p z s ≤
      ENNReal.ofReal ((s / t) ^ ((p - n) / p)) * V.scaledLpNorm H p w t := by
  have ht : 0 < t := hs.trans_le hst
  have hst' : 0 ≤ s / t := (div_pos hs ht).le
  have hI : ∫⁻ x in closedBall z s, ‖H x‖ₑ ^ p ∂V.weight
      ≤ ∫⁻ x in closedBall w t, ‖H x‖ₑ ^ p ∂V.weight :=
    lintegral_mono_set hsub
  have hsplit : ENNReal.ofReal (s ^ (p - n))
      = ENNReal.ofReal ((s / t) ^ (p - n)) * ENNReal.ofReal (t ^ (p - n)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hst' _), Real.div_rpow hs.le ht.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht _).ne']
  have hp' : 0 ≤ 1 / p := (one_div_pos.mpr hp).le
  unfold Varifold.scaledLpNorm
  rw [ENNReal.ofReal_rpow_of_pos hs, ENNReal.ofReal_rpow_of_pos ht]
  calc (ENNReal.ofReal (s ^ (p - n)) * ∫⁻ x in closedBall z s, ‖H x‖ₑ ^ p ∂V.weight) ^ (1 / p)
      ≤ (ENNReal.ofReal ((s / t) ^ (p - n)) * (ENNReal.ofReal (t ^ (p - n))
          * ∫⁻ x in closedBall w t, ‖H x‖ₑ ^ p ∂V.weight)) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow ?_ hp'
        rw [hsplit, mul_assoc]
        gcongr
    _ = ENNReal.ofReal ((s / t) ^ (p - n)) ^ (1 / p) * (ENNReal.ofReal (t ^ (p - n))
          * ∫⁻ x in closedBall w t, ‖H x‖ₑ ^ p ∂V.weight) ^ (1 / p) :=
        ENNReal.mul_rpow_of_nonneg _ _ hp'
    _ = ENNReal.ofReal ((s / t) ^ ((p - n) / p)) * (ENNReal.ofReal (t ^ (p - n))
          * ∫⁻ x in closedBall w t, ‖H x‖ₑ ^ p ∂V.weight) ^ (1 / p) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hst' _) hp', ← Real.rpow_mul hst',
          mul_one_div]

private theorem young_le {p : ℝ} (hp : 1 ≤ p) {s c : ℝ} (hs : 0 ≤ s) (hc : 0 < c) :
    s ≤ c + c ^ (1 - p) * s ^ p := by
  rcases le_or_gt s c with hsc | hsc
  · have : 0 ≤ c ^ (1 - p) * s ^ p :=
      mul_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hs _)
    linarith
  · have hspos : 0 < s := hc.trans hsc
    have h1 : c ^ (p - 1) ≤ s ^ (p - 1) := Real.rpow_le_rpow hc.le hsc.le (by linarith)
    have h2 : s ^ (p - 1) * s = s ^ p := by rw [← Real.rpow_add_one hspos.ne', sub_add_cancel]
    have h3 : c ^ (1 - p) * c ^ (p - 1) = 1 := by
      rw [← Real.rpow_add hc, show 1 - p + (p - 1) = 0 by ring, Real.rpow_zero]
    have h4 : 0 ≤ c ^ (1 - p) := Real.rpow_nonneg hc.le _
    calc s = c ^ (1 - p) * c ^ (p - 1) * s := by rw [h3, one_mul]
      _ ≤ c ^ (1 - p) * s ^ (p - 1) * s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h4) hspos.le
      _ = c ^ (1 - p) * s ^ p := by rw [mul_assoc, h2]
      _ ≤ c + c ^ (1 - p) * s ^ p := by linarith

private theorem integral_norm_meanCurvature_le {n ℓ : ℕ} {p : ℝ} (hp : (n : ℝ) < p)
    (hp1 : 1 ≤ p) {U : Set (Amb n ℓ)} {V : Varifold n U} {H : Amb n ℓ → Amb n ℓ} {δ ρ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hA : V.allardHypotheses H p δ ρ) :
    ∫ x in closedBall (0 : Amb n ℓ) ρ, ‖H x‖ ∂V.weight ≤
      (2 * euclideanUnitBallVolume n + 1) * δ * ρ ^ n / ρ := by
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg n) hp
  obtain ⟨hρ, hHmc, -, -, hBU, hmass, hKρ⟩ := hA
  have hω : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  have hHint : IntegrableOn H (closedBall (0 : Amb n ℓ) ρ) V.weight :=
    hHmc.1.integrableOn_compact_subset hBU (isCompact_closedBall _ _)
  obtain ⟨I, hIdef⟩ : ∃ I, I = ∫⁻ x in closedBall (0 : Amb n ℓ) ρ, ‖H x‖ₑ ^ p ∂V.weight :=
    ⟨_, rfl⟩
  have hI : I ≤ ENNReal.ofReal (ρ ^ ((n : ℝ) - p) * δ ^ p) := by
    have h1 : ENNReal.ofReal (ρ ^ (p - n)) * I ≤ ENNReal.ofReal (δ ^ p) := by
      have h := ENNReal.rpow_le_rpow hKρ hp0.le
      unfold Varifold.scaledLpNorm at h
      rw [one_div, ENNReal.rpow_inv_rpow hp0.ne'] at h
      rw [ENNReal.ofReal_rpow_of_nonneg hδ.le hp0.le] at h
      rw [ENNReal.ofReal_rpow_of_nonneg (p := p - n) hρ.le (by linarith), ← hIdef] at h
      exact h
    calc I = ENNReal.ofReal (ρ ^ ((n : ℝ) - p)) * (ENNReal.ofReal (ρ ^ (p - n)) * I) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _), ← Real.rpow_add hρ,
            show (n : ℝ) - p + (p - n) = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (ρ ^ ((n : ℝ) - p)) * ENNReal.ofReal (δ ^ p) := mul_le_mul_right h1 _
      _ = ENNReal.ofReal (ρ ^ ((n : ℝ) - p) * δ ^ p) :=
          (ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _)).symm
  have hc : 0 < δ / ρ := div_pos hδ hρ
  have hpt' : ∀ x, ENNReal.ofReal ‖H x‖ ≤
      ENNReal.ofReal (δ / ρ) + ENNReal.ofReal ((δ / ρ) ^ (1 - p)) * ‖H x‖ₑ ^ p := by
    intro x
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _), ← ENNReal.ofReal_add hc.le
        (mul_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg (norm_nonneg _) _))]
    exact ENNReal.ofReal_le_ofReal (young_le hp1 (norm_nonneg _) hc)
  have hrp : (δ / ρ) ^ (1 - p) * (ρ ^ ((n : ℝ) - p) * δ ^ p) = δ * ρ ^ n / ρ := by
    rw [Real.div_rpow hδ.le hρ.le]
    have e1 : δ ^ (1 - p) * δ ^ p = δ := by
      rw [← Real.rpow_add hδ, sub_add_cancel, Real.rpow_one]
    have e2 : ρ ^ ((n : ℝ) - p) / ρ ^ (1 - p) = ρ ^ n / ρ := by
      rw [← Real.rpow_sub hρ, show (n : ℝ) - p - (1 - p) = (n : ℝ) - 1 by ring,
        Real.rpow_sub_one hρ.ne', Real.rpow_natCast]
    calc δ ^ (1 - p) / ρ ^ (1 - p) * (ρ ^ ((n : ℝ) - p) * δ ^ p)
        = (δ ^ (1 - p) * δ ^ p) * (ρ ^ ((n : ℝ) - p) / ρ ^ (1 - p)) := by ring
      _ = δ * ρ ^ n / ρ := by rw [e1, e2]; ring
  have hlint : ∫⁻ x in closedBall (0 : Amb n ℓ) ρ, ENNReal.ofReal ‖H x‖ ∂V.weight ≤
      ENNReal.ofReal ((2 * euclideanUnitBallVolume n + 1) * δ * ρ ^ n / ρ) := by
    calc ∫⁻ x in closedBall (0 : Amb n ℓ) ρ, ENNReal.ofReal ‖H x‖ ∂V.weight
        ≤ ∫⁻ x in closedBall (0 : Amb n ℓ) ρ, (ENNReal.ofReal (δ / ρ) +
            ENNReal.ofReal ((δ / ρ) ^ (1 - p)) * ‖H x‖ₑ ^ p) ∂V.weight :=
          lintegral_mono fun x => hpt' x
      _ = ENNReal.ofReal (δ / ρ) * V.weight (closedBall 0 ρ) +
            ENNReal.ofReal ((δ / ρ) ^ (1 - p)) * I := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hIdef]
      _ ≤ ENNReal.ofReal (δ / ρ) *
            ENNReal.ofReal ((1 + δ) * (euclideanUnitBallVolume n * ρ ^ n)) +
            ENNReal.ofReal ((δ / ρ) ^ (1 - p)) * ENNReal.ofReal (ρ ^ ((n : ℝ) - p) * δ ^ p) :=
          add_le_add (mul_le_mul_right hmass _) (mul_le_mul_right hI _)
      _ = ENNReal.ofReal (δ / ρ * ((1 + δ) * (euclideanUnitBallVolume n * ρ ^ n)) +
            (δ / ρ) ^ (1 - p) * (ρ ^ ((n : ℝ) - p) * δ ^ p)) := by
          rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal ((2 * euclideanUnitBallVolume n + 1) * δ * ρ ^ n / ρ) := by
          apply ENNReal.ofReal_le_ofReal
          rw [hrp]
          have h1 : δ / ρ * ((1 + δ) * (euclideanUnitBallVolume n * ρ ^ n)) ≤
              2 * euclideanUnitBallVolume n * δ * ρ ^ n / ρ := by
            rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hρ]
            have h0 : 0 ≤ δ * (euclideanUnitBallVolume n * ρ ^ n) := by positivity
            calc δ * ((1 + δ) * (euclideanUnitBallVolume n * ρ ^ n))
                = (1 + δ) * (δ * (euclideanUnitBallVolume n * ρ ^ n)) := by ring
              _ ≤ 2 * (δ * (euclideanUnitBallVolume n * ρ ^ n)) :=
                  mul_le_mul_of_nonneg_right (by linarith) h0
              _ = 2 * euclideanUnitBallVolume n * δ * ρ ^ n := by ring
          have h2 : (2 * euclideanUnitBallVolume n + 1) * δ * ρ ^ n / ρ =
              2 * euclideanUnitBallVolume n * δ * ρ ^ n / ρ + δ * ρ ^ n / ρ := by ring
          linarith
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => norm_nonneg _)
    hHint.norm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint

private theorem tiltReal_le_of_subset_scale {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : Set E} {V : Varifold n U} {P : E → Grassmannian n E} (hP : AEMeasurable P V.weight)
    (hVP : V.toMeasure = V.weight.map (fun x => (x, P x)))
    {ξ ζ : E} {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hsub : closedBall ξ s ⊆ closedBall ζ t) (hKU : closedBall ζ t ⊆ U)
    (T : Grassmannian n E) :
    tiltReal V P ξ s T ≤ (t / s) ^ n * tiltReal V P ζ t T := by
  have ht : 0 < t := hs.trans_le hst
  have h1 : ∫ x in closedBall ξ s,
      ((P x).starProjection - T.starProjection).hilbertSchmidtInner
        ((P x).starProjection - T.starProjection) ∂V.weight ≤
      ∫ x in closedBall ζ t,
        ((P x).starProjection - T.starProjection).hilbertSchmidtInner
          ((P x).starProjection - T.starProjection) ∂V.weight :=
    tiltReal_mono_set hP hVP hsub (isCompact_closedBall ζ t) hKU T
  have ht' : t ^ n * tiltReal V P ζ t T =
      ∫ x in closedBall ζ t,
        ((P x).starProjection - T.starProjection).hilbertSchmidtInner
          ((P x).starProjection - T.starProjection) ∂V.weight := by
    unfold tiltReal
    field_simp
  unfold tiltReal
  calc (s ^ n)⁻¹ * ∫ x in closedBall ξ s,
        ((P x).starProjection - T.starProjection).hilbertSchmidtInner
          ((P x).starProjection - T.starProjection) ∂V.weight
      ≤ (s ^ n)⁻¹ * (t ^ n * tiltReal V P ζ t T) :=
        mul_le_mul_of_nonneg_left (h1.trans ht'.ge) (by positivity)
    _ = (t / s) ^ n * tiltReal V P ζ t T := by
        rw [div_pow]
        field_simp

private noncomputable def regularityCL₁ : ℝ := 16 * (Analysis.CutoffProfile.derivBound * (8 / 3)) ^ 2
private noncomputable def regularityCL₂ : ℝ := 4

private theorem regularityCL₁_nonneg : 0 ≤ regularityCL₁ := by
  unfold regularityCL₁; positivity

private theorem regularityCL₂_nonneg : 0 ≤ regularityCL₂ := by
  unfold regularityCL₂; norm_num

private theorem tiltReal_le_of_height {n ℓ : ℕ} {p : ℝ} (_hp : (n : ℝ) < p)
    {U : Set (Amb n ℓ)} {V : Varifold n U} {H : Amb n ℓ → Amb n ℓ}
    {P : Amb n ℓ → Grassmannian n (Amb n ℓ)} (hP : AEMeasurable P V.weight)
    (hVP : V.toMeasure = V.weight.map (fun x => (x, P x)))
    (hH : V.hasMeanCurvature H) {ζ : Amb n ℓ} {R h K : ℝ} (hR : 0 < R) (hh : 0 ≤ h)
    (T : Grassmannian n (Amb n ℓ))
    (hheight : ∀ x ∈ V.supportInDomain ∩ closedBall ζ (2 * R),
      infDist (x - ζ) (T.toSubmodule : Set (Amb n ℓ)) ≤ h)
    (hsubU : closedBall ζ (2 * R) ⊆ U)
    (hfin : V.weight (closedBall ζ (2 * R)) ≠ ∞)
    (hweight : (V.weight (closedBall ζ (2 * R))).toReal ≤
      2 * euclideanUnitBallVolume n * (2 * R) ^ n)
    (hHb : ∫ x in closedBall ζ (2 * R), ‖H x‖ ∂V.weight ≤ K) :
    tiltReal V P ζ R T ≤ (R ^ n)⁻¹ * (regularityCL₁ * ((2 * R) ^ 2)⁻¹ *
        (h ^ 2 * (2 * euclideanUnitBallVolume n * (2 * R) ^ n)) + regularityCL₂ * h * K) := by
  have h2R : 0 < 2 * R := by positivity
  have hA := integral_tilt_le_height_add_l1_meanCurvature hH h2R hsubU T hheight
  rw [show 2 * R / 2 = R by ring] at hA
  have hJeq : ∫ z in closedBall ζ R ×ˢ (univ : Set (Grassmannian n (Amb n ℓ))),
      ((z.2.starProjection - T.starProjection).hilbertSchmidtInner
        (z.2.starProjection - T.starProjection)) ∂V.toMeasure =
      ∫ x in closedBall ζ R, ((P x).starProjection - T.starProjection).hilbertSchmidtInner
        ((P x).starProjection - T.starProjection) ∂V.weight :=
    setIntegral_toMeasure_eq_of_eq_map (F := ℝ) hP hVP
      (fun z : Amb n ℓ × Grassmannian n (Amb n ℓ) =>
        ((z.2.starProjection - T.starProjection).hilbertSchmidtInner
          (z.2.starProjection - T.starProjection))) measurableSet_closedBall
  rw [hJeq] at hA
  have hI1 : ∫ x in closedBall ζ (2 * R),
      infDist (x - ζ) (T.toSubmodule : Set (Amb n ℓ)) ^ 2 ∂V.weight ≤
      h ^ 2 * (V.weight (closedBall ζ (2 * R))).toReal := by
    refine (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const_ae hfin.lt_top ?_)
    filter_upwards [ae_restrict_of_ae (ae_mem_supportInDomain V),
      ae_restrict_mem measurableSet_closedBall] with x hx1 hx2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ infDist_nonneg (hheight x ⟨hx1, hx2⟩) 2
  have hI1' : ∫ x in closedBall ζ (2 * R),
      infDist (x - ζ) (T.toSubmodule : Set (Amb n ℓ)) ^ 2 ∂V.weight ≤
      h ^ 2 * (2 * euclideanUnitBallVolume n * (2 * R) ^ n) :=
    hI1.trans (mul_le_mul_of_nonneg_left hweight (sq_nonneg h))
  unfold tiltReal
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact hA.trans (add_le_add
    (mul_le_mul_of_nonneg_left hI1' (mul_nonneg regularityCL₁_nonneg (by positivity)))
    (mul_le_mul_of_nonneg_left hHb (mul_nonneg regularityCL₂_nonneg hh)))

private theorem integral_norm_le_of_subset {n ℓ : ℕ} {U : Set (Amb n ℓ)}
    {V : Varifold n U} {H : Amb n ℓ → Amb n ℓ} {A B : Set (Amb n ℓ)}
    (hint : IntegrableOn H B V.weight) (hsub : A ⊆ B) :
    ∫ x in A, ‖H x‖ ∂V.weight ≤ ∫ x in B, ‖H x‖ ∂V.weight :=
  setIntegral_mono_set hint.norm (Eventually.of_forall fun _ => norm_nonneg _) hsub.eventuallyLE

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem sq_norm_sub_le_log_mul_lintegral {ℓ : ℕ} (φ φ' : ℝ → Rn ℓ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hderiv : ∀ t ∈ Icc a b, HasDerivAt φ (φ' t) t)
    (hcont : ContinuousOn φ' (Icc a b)) :
    ENNReal.ofReal (‖φ b - φ a‖ ^ 2) ≤
      ENNReal.ofReal (Real.log (b / a)) * ∫⁻ t in Ioo a b, ENNReal.ofReal (t * ‖φ' t‖ ^ 2) := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  have hb : 0 < b := ha.trans hab'
  have hU : uIcc a b = Icc a b := uIcc_of_le hab
  have hpos : ∀ t ∈ Icc a b, 0 < t := fun t ht => ha.trans_le ht.1
  have hcN : ContinuousOn (fun t => ‖φ' t‖) (Icc a b) := hcont.norm
  have hcI : ContinuousOn (fun t => t * ‖φ' t‖ ^ 2) (Icc a b) := continuousOn_id.mul (hcN.pow 2)
  have hcInv : ContinuousOn (fun t : ℝ => t⁻¹) (Icc a b) :=
    continuousOn_inv₀.mono fun t ht => (hpos t ht).ne'
  have hint' : IntervalIntegrable φ' volume a b := (hU ▸ hcont).intervalIntegrable
  have hFTC : ∫ t in a..b, φ' t = φ b - φ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [hU]) hint'
  set J := ∫ t in a..b, ‖φ' t‖ with hJdef
  set I := ∫ t in a..b, t * ‖φ' t‖ ^ 2 with hIdef
  set L := Real.log (b / a) with hLdef
  have hJ : ‖φ b - φ a‖ ≤ J := by
    rw [← hFTC]; exact intervalIntegral.norm_integral_le_integral_norm hab
  have hL : ∫ t in a..b, t⁻¹ = L := integral_inv_of_pos ha hb
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg hab (fun t _ => norm_nonneg _)
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hab (fun t ht =>
    mul_nonneg (hpos t ht).le (sq_nonneg _))
  have hLpos : 0 < L := Real.log_pos ((one_lt_div ha).mpr hab')
  have hlam : ∀ lam : ℝ, 0 < lam → 2 * lam * J ≤ lam ^ 2 * I + L := by
    intro lam hlampos
    have hmono : ∫ t in a..b, 2 * lam * ‖φ' t‖ ≤
        ∫ t in a..b, (lam ^ 2 * (t * ‖φ' t‖ ^ 2) + t⁻¹) := by
      apply intervalIntegral.integral_mono_on hab
      · exact (hU ▸ (hcN.const_smul (2 * lam))).intervalIntegrable
      · exact (hU ▸ ((hcI.const_smul (lam ^ 2)).add hcInv)).intervalIntegrable
      · intro t ht
        have ht0 := hpos t ht
        have e : lam ^ 2 * (t * ‖φ' t‖ ^ 2) + t⁻¹ - 2 * lam * ‖φ' t‖ =
            (lam * t * ‖φ' t‖ - 1) ^ 2 / t := by
          field_simp; ring
        have : 0 ≤ lam ^ 2 * (t * ‖φ' t‖ ^ 2) + t⁻¹ - 2 * lam * ‖φ' t‖ := by
          rw [e]; exact div_nonneg (sq_nonneg _) ht0.le
        exact sub_nonneg.mp this
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, hL] at hmono
    · exact hmono
    · exact (hU ▸ (hcI.const_smul (lam ^ 2))).intervalIntegrable
    · exact (hU ▸ hcInv).intervalIntegrable
  have hJ2 : J ^ 2 ≤ L * I := by
    rcases hI0.eq_or_lt with hI | hI
    · have hJz : J ≤ 0 := by
        by_contra h
        have h' : 0 < J := not_le.mp h
        have := hlam (L / J) (div_pos hLpos h')
        rw [← hI, mul_zero, zero_add] at this
        have e : 2 * (L / J) * J = 2 * L := by field_simp
        rw [e] at this
        linarith only [this, hLpos]
      have : J = 0 := le_antisymm hJz hJ0
      rw [this, ← hI]; simp
    · rcases hJ0.eq_or_lt with hJz | hJpos
      · rw [← hJz, sq, zero_mul]
        exact mul_nonneg hLpos.le hI.le
      obtain ⟨u, hu0, hu⟩ : ∃ u, 0 < u ∧ J = u * I :=
        ⟨J / I, div_pos hJpos hI, (div_mul_cancel₀ J hI.ne').symm⟩
      have h := hlam u hu0
      rw [hu] at h ⊢
      have h' : u ^ 2 * I ≤ L := by linarith only [h]
      calc (u * I) ^ 2 = u ^ 2 * I * I := by ring
        _ ≤ L * I := mul_le_mul_of_nonneg_right h' hI.le
  have hIlint : ENNReal.ofReal I = ∫⁻ t in Ioo a b, ENNReal.ofReal (t * ‖φ' t‖ ^ 2) := by
    rw [hIdef, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal]
    · exact (hcI.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have : 0 < t := ha.trans ht.1
      positivity
  calc ENNReal.ofReal (‖φ b - φ a‖ ^ 2) ≤ ENNReal.ofReal (L * I) := by
        apply ENNReal.ofReal_le_ofReal
        calc ‖φ b - φ a‖ ^ 2 ≤ J ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hJ 2
          _ ≤ L * I := hJ2
    _ = ENNReal.ofReal L * ENNReal.ofReal I := ENNReal.ofReal_mul hLpos.le
    _ = _ := by rw [hIlint]

private theorem lintegral_comp_smul {n : ℕ} (g : Rn n → ℝ≥0∞) (hg : Measurable g) {t : ℝ}
    (ht : 0 < t) : ∫⁻ y, g (t • y) = ENNReal.ofReal ((t ^ n)⁻¹) * ∫⁻ z, g z := by
  have hmap := Measure.map_addHaar_smul (volume : Measure (Rn n)) ht.ne'
  rw [finrank_euclideanSpace_fin] at hmap
  rw [← lintegral_map hg (measurable_const_smul t), hmap, lintegral_smul_measure,
    abs_of_pos (by positivity)]
  rfl

private theorem sq_norm_sub_inv_smul_le {n ℓ : ℕ} (hn : 1 ≤ n) {f : Rn n → Rn ℓ} {R r lam : ℝ}
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hrR : r < R) (hfC : ContDiffOn ℝ 1 f (ball 0 R))
    {y : Rn n} (hy0 : y ≠ 0) (hyr : ‖y‖ ≤ r) :
    ENNReal.ofReal (‖f y - lam⁻¹ • f (lam • y)‖ ^ 2) ≤
      ENNReal.ofReal (Real.log (1 / lam)) *
        ∫⁻ t in Ioo lam 1, ENNReal.ofReal (t ^ (n - 1) * r ^ (n + 2)) *
          (ball (0 : Rn n) R).indicator
            (fun z => ENNReal.ofReal (‖f z - fderiv ℝ f z z‖ ^ 2 / ‖z‖ ^ (n + 2))) (t • y) := by
  have hfc : ContinuousOn f (ball 0 R) := hfC.continuousOn
  have hDc : ContinuousOn (fderiv ℝ f) (ball 0 R) :=
    hfC.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hr : 0 < r := hypos.trans_le hyr
  have hmem : ∀ t : ℝ, 0 < t → t ≤ 1 → t • y ∈ ball (0 : Rn n) R := by
    intro t ht ht1
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact (mul_le_of_le_one_left (norm_nonneg y) ht1).trans_lt (hyr.trans_lt hrR)
  set φ : ℝ → Rn ℓ := fun t => t⁻¹ • f (t • y) with hφ
  set φ' : ℝ → Rn ℓ := fun t => t⁻¹ • (fderiv ℝ f (t • y)) y - (t ^ 2)⁻¹ • f (t • y) with hφ'
  have hderiv : ∀ t ∈ Icc lam 1, HasDerivAt φ (φ' t) t := by
    intro t ht
    have ht0 : 0 < t := hlam.trans_le ht.1
    have hfd : HasFDerivAt f (fderiv ℝ f (t • y)) (t • y) :=
      ((hfC.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds (hmem t ht0 ht.2))).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => s • y) y t := by
      simpa using (hasDerivAt_id t).smul_const y
    have hcomp : HasDerivAt (fun s => f (s • y)) (fderiv ℝ f (t • y) y) t :=
      hfd.comp_hasDerivAt t hline
    have hinv : HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht0.ne'
    have h := hinv.smul hcomp
    convert h using 1
    simp only [hφ', neg_smul, sub_eq_add_neg]
  have hcont' : ContinuousOn φ' (Icc lam 1) := by
    have hpos : ∀ t ∈ Icc lam 1, t ≠ 0 := fun t ht => (hlam.trans_le ht.1).ne'
    have hin : MapsTo (fun t : ℝ => t • y) (Icc lam 1) (ball (0 : Rn n) R) :=
      fun t ht => hmem t (hlam.trans_le ht.1) ht.2
    have hlin : ContinuousOn (fun t : ℝ => t • y) (Icc lam 1) :=
      (continuous_id.smul continuous_const).continuousOn
    have hf' : ContinuousOn (fun t : ℝ => f (t • y)) (Icc lam 1) := hfc.comp hlin hin
    have hD' : ContinuousOn (fun t : ℝ => (fderiv ℝ f (t • y)) y) (Icc lam 1) :=
      (hDc.comp hlin hin).clm_apply continuousOn_const
    apply ContinuousOn.sub
    · exact (continuousOn_inv₀.mono fun t ht => hpos t ht).smul hD'
    · exact ((continuousOn_inv₀.comp (continuous_pow 2).continuousOn
        (fun t ht => pow_ne_zero 2 (hpos t ht))).smul hf')
  have hCS := sq_norm_sub_le_log_mul_lintegral φ φ' hlam hlam1 hderiv hcont'
  have hend : φ 1 - φ lam = f y - lam⁻¹ • f (lam • y) := by simp [hφ]
  rw [hend] at hCS
  have hid : ∀ t ∈ Ioo lam 1, ENNReal.ofReal (t * ‖φ' t‖ ^ 2) ≤
      ENNReal.ofReal (t ^ (n - 1) * r ^ (n + 2)) *
        (ball (0 : Rn n) R).indicator
          (fun z => ENNReal.ofReal (‖f z - fderiv ℝ f z z‖ ^ 2 / ‖z‖ ^ (n + 2))) (t • y) := by
    intro t ht
    have ht0 : 0 < t := hlam.trans ht.1
    have hnorm : ‖t • y‖ = t * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    rw [indicator_of_mem (hmem t ht0 ht.2.le), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simp only [hnorm]
    set L := fderiv ℝ f (t • y)
    have hL : L (t • y) = t • L y := L.map_smul t y
    have hφt : φ' t = (t ^ 2)⁻¹ • (L (t • y) - f (t • y)) := by
      simp only [hφ', hL, smul_sub, smul_smul]
      congr 1
      congr 1
      field_simp
    rw [hφt, norm_smul, norm_inv, norm_pow, Real.norm_eq_abs, abs_of_pos ht0, norm_sub_rev]
    set E := ‖f (t • y) - L (t • y)‖ with hE
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have h1 : (t * ‖y‖) ^ (k + 1 + 2) ≤ (t * r) ^ (k + 1 + 2) :=
      pow_le_pow_left₀ (by positivity) (by gcongr) _
    have h2 : 0 < (t * ‖y‖) ^ (k + 1 + 2) := by positivity
    calc t * ((t ^ 2)⁻¹ * E) ^ 2 =
          E ^ 2 * (t ^ k * r ^ (k + 1 + 2)) / (t * r) ^ (k + 1 + 2) := by
          field_simp
          ring
      _ ≤ E ^ 2 * (t ^ k * r ^ (k + 1 + 2)) / (t * ‖y‖) ^ (k + 1 + 2) :=
          div_le_div_of_nonneg_left (by positivity) h2 h1
      _ = t ^ k * r ^ (k + 1 + 2) * (E ^ 2 / (t * ‖y‖) ^ (k + 1 + 2)) := by ring
  calc ENNReal.ofReal (‖f y - lam⁻¹ • f (lam • y)‖ ^ 2)
      ≤ ENNReal.ofReal (Real.log (1 / lam)) *
          ∫⁻ t in Ioo lam 1, ENNReal.ofReal (t * ‖φ' t‖ ^ 2) := by
        simpa using hCS
    _ ≤ _ := by
        gcongr _ * ?_
        exact setLIntegral_mono' measurableSet_Ioo hid

private theorem measurable_indicator_conical {n ℓ : ℕ} {f : Rn n → Rn ℓ} {R : ℝ}
    (hfC : ContDiffOn ℝ 1 f (ball 0 R)) :
    Measurable ((ball (0 : Rn n) R).indicator
      (fun z => ENNReal.ofReal (‖f z - fderiv ℝ f z z‖ ^ 2 / ‖z‖ ^ (n + 2)))) := by
  classical
  set G : Rn n → ℝ := fun y => ‖f y - fderiv ℝ f y y‖ ^ 2 / ‖y‖ ^ (n + 2) with hG
  have hfc : ContinuousOn f (ball 0 R) := hfC.continuousOn
  have hDc : ContinuousOn (fderiv ℝ f) (ball 0 R) :=
    hfC.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hGc : ContinuousOn (fun y => ENNReal.ofReal (G y)) (ball (0 : Rn n) R \ {0}) := by
    apply ENNReal.continuous_ofReal.comp_continuousOn
    apply ContinuousOn.div
    · exact ((hfc.mono sdiff_subset).sub ((hDc.mono sdiff_subset).clm_apply
        continuousOn_id)).norm.pow 2
    · exact (continuous_norm.pow _).continuousOn
    · intro y hy; exact pow_ne_zero _ (norm_ne_zero_iff.mpr hy.2)
  have hG0 : G 0 = 0 := by simp [hG]
  have : (ball (0 : Rn n) R).indicator (fun y => ENNReal.ofReal (G y)) =
      (ball (0 : Rn n) R \ {0}).piecewise (fun y => ENNReal.ofReal (G y)) 0 := by
    ext y
    by_cases hy : y ∈ ball (0 : Rn n) R
    · by_cases hy0 : y = 0
      · subst hy0; simp [hy, hG0]
      · simp [hy, hy0, Set.piecewise]
    · simp [hy, Set.piecewise]
  rw [this]
  exact hGc.measurable_piecewise continuousOn_const
    (measurableSet_ball.diff (measurableSet_singleton 0))

private theorem lintegral_sq_norm_sub_inv_smul_le {n ℓ : ℕ} (hn : 1 ≤ n) {f : Rn n → Rn ℓ}
    {R r lam : ℝ} {Q : Set (Rn n)} (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hr : 0 < r)
    (hrR : r < R) (hfC : ContDiffOn ℝ 1 f (ball 0 R)) (hQ : MeasurableSet Q)
    (hQy : ∀ y ∈ Q, y ≠ 0 ∧ ‖y‖ ≤ r) :
    ∫⁻ y in Q, ENNReal.ofReal (‖f y - lam⁻¹ • f (lam • y)‖ ^ 2) ≤
      ENNReal.ofReal (Real.log (1 / lam)) * (ENNReal.ofReal (Real.log (1 / lam)) *
        (ENNReal.ofReal (r ^ (n + 2)) *
          ∫⁻ z in ball (0 : Rn n) R,
            ENNReal.ofReal (‖f z - fderiv ℝ f z z‖ ^ 2 / ‖z‖ ^ (n + 2)))) := by
  set g : Rn n → ℝ≥0∞ := (ball (0 : Rn n) R).indicator
    (fun z => ENNReal.ofReal (‖f z - fderiv ℝ f z z‖ ^ 2 / ‖z‖ ^ (n + 2))) with hg
  have hgm : Measurable g := measurable_indicator_conical hfC
  have hray : ∀ y ∈ Q, ENNReal.ofReal (‖f y - lam⁻¹ • f (lam • y)‖ ^ 2) ≤
      ENNReal.ofReal (Real.log (1 / lam)) *
        ∫⁻ t in Ioo lam 1, ENNReal.ofReal (t ^ (n - 1) * r ^ (n + 2)) * g (t • y) :=
    fun y hy => sq_norm_sub_inv_smul_le hn hlam hlam1 hrR hfC (hQy y hy).1 (hQy y hy).2
  have hFm : Measurable (Function.uncurry fun (y : Rn n) (t : ℝ) =>
      ENNReal.ofReal (t ^ (n - 1) * r ^ (n + 2)) * g (t • y)) := by
    have : Measurable fun p : Rn n × ℝ => p.2 • p.1 := by fun_prop
    exact (ENNReal.measurable_ofReal.comp (by fun_prop)).mul (hgm.comp this)
  have hlogI : ∫⁻ t in Ioo lam 1, ENNReal.ofReal t⁻¹ = ENNReal.ofReal (Real.log (1 / lam)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlam1,
        integral_inv_of_pos hlam one_pos]
    · exact ((continuousOn_inv₀.mono fun t ht => (hlam.trans_le ht.1).ne').integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact inv_nonneg.mpr (hlam.trans ht.1).le
  calc ∫⁻ y in Q, ENNReal.ofReal (‖f y - lam⁻¹ • f (lam • y)‖ ^ 2)
      ≤ ∫⁻ y in Q, ENNReal.ofReal (Real.log (1 / lam)) *
          ∫⁻ t in Ioo lam 1, ENNReal.ofReal (t ^ (n - 1) * r ^ (n + 2)) * g (t • y) :=
        setLIntegral_mono' hQ hray
    _ = ENNReal.ofReal (Real.log (1 / lam)) * ∫⁻ y in Q,
          ∫⁻ t in Ioo lam 1, ENNReal.ofReal (t ^ (n - 1) * r ^ (n + 2)) * g (t • y) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.log (1 / lam)) * ∫⁻ t in Ioo lam 1,
          ∫⁻ y in Q, ENNReal.ofReal (t ^ (n - 1) * r ^ (n + 2)) * g (t • y) := by
        rw [lintegral_lintegral_swap hFm.aemeasurable]
    _ ≤ ENNReal.ofReal (Real.log (1 / lam)) * ∫⁻ t in Ioo lam 1,
          ENNReal.ofReal t⁻¹ * (ENNReal.ofReal (r ^ (n + 2)) * ∫⁻ z, g z) := by
        gcongr _ * ?_
        apply setLIntegral_mono' measurableSet_Ioo
        intro t ht
        have ht0 : 0 < t := hlam.trans ht.1
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc ENNReal.ofReal (t ^ (n - 1) * r ^ (n + 2)) * ∫⁻ y in Q, g (t • y)
            ≤ ENNReal.ofReal (t ^ (n - 1) * r ^ (n + 2)) * ∫⁻ y, g (t • y) := by
              gcongr; exact Measure.restrict_le_self
          _ = ENNReal.ofReal (t ^ (n - 1) * r ^ (n + 2)) *
                (ENNReal.ofReal ((t ^ n)⁻¹) * ∫⁻ z, g z) := by
              rw [lintegral_comp_smul g hgm ht0]
          _ = ENNReal.ofReal t⁻¹ * (ENNReal.ofReal (r ^ (n + 2)) * ∫⁻ z, g z) := by
              rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 2
              obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
              simp only [Nat.add_sub_cancel]
              field_simp
              ring
    _ = ENNReal.ofReal (Real.log (1 / lam)) * (ENNReal.ofReal (Real.log (1 / lam)) *
          (ENNReal.ofReal (r ^ (n + 2)) * ∫⁻ z, g z)) := by
        rw [lintegral_mul_const _ (by fun_prop), hlogI]
    _ = _ := by rw [hg, lintegral_indicator measurableSet_ball]

private theorem norm_le_of_sqrt_hs_fderiv_le {n ℓ : ℕ} {α M R : ℝ} {f : Rn n → Rn ℓ}
    (hα : 0 < α) (hM : 0 ≤ M) (hR : 0 < R) (hf0 : f 0 = 0) (hfC : ContDiffOn ℝ 1 f (ball 0 R))
    (hDf : ∀ x ∈ ball (0 : Rn n) R,
      Real.sqrt ((fderiv ℝ f x).hilbertSchmidtInner (fderiv ℝ f x)) ≤ M * (‖x‖ / R) ^ α) :
    ∀ x ∈ ball (0 : Rn n) R, ‖f x‖ ≤ M * (‖x‖ / R) ^ α * ‖x‖ := by
  intro x hx
  have hxR : ‖x‖ < R := by simpa using hx
  have hK : closedBall (0 : Rn n) ‖x‖ ⊆ ball (0 : Rn n) R := closedBall_subset_ball hxR
  have hdiff : ∀ y ∈ closedBall (0 : Rn n) ‖x‖, DifferentiableAt ℝ f y := by
    intro y hy
    exact (hfC.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds (hK hy))
  have hbound : ∀ y ∈ closedBall (0 : Rn n) ‖x‖, ‖fderiv ℝ f y‖ ≤ M * (‖x‖ / R) ^ α := by
    intro y hy
    have hy' : ‖y‖ ≤ ‖x‖ := by simpa using hy
    calc ‖fderiv ℝ f y‖
        ≤ Real.sqrt ((fderiv ℝ f y).hilbertSchmidtInner (fderiv ℝ f y)) :=
          Real.le_sqrt_of_sq_le (sq_norm_le_hilbertSchmidtInner_self _)
      _ ≤ M * (‖y‖ / R) ^ α := hDf y (hK hy)
      _ ≤ M * (‖x‖ / R) ^ α := by gcongr
  have hxK : x ∈ closedBall (0 : Rn n) ‖x‖ := mem_closedBall_zero_iff.mpr le_rfl
  have h := (convex_closedBall (0 : Rn n) ‖x‖).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (mem_closedBall_self (norm_nonneg x)) hxK
  simpa [hf0] using h

private theorem rpow_mul_log_sq_le {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (δ * Real.log (1 / δ) ^ 2) ^ (1 / ((n : ℝ) + 2)) ≤ 64 * δ ^ (1 / (2 * (n : ℝ) + 2)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ hδ1)
  have hq : 0 < δ ^ (-(1 / 8) : ℝ) := Real.rpow_pos_of_pos hδ _
  have hL8 : Real.log (1 / δ) ≤ 8 * δ ^ (-(1 / 8) : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hq
    rw [Real.log_rpow hδ, one_div, Real.log_inv] at *
    linarith
  have hsq : Real.log (1 / δ) ^ 2 ≤ 64 * δ ^ (-(1 / 4) : ℝ) := by
    have e : δ ^ (-(1 / 4) : ℝ) = (δ ^ (-(1 / 8) : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; norm_num
    rw [e]
    calc Real.log (1 / δ) ^ 2 ≤ (8 * δ ^ (-(1 / 8) : ℝ)) ^ 2 := pow_le_pow_left₀ hL0 hL8 2
      _ = 64 * (δ ^ (-(1 / 8) : ℝ)) ^ 2 := by ring
  have hprod : δ * Real.log (1 / δ) ^ 2 ≤ 64 * δ ^ (3 / 4 : ℝ) := by
    have e : δ ^ (3 / 4 : ℝ) = δ * δ ^ (-(1 / 4) : ℝ) := by
      rw [← Real.rpow_one_add' hδ.le (by norm_num)]; norm_num
    rw [e]
    calc δ * Real.log (1 / δ) ^ 2 ≤ δ * (64 * δ ^ (-(1 / 4) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq hδ.le
      _ = 64 * (δ * δ ^ (-(1 / 4) : ℝ)) := by ring
  have hp : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  calc (δ * Real.log (1 / δ) ^ 2) ^ (1 / ((n : ℝ) + 2))
      ≤ (64 * δ ^ (3 / 4 : ℝ)) ^ (1 / ((n : ℝ) + 2)) :=
        Real.rpow_le_rpow (by positivity) hprod hp.le
    _ = 64 ^ (1 / ((n : ℝ) + 2)) * δ ^ ((3 / 4 : ℝ) * (1 / ((n : ℝ) + 2))) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hδ.le]
    _ ≤ 64 * δ ^ (1 / (2 * (n : ℝ) + 2)) := by
        have h64 : (64 : ℝ) ^ (1 / ((n : ℝ) + 2)) ≤ 64 := by
          calc (64 : ℝ) ^ (1 / ((n : ℝ) + 2)) ≤ 64 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  (by rw [div_le_one (by positivity)]; linarith)
            _ = 64 := Real.rpow_one 64
        have hexp : 1 / (2 * (n : ℝ) + 2) ≤ (3 / 4 : ℝ) * (1 / ((n : ℝ) + 2)) := by
          rw [div_le_iff₀ (by positivity)]
          field_simp
          linarith
        have hd : δ ^ ((3 / 4 : ℝ) * (1 / ((n : ℝ) + 2))) ≤ δ ^ (1 / (2 * (n : ℝ) + 2)) :=
          Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hexp
        exact mul_le_mul h64 hd (by positivity) (by norm_num)

private theorem le_of_sq_mul_pow_le_log_sq {n : ℕ} (hn : 1 ≤ n) {m r V α A δ L : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hV : 0 < V) (hα : 0 < α) (hA : 0 ≤ A) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hL0 : 0 ≤ L) (hLle : L ≤ (1 / α) * Real.log (1 / δ))
    (hreal : m ^ 2 / 4 * ((m / 8) ^ n * V) ≤ L * (L * (r ^ (n + 2) * (A * δ)))) :
    m ≤ 64 * (4 * 8 ^ n * A / (V * α ^ 2)) ^ (1 / ((n : ℝ) + 2)) *
      δ ^ (1 / (2 * (n : ℝ) + 2)) * r := by
  have hL2 : L * L ≤ ((1 / α) * Real.log (1 / δ)) * ((1 / α) * Real.log (1 / δ)) :=
    mul_le_mul hLle hLle hL0 (le_trans hL0 hLle)
  have hc : 0 < V / (4 * 8 ^ n) := by positivity
  have h3 : m ^ (n + 2) * (V / (4 * 8 ^ n)) ≤
      ((1 / α) * Real.log (1 / δ)) * ((1 / α) * Real.log (1 / δ)) *
        (r ^ (n + 2) * (A * δ)) := by
    have e1 : m ^ 2 / 4 * ((m / 8) ^ n * V) = m ^ (n + 2) * (V / (4 * 8 ^ n)) := by
      rw [div_pow, pow_add]; ring
    rw [← e1]
    calc m ^ 2 / 4 * ((m / 8) ^ n * V) ≤ L * (L * (r ^ (n + 2) * (A * δ))) := hreal
      _ = (L * L) * (r ^ (n + 2) * (A * δ)) := by ring
      _ ≤ _ := by gcongr
  have hB0 : 0 ≤ 4 * 8 ^ n * A / (V * α ^ 2) := by positivity
  have hX0 : 0 ≤ δ * Real.log (1 / δ) ^ 2 := by positivity
  have hmpow : m ^ (n + 2) ≤
      (4 * 8 ^ n * A / (V * α ^ 2)) * (δ * Real.log (1 / δ) ^ 2) * r ^ (n + 2) := by
    have h4 := (le_div_iff₀ hc).mpr h3
    calc m ^ (n + 2) ≤ _ := h4
      _ = _ := by field_simp
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hroot : ∀ z : ℝ, 0 ≤ z → z = (z ^ (n + 2)) ^ (1 / ((n : ℝ) + 2)) := by
    intro z hz
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz]
    push_cast
    rw [mul_one_div_cancel hn2.ne', Real.rpow_one]
  have hmle : m ≤ (4 * 8 ^ n * A / (V * α ^ 2)) ^ (1 / ((n : ℝ) + 2)) *
      (δ * Real.log (1 / δ) ^ 2) ^ (1 / ((n : ℝ) + 2)) * r := by
    rw [hroot m hm.le, hroot r hr.le, ← Real.mul_rpow hB0 hX0,
      ← Real.mul_rpow (mul_nonneg hB0 hX0) (pow_nonneg hr.le _)]
    exact Real.rpow_le_rpow (pow_nonneg hm.le _) hmpow (one_div_pos.mpr hn2).le
  calc m ≤ _ := hmle
    _ ≤ (4 * 8 ^ n * A / (V * α ^ 2)) ^ (1 / ((n : ℝ) + 2)) *
          (64 * δ ^ (1 / (2 * (n : ℝ) + 2))) * r := by
        gcongr; exact rpow_mul_log_sq_le hn hδ hδ1
    _ = _ := by ring

private theorem mem_ball_shrink_props {n : ℕ} (x : Rn n) {τ : ℝ} (hτ : 0 < τ)
    (hτr : τ ≤ ‖x‖ / 2) :
    ∀ y ∈ ball ((1 - τ / (2 * ‖x‖)) • x) (τ / 2), y ≠ 0 ∧ ‖y‖ ≤ ‖x‖ ∧ ‖y - x‖ < τ := by
  intro y hy
  have hr0 : 0 < ‖x‖ := by linarith only [hτ, hτr]
  have hcoef : 0 ≤ 1 - τ / (2 * ‖x‖) := by
    rw [sub_nonneg, div_le_one (mul_pos two_pos hr0)]; linarith only [hτr, hr0]
  have hcn : ‖(1 - τ / (2 * ‖x‖)) • x‖ = ‖x‖ - τ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef]; field_simp
  have hcx : ‖(1 - τ / (2 * ‖x‖)) • x - x‖ = τ / 2 := by
    have hdiff : (1 - τ / (2 * ‖x‖)) • x - x = (-(τ / (2 * ‖x‖))) • x := by
      rw [sub_smul, one_smul, neg_smul]; abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]; field_simp
  rw [mem_ball, dist_eq_norm] at hy
  set c := (1 - τ / (2 * ‖x‖)) • x with hc
  have h1 : ‖y‖ ≤ ‖c‖ + ‖y - c‖ := by
    calc ‖y‖ = ‖c + (y - c)‖ := by rw [add_sub_cancel]
      _ ≤ ‖c‖ + ‖y - c‖ := norm_add_le _ _
  have h2 : ‖c‖ ≤ ‖y‖ + ‖y - c‖ := by
    calc ‖c‖ = ‖y - (y - c)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖y‖ + ‖y - c‖ := norm_sub_le _ _
  have h3 : ‖y - x‖ ≤ ‖y - c‖ + ‖c - x‖ := by
    calc ‖y - x‖ = ‖(y - c) + (c - x)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖y - c‖ + ‖c - x‖ := norm_add_le _ _
  have hypos : 0 < ‖y‖ := by linarith only [h2, hcn, hy, hτr, hτ]
  exact ⟨norm_pos_iff.mp hypos, by linarith only [h1, hcn, hy], by linarith only [h3, hy, hcx]⟩

private theorem norm_sub_inv_smul_sub_le {n ℓ : ℕ} {f : Rn n → Rn ℓ} {R lam : ℝ}
    (hfL : LipschitzOnWith 1 f (ball 0 R)) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {y y' : Rn n} (hy : y ∈ ball (0 : Rn n) R) (hy' : y' ∈ ball (0 : Rn n) R) :
    ‖(f y - lam⁻¹ • f (lam • y)) - (f y' - lam⁻¹ • f (lam • y'))‖ ≤ 2 * ‖y - y'‖ := by
  have hlamball : ∀ z ∈ ball (0 : Rn n) R, lam • z ∈ ball (0 : Rn n) R := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam0]
    exact (mul_le_of_le_one_left (norm_nonneg z) hlam1).trans_lt hz
  have e1 : ‖f y - f y'‖ ≤ ‖y - y'‖ := by
    have := hfL.dist_le_mul y hy y' hy'
    simpa [dist_eq_norm] using this
  have e2 : ‖f (lam • y) - f (lam • y')‖ ≤ lam * ‖y - y'‖ := by
    have := hfL.dist_le_mul _ (hlamball y hy) _ (hlamball y' hy')
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos hlam0] at this
    simpa using this
  have hsplit : (f y - lam⁻¹ • f (lam • y)) - (f y' - lam⁻¹ • f (lam • y')) =
      (f y - f y') - lam⁻¹ • (f (lam • y) - f (lam • y')) := by
    rw [smul_sub]; abel
  rw [hsplit]
  calc ‖(f y - f y') - lam⁻¹ • (f (lam • y) - f (lam • y'))‖
      ≤ ‖f y - f y'‖ + ‖lam⁻¹ • (f (lam • y) - f (lam • y'))‖ := norm_sub_le _ _
    _ = ‖f y - f y'‖ + lam⁻¹ * ‖f (lam • y) - f (lam • y')‖ := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hlam0]
    _ ≤ ‖y - y'‖ + lam⁻¹ * (lam * ‖y - y'‖) := by gcongr
    _ = 2 * ‖y - y'‖ := by field_simp; ring

private theorem norm_sub_inv_smul_le_of_lintegral {n ℓ : ℕ} (hn : 1 ≤ n) {α A : ℝ}
    (hα : 0 < α) (hA : 0 ≤ A) {f : Rn n → Rn ℓ} {R δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hfC : ContDiffOn ℝ 1 f (ball 0 R)) (hfL : LipschitzOnWith 1 f (ball 0 R))
    (hI : ∫⁻ x in ball (0 : Rn n) R,
      ENNReal.ofReal (‖f x - fderiv ℝ f x x‖ ^ 2 / ‖x‖ ^ (n + 2)) ≤ ENNReal.ofReal (A * δ))
    {x : Rn n} (hx : x ∈ ball (0 : Rn n) R) (hr0 : 0 < ‖x‖) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (hLle : Real.log (1 / lam) ≤ (1 / α) * Real.log (1 / δ))
    (hW1 : ‖lam⁻¹ • f (lam • x)‖ ≤ ‖x‖) (hlin : ‖f x‖ ≤ ‖x‖) :
    ‖f x - lam⁻¹ • f (lam • x)‖ ≤
      64 * (4 * 8 ^ n * A / ((volume (ball (0 : Rn n) 1)).toReal * α ^ 2)) ^
        (1 / ((n : ℝ) + 2)) * δ ^ (1 / (2 * (n : ℝ) + 2)) * ‖x‖ := by
  have hnt : Nontrivial (Rn n) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]; omega
  set V : ℝ := (volume (ball (0 : Rn n) 1)).toReal with hV
  have hVtop : volume (ball (0 : Rn n) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hVpos : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume (0 : Rn n) one_pos).ne' hVtop
  have hrR : ‖x‖ < R := mem_ball_zero_iff.mp hx
  set m : ℝ := ‖f x - lam⁻¹ • f (lam • x)‖ with hm
  rcases (norm_nonneg (f x - lam⁻¹ • f (lam • x))).eq_or_lt with hmz | hmpos
  · rw [hm, ← hmz]
    positivity
  rw [← hm] at hmpos
  have hm2 : m ≤ 2 * ‖x‖ := by
    calc m ≤ ‖f x‖ + ‖lam⁻¹ • f (lam • x)‖ := norm_sub_le _ _
      _ ≤ ‖x‖ + ‖x‖ := add_le_add hlin hW1
      _ = 2 * ‖x‖ := by ring
  set Q : Set (Rn n) := ball ((1 - m / 4 / (2 * ‖x‖)) • x) (m / 4 / 2) with hQ
  have hQy := mem_ball_shrink_props x (div_pos hmpos (by norm_num : (0 : ℝ) < 4))
    (by linarith only [hm2])
  have hQR : ∀ y ∈ Q, y ∈ ball (0 : Rn n) R := by
    intro y hy
    rw [mem_ball_zero_iff]
    exact (hQy y hy).2.1.trans_lt hrR
  have hlow : ∀ y ∈ Q, ENNReal.ofReal (m ^ 2 / 4) ≤
      ENNReal.ofReal (‖f y - lam⁻¹ • f (lam • y)‖ ^ 2) := by
    intro y hy
    have hL := norm_sub_inv_smul_sub_le hfL hlam0 hlam1 hx (hQR y hy)
    have hrev := norm_sub_norm_le (f x - lam⁻¹ • f (lam • x)) (f y - lam⁻¹ • f (lam • y))
    have hyx : ‖x - y‖ < m / 4 := by rw [norm_sub_rev]; exact (hQy y hy).2.2
    have h1 : m / 2 ≤ ‖f y - lam⁻¹ • f (lam • y)‖ := by rw [hm]; linarith
    apply ENNReal.ofReal_le_ofReal
    calc m ^ 2 / 4 = (m / 2) ^ 2 := by ring
      _ ≤ ‖f y - lam⁻¹ • f (lam • y)‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have hvolQ : volume Q = ENNReal.ofReal ((m / 8) ^ n) * volume (ball (0 : Rn n) 1) := by
    rw [hQ, Measure.addHaar_ball volume _ (div_nonneg (div_nonneg hmpos.le (by norm_num))
        (by norm_num) : (0 : ℝ) ≤ m / 4 / 2), finrank_euclideanSpace_fin]
    congr 2; ring
  have hup := lintegral_sq_norm_sub_inv_smul_le hn hlam0 hlam1 hr0 hrR hfC measurableSet_ball
    (fun y hy => ⟨(hQy y hy).1, (hQy y hy).2.1⟩)
  have hL0 : 0 ≤ Real.log (1 / lam) := Real.log_nonneg (one_le_one_div hlam0 hlam1)
  have hchain : ENNReal.ofReal (m ^ 2 / 4 * ((m / 8) ^ n * V)) ≤
      ENNReal.ofReal (Real.log (1 / lam) * (Real.log (1 / lam) *
        (‖x‖ ^ (n + 2) * (A * δ)))) := by
    calc ENNReal.ofReal (m ^ 2 / 4 * ((m / 8) ^ n * V))
        = ENNReal.ofReal (m ^ 2 / 4) * volume Q := by
          rw [hvolQ, ENNReal.ofReal_mul (div_nonneg (sq_nonneg m) (by norm_num)),
            ENNReal.ofReal_mul (pow_nonneg (div_nonneg hmpos.le (by norm_num)) n), hV,
            ENNReal.ofReal_toReal hVtop]
      _ = ∫⁻ y in Q, ENNReal.ofReal (m ^ 2 / 4) := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in Q, ENNReal.ofReal (‖f y - lam⁻¹ • f (lam • y)‖ ^ 2) :=
          setLIntegral_mono' measurableSet_ball hlow
      _ ≤ _ := hup
      _ ≤ ENNReal.ofReal (Real.log (1 / lam)) * (ENNReal.ofReal (Real.log (1 / lam)) *
            (ENNReal.ofReal (‖x‖ ^ (n + 2)) * ENNReal.ofReal (A * δ))) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (pow_nonneg (norm_nonneg x) _), ← ENNReal.ofReal_mul hL0,
            ← ENNReal.ofReal_mul hL0]
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL0 (mul_nonneg hL0
    (mul_nonneg (pow_nonneg (norm_nonneg x) _) (mul_nonneg hA hδ.le))))).mp hchain
  have := le_of_sq_mul_pow_le_log_sq hn hmpos hr0 hVpos hα hA hδ hδ1 hL0 hLle hreal
  linarith

theorem norm_le_of_radial_derivative_energy {n ℓ : ℕ} (hn : 1 ≤ n) {α M A : ℝ}
    (hα : 0 < α) (hM : 0 ≤ M) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (R δ : ℝ),
      0 < R → 0 < δ → δ ≤ 1 → f 0 = 0 → ContDiffOn ℝ 1 f (ball 0 R) →
      LipschitzOnWith 1 f (ball 0 R) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R,
        Real.sqrt ((fderiv ℝ f x).hilbertSchmidtInner (fderiv ℝ f x)) ≤ M * (‖x‖ / R) ^ α) →
      ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ENNReal.ofReal (‖f x - fderiv ℝ f x x‖ ^ 2 / ‖x‖ ^ (n + 2)) ≤
        ENNReal.ofReal (A * δ) →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ‖f x‖ ≤ C * δ ^ (1 / (2 * (n : ℝ) + 2)) * ‖x‖ := by
  set K : ℝ := (4 * 8 ^ n * A / ((volume (ball (0 : Rn n) 1)).toReal * α ^ 2)) ^
    (1 / ((n : ℝ) + 2)) with hK
  have hK0 : 0 ≤ K := Real.rpow_nonneg (by positivity) _
  refine ⟨M + 64 * K, add_nonneg hM (mul_nonneg (by norm_num) hK0), ?_⟩
  intro f R δ hR hδ hδ1 hf0 hfC hfL hDf hI x hx
  set e : ℝ := 1 / (2 * (n : ℝ) + 2) with he
  have hδe : δ ≤ δ ^ e := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc δ = δ ^ (1 : ℝ) := (Real.rpow_one δ).symm
      _ ≤ δ ^ e := Real.rpow_le_rpow_of_exponent_ge hδ hδ1
          (div_le_one_of_le₀ (by linarith only [hn0]) (by linarith only [hn0]))
  have hδe0 : 0 ≤ δ ^ e := Real.rpow_nonneg hδ.le _
  have hsmall := norm_le_of_sqrt_hs_fderiv_le hα hM hR hf0 hfC hDf
  have hlin : ∀ y ∈ ball (0 : Rn n) R, ‖f y‖ ≤ ‖y‖ := by
    intro y hy
    have := hfL.dist_le_mul y hy 0 (mem_ball_self hR)
    simpa [hf0, dist_eq_norm] using this
  by_cases hx0 : x = 0
  · subst hx0; simp [hf0]
  have hr0 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hrR : ‖x‖ < R := mem_ball_zero_iff.mp hx
  set r₁ : ℝ := δ ^ (1 / α) * R with hr₁
  have hr₁0 : 0 < r₁ := mul_pos (Real.rpow_pos_of_pos hδ _) hR
  have hr₁R' : (r₁ / R) ^ α = δ := by
    rw [hr₁, mul_div_assoc, div_self hR.ne', mul_one, ← Real.rpow_mul hδ.le, one_div,
      inv_mul_cancel₀ hα.ne', Real.rpow_one]
  by_cases hcase : ‖x‖ ≤ r₁
  · have h2 : (‖x‖ / R) ^ α ≤ δ := by
      rw [← hr₁R']
      exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hcase hR.le) hα.le
    calc ‖f x‖ ≤ M * (‖x‖ / R) ^ α * ‖x‖ := hsmall x hx
      _ ≤ M * δ ^ e * ‖x‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h2.trans hδe) hM)
            (norm_nonneg x)
      _ ≤ (M + 64 * K) * δ ^ e * ‖x‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (mul_nonneg (by norm_num) hK0)) hδe0) (norm_nonneg x)
  have hcase' : r₁ < ‖x‖ := not_le.mp hcase
  set lam : ℝ := r₁ / ‖x‖ with hlam
  have hlam0 : 0 < lam := div_pos hr₁0 hr0
  have hlam1 : lam ≤ 1 := by rw [hlam, div_le_one hr0]; exact hcase'.le
  have hlamn : ‖lam • x‖ = r₁ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam0, hlam, div_mul_cancel₀ _ hr0.ne']
  have hlamx : lam • x ∈ ball (0 : Rn n) R := by
    rw [mem_ball_zero_iff, hlamn]; exact hcase'.trans hrR
  have hW : ‖lam⁻¹ • f (lam • x)‖ ≤ M * δ * ‖x‖ := by
    have h := hsmall (lam • x) hlamx
    rw [hlamn, hr₁R'] at h
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hlam0]
    calc lam⁻¹ * ‖f (lam • x)‖ ≤ lam⁻¹ * (M * δ * r₁) := by gcongr
      _ = M * δ * ‖x‖ := by rw [hlam]; field_simp
  have hW1 : ‖lam⁻¹ • f (lam • x)‖ ≤ ‖x‖ := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hlam0]
    calc lam⁻¹ * ‖f (lam • x)‖ ≤ lam⁻¹ * ‖lam • x‖ := by gcongr; exact hlin _ hlamx
      _ = ‖x‖ := by rw [hlamn, hlam]; field_simp
  have hLle : Real.log (1 / lam) ≤ (1 / α) * Real.log (1 / δ) := by
    have h1 : Real.log (1 / lam) ≤ Real.log (R / r₁) := by
      apply Real.log_le_log (one_div_pos.mpr hlam0)
      rw [hlam, one_div_div]
      exact div_le_div_of_nonneg_right hrR.le hr₁0.le
    have h2 : R / r₁ = (1 / δ) ^ (1 / α) := by
      rw [hr₁, Real.div_rpow zero_le_one hδ.le, Real.one_rpow]
      field_simp
    rw [h2, Real.log_rpow (one_div_pos.mpr hδ)] at h1
    exact h1
  have hmain := norm_sub_inv_smul_le_of_lintegral hn hα hA hδ hδ1 hfC hfL hI hx hr0 hlam0
    hlam1 hLle hW1 (hlin x hx)
  rw [← hK] at hmain
  have hfx : ‖f x‖ ≤ ‖f x - lam⁻¹ • f (lam • x)‖ + M * δ * ‖x‖ := by
    calc ‖f x‖ = ‖(f x - lam⁻¹ • f (lam • x)) + lam⁻¹ • f (lam • x)‖ := by rw [sub_add_cancel]
      _ ≤ ‖f x - lam⁻¹ • f (lam • x)‖ + ‖lam⁻¹ • f (lam • x)‖ := norm_add_le _ _
      _ ≤ ‖f x - lam⁻¹ • f (lam • x)‖ + M * δ * ‖x‖ := add_le_add le_rfl hW
  calc ‖f x‖ ≤ ‖f x - lam⁻¹ • f (lam • x)‖ + M * δ * ‖x‖ := hfx
    _ ≤ 64 * K * δ ^ e * ‖x‖ + M * δ ^ e * ‖x‖ :=
        add_le_add hmain (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδe hM)
          (norm_nonneg x))
    _ = (M + 64 * K) * δ ^ e * ‖x‖ := by ring

private theorem starProjection_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K₁ K₂ : Submodule ℝ E} [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection]
    (h : K₁ = K₂) : K₁.starProjection = K₂.starProjection := by
  subst h
  rfl

private theorem scaledLpNorm_le_ofReal_of_subset {n ℓ : ℕ} {U : Set (Amb n ℓ)} (V : Varifold n U)
    (H : Amb n ℓ → Amb n ℓ) {p δ ρ σ : ℝ} (hp : (n : ℝ) < p) {ξ : Amb n ℓ} (hσ : 0 < σ)
    (hσρ : σ ≤ ρ) (hsub : closedBall ξ σ ⊆ closedBall 0 ρ)
    (hK : V.scaledLpNorm H p 0 ρ ≤ ENNReal.ofReal δ) :
    V.scaledLpNorm H p ξ σ ≤ ENNReal.ofReal δ := by
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg n) hp
  have hρ : 0 < ρ := hσ.trans_le hσρ
  have h1 : (σ / ρ) ^ ((p - n) / p) ≤ 1 :=
    Real.rpow_le_one (div_pos hσ hρ).le ((div_le_one hρ).2 hσρ)
      (div_nonneg (by linarith) hp0.le)
  calc V.scaledLpNorm H p ξ σ
      ≤ ENNReal.ofReal ((σ / ρ) ^ ((p - n) / p)) * V.scaledLpNorm H p 0 ρ :=
        scaledLpNorm_le_of_subset V H hp0 hσ hσρ hsub
    _ ≤ 1 * ENNReal.ofReal δ := mul_le_mul' (ENNReal.ofReal_le_one.2 h1) hK
    _ = ENNReal.ofReal δ := one_mul _

private theorem tiltExcessStar_le_ofReal_max {n ℓ : ℕ} {U : Set (Amb n ℓ)} {V : Varifold n U}
    {H : Amb n ℓ → Amb n ℓ} {P : Amb n ℓ → Grassmannian n (Amb n ℓ)}
    (hP : AEMeasurable P V.weight) (hVP : V.toMeasure = V.weight.map (fun x => (x, P x)))
    {p δ δ₀ σ X : ℝ} {ξ : Amb n ℓ} (hσ : 0 < σ) (hσU : closedBall ξ σ ⊆ U) (hδ : 0 ≤ δ)
    (hδ₀ : 0 < δ₀) (T : Grassmannian n (Amb n ℓ)) (hX : tiltReal V P ξ σ T ≤ X)
    (hK : V.scaledLpNorm H p ξ σ ≤ ENNReal.ofReal δ) :
    V.tiltExcessStar H p δ₀ ξ σ T ≤ ENNReal.ofReal (max X (δ₀⁻¹ * δ ^ 2)) := by
  unfold Varifold.tiltExcessStar
  refine max_le ?_ ?_
  · rw [tiltExcess_eq_ofReal_tiltReal hP hVP hσ hσU T]
    exact ENNReal.ofReal_le_ofReal (hX.trans (le_max_left _ _))
  · refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hδ₀.le), ENNReal.ofReal_inv_of_pos hδ₀,
      ENNReal.ofReal_pow hδ]
    gcongr

private theorem weight_closedBall_toReal_le {n ℓ : ℕ} {U : Set (Amb n ℓ)} {V : Varifold n U}
    {C₀ δ₀ s : ℝ} {y : Amb n ℓ} (hs : 0 < s) (hCδ : C₀ * δ₀ ≤ 1)
    (hup : V.weight (closedBall y s) ≤
      ENNReal.ofReal ((1 + C₀ * δ₀) * (euclideanUnitBallVolume n * s ^ n))) :
    V.weight (closedBall y s) ≠ ∞ ∧
      (V.weight (closedBall y s)).toReal ≤ 2 * euclideanUnitBallVolume n * s ^ n := by
  have hω := (euclideanUnitBallVolume_pos n).le
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup,
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hup.trans (ENNReal.ofReal_le_ofReal ?_))⟩
  have : 0 ≤ euclideanUnitBallVolume n * s ^ n := by positivity
  nlinarith

private theorem tiltReal_zero_le_of_affine {n ℓ : ℕ} {p : ℝ} (hp : (n : ℝ) < p)
    {U : Set (Amb n ℓ)} {V : Varifold n U} {H : Amb n ℓ → Amb n ℓ}
    {P : Amb n ℓ → Grassmannian n (Amb n ℓ)} (hP : AEMeasurable P V.weight)
    (hVP : V.toMeasure = V.weight.map (fun x => (x, P x))) {δ δ₀ ρ CA t₀ : ℝ} (hδ : 0 ≤ δ)
    (hδt₀ : δ ≤ t₀) (hδ₀ : 0 < δ₀) (hδ₀4 : δ₀ ≤ 1 / 4) (hρ : 0 < ρ) (hCA : 0 < CA)
    (hKρ : V.scaledLpNorm H p 0 ρ ≤ ENNReal.ofReal δ) (T : Grassmannian n (Amb n ℓ))
    (htilt : ENNReal.ofReal (CA⁻¹ * Real.sqrt (((2 * δ₀ * ρ) ^ n)⁻¹ *
        ∫ z in closedBall (0 : Amb n ℓ) (2 * δ₀ * ρ / 2) ×ˢ
            (univ : Set (Grassmannian n (Amb n ℓ))),
          (z.2.starProjection - T.starProjection).hilbertSchmidtInner
            (z.2.starProjection - T.starProjection) ∂V.toMeasure)) ≤
      ENNReal.ofReal (2 * δ₀ * ρ)⁻¹ * V.heightSup 0 (2 * δ₀ * ρ) T +
        V.scaledLpNorm H p 0 (2 * δ₀ * ρ))
    (hht : ENNReal.ofReal (2 * δ₀ * ρ)⁻¹ * V.heightSup 0 (2 * δ₀ * ρ) T ≤
      ENNReal.ofReal (CA * t₀)) :
    tiltReal V P 0 (δ₀ * ρ) T ≤ 2 ^ n * (CA * (CA + 1) * t₀) ^ 2 := by
  have ht₀ : 0 ≤ t₀ := hδ.trans hδt₀
  have h2ρ : 2 * δ₀ * ρ ≤ ρ := by nlinarith
  have hK2 : V.scaledLpNorm H p 0 (2 * δ₀ * ρ) ≤ ENNReal.ofReal δ :=
    scaledLpNorm_le_ofReal_of_subset V H hp (by positivity) h2ρ
      (closedBall_subset_closedBall h2ρ) hKρ
  have h1 := htilt.trans (add_le_add hht hK2)
  have hJeq : ∫ z in closedBall (0 : Amb n ℓ) (δ₀ * ρ) ×ˢ
        (univ : Set (Grassmannian n (Amb n ℓ))),
      (z.2.starProjection - T.starProjection).hilbertSchmidtInner
        (z.2.starProjection - T.starProjection) ∂V.toMeasure =
      ∫ x in closedBall (0 : Amb n ℓ) (δ₀ * ρ),
        ((P x).starProjection - T.starProjection).hilbertSchmidtInner
          ((P x).starProjection - T.starProjection) ∂V.weight :=
    setIntegral_toMeasure_eq_of_eq_map (F := ℝ) hP hVP
      (fun z : Amb n ℓ × Grassmannian n (Amb n ℓ) =>
        ((z.2.starProjection - T.starProjection).hilbertSchmidtInner
          (z.2.starProjection - T.starProjection))) measurableSet_closedBall
  rw [← ENNReal.ofReal_add (by positivity) hδ, ENNReal.ofReal_le_ofReal_iff (by positivity),
    show 2 * δ₀ * ρ / 2 = δ₀ * ρ by ring, inv_mul_le_iff₀ hCA, hJeq] at h1
  have h2 : ((2 * δ₀ * ρ) ^ n)⁻¹ * ∫ x in closedBall (0 : Amb n ℓ) (δ₀ * ρ),
      ((P x).starProjection - T.starProjection).hilbertSchmidtInner
        ((P x).starProjection - T.starProjection) ∂V.weight ≤ (CA * (CA + 1) * t₀) ^ 2 := by
    refine (Real.sqrt_le_left (by positivity)).1 (h1.trans ?_)
    nlinarith [mul_le_mul_of_nonneg_left hδt₀ hCA.le]
  unfold tiltReal
  have hpow : ((δ₀ * ρ) ^ n)⁻¹ = 2 ^ n * ((2 * δ₀ * ρ) ^ n)⁻¹ := by
    rw [show 2 * δ₀ * ρ = 2 * (δ₀ * ρ) by ring, mul_pow (2 : ℝ) (δ₀ * ρ) n, mul_inv,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)), one_mul]
  rw [hpow, mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

private theorem tiltReal_le_of_tiltReal_zero {n ℓ : ℕ} {U : Set (Amb n ℓ)} {V : Varifold n U}
    {P : Amb n ℓ → Grassmannian n (Amb n ℓ)} (hP : AEMeasurable P V.weight)
    (hVP : V.toMeasure = V.weight.map (fun x => (x, P x))) {r X : ℝ} (hr : 0 < r)
    (hrU : closedBall (0 : Amb n ℓ) r ⊆ U) (T : Grassmannian n (Amb n ℓ))
    (h0 : tiltReal V P 0 r T ≤ X) {ξ : Amb n ℓ} (hξ : ‖ξ‖ ≤ r / 2) :
    tiltReal V P ξ (r / 2) T ≤ 2 ^ n * X := by
  have hsub : closedBall ξ (r / 2) ⊆ closedBall 0 r :=
    closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)
  have h := tiltReal_le_of_subset_scale hP hVP (by positivity) (by linarith) hsub hrU T
  rw [show r / (r / 2) = 2 by field_simp] at h
  exact h.trans (mul_le_mul_of_nonneg_left h0 (by positivity))

private theorem max_le_of_le_sq {A δ δ₀ t₀ : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hδδ₀ : δ ≤ δ₀)
    (hδ₀ : 0 < δ₀) (hδ₀t₀ : δ₀ ≤ t₀ ^ 2) :
    max (A * t₀ ^ 2) (δ₀⁻¹ * δ ^ 2) ≤ (A + 1) * t₀ ^ 2 := by
  have h1 : δ₀⁻¹ * δ ^ 2 ≤ δ₀ := by
    rw [inv_mul_le_iff₀ hδ₀, sq]
    exact mul_le_mul hδδ₀ hδδ₀ hδ hδ₀.le
  refine max_le ?_ ?_ <;> nlinarith [sq_nonneg t₀, mul_nonneg hA (sq_nonneg t₀)]

private theorem max_le_of_le_sq' {C δ δ₀ t : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hδt : δ ≤ t)
    (hδ₀ : 0 < δ₀) : max (C * t ^ 2) (δ₀⁻¹ * δ ^ 2) ≤ (C + δ₀⁻¹) * t ^ 2 := by
  have h1 : δ₀⁻¹ * δ ^ 2 ≤ δ₀⁻¹ * t ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ hδt 2) (inv_nonneg.2 hδ₀.le)
  have h2 : 0 ≤ δ₀⁻¹ * t ^ 2 := mul_nonneg (inv_nonneg.2 hδ₀.le) (sq_nonneg t)
  have h3 : 0 ≤ C * t ^ 2 := mul_nonneg hC (sq_nonneg t)
  refine max_le ?_ ?_ <;> nlinarith

private theorem exists_plane_family {n ℓ : ℕ} {U : Set (Amb n ℓ)} {V : Varifold n U}
    {H : Amb n ℓ → Amb n ℓ} {p δ₀ ρ CII CIII r₀ σ E : ℝ} (hσ : 0 < σ)
    (hσδ : σ ≤ δ₀ * ρ / 2) (hr₀ : r₀ ≤ δ₀ * ρ) (hCII : 0 ≤ CII) (hCIII : 0 ≤ CIII)
    (hE : 0 ≤ E) (T : Grassmannian n (Amb n ℓ))
    (hdec : ∀ ξ ∈ V.supportInDomain ∩ closedBall 0 (δ₀ * ρ), ∀ σ : ℝ, 0 < σ →
      σ ≤ δ₀ * ρ / 2 → ∀ S₀ : Grassmannian n (Amb n ℓ), ∃ S : Grassmannian n (Amb n ℓ),
        ENNReal.ofReal ((S.starProjection - S₀.starProjection).hilbertSchmidtInner
            (S.starProjection - S₀.starProjection)) ≤
          ENNReal.ofReal CII * V.tiltExcessStar H p δ₀ ξ σ S₀ ∧
        ∀ s : ℝ, 0 < s → s ≤ σ →
          V.tiltExcess ξ s S ≤
            ENNReal.ofReal (CIII * (s / σ) ^ (2 * (1 - (n : ℝ) / p))) *
              V.tiltExcessStar H p δ₀ ξ σ S₀)
    (hstar : ∀ ξ ∈ V.supportInDomain ∩ closedBall 0 r₀,
      V.tiltExcessStar H p δ₀ ξ σ T ≤ ENNReal.ofReal E) :
    ∃ S : Amb n ℓ → Grassmannian n (Amb n ℓ), ∀ ξ ∈ V.supportInDomain ∩ closedBall 0 r₀,
      ((S ξ).starProjection - T.starProjection).hilbertSchmidtInner
          ((S ξ).starProjection - T.starProjection) ≤ CII * E ∧
      ∀ s : ℝ, 0 < s → s ≤ σ →
        V.tiltExcess ξ s (S ξ) ≤
          ENNReal.ofReal (CIII * (s / σ) ^ (2 * (1 - (n : ℝ) / p)) * E) := by
  classical
  have h : ∀ ξ : Amb n ℓ, ∃ S : Grassmannian n (Amb n ℓ),
      ξ ∈ V.supportInDomain ∩ closedBall 0 r₀ →
      ((S.starProjection - T.starProjection).hilbertSchmidtInner
          (S.starProjection - T.starProjection) ≤ CII * E ∧
      ∀ s : ℝ, 0 < s → s ≤ σ →
        V.tiltExcess ξ s S ≤
          ENNReal.ofReal (CIII * (s / σ) ^ (2 * (1 - (n : ℝ) / p)) * E)) := by
    intro ξ
    by_cases hξ : ξ ∈ V.supportInDomain ∩ closedBall 0 r₀
    · obtain ⟨S, hS1, hS2⟩ :=
        hdec ξ ⟨hξ.1, closedBall_subset_closedBall hr₀ hξ.2⟩ σ hσ hσδ T
      have hE' := hstar ξ hξ
      refine ⟨S, fun _ => ⟨?_, fun s hs hsσ => ?_⟩⟩
      · have h1 : ENNReal.ofReal ((S.starProjection - T.starProjection).hilbertSchmidtInner
            (S.starProjection - T.starProjection)) ≤ ENNReal.ofReal CII * ENNReal.ofReal E :=
          hS1.trans (by gcongr)
        rw [← ENNReal.ofReal_mul hCII] at h1
        exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCII hE)).1 h1
      · calc V.tiltExcess ξ s S
            ≤ ENNReal.ofReal (CIII * (s / σ) ^ (2 * (1 - (n : ℝ) / p))) *
                V.tiltExcessStar H p δ₀ ξ σ T := hS2 s hs hsσ
          _ ≤ ENNReal.ofReal (CIII * (s / σ) ^ (2 * (1 - (n : ℝ) / p))) *
                ENNReal.ofReal E := by gcongr
          _ = _ := by
              rw [← ENNReal.ofReal_mul
                (mul_nonneg hCIII (Real.rpow_nonneg (div_nonneg hs.le hσ.le) _))]
    · exact ⟨T, fun h => absurd h hξ⟩
  choose S hS using h
  exact ⟨S, fun ξ hξ => hS ξ hξ⟩

private theorem infDist_le_of_heightSup_le {n ℓ : ℕ} {U : Set (Amb n ℓ)} {V : Varifold n U}
    {T : Grassmannian n (Amb n ℓ)} {σ c : ℝ} (hσ : 0 < σ) (hc : 0 ≤ c)
    (hht : ENNReal.ofReal σ⁻¹ * V.heightSup 0 σ T ≤ ENNReal.ofReal c) :
    ∀ x ∈ V.supportInDomain ∩ closedBall 0 σ,
      infDist x (T.toSubmodule : Set (Amb n ℓ)) ≤ σ * c := by
  intro x hx
  have h1 : ENNReal.ofReal (infDist (x - 0) (T.toSubmodule : Set (Amb n ℓ))) ≤
      V.heightSup 0 σ T := by
    unfold Varifold.heightSup
    exact le_iSup₂ (f := fun x (_ : x ∈ V.supportInDomain ∩ closedBall 0 σ) =>
      ENNReal.ofReal (infDist (x - 0) (T.toSubmodule : Set (Amb n ℓ)))) x hx
  have h2 : ENNReal.ofReal σ⁻¹ *
      ENNReal.ofReal (infDist (x - 0) (T.toSubmodule : Set (Amb n ℓ))) ≤ ENNReal.ofReal c :=
    le_trans (by gcongr) hht
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hσ.le), ENNReal.ofReal_le_ofReal_iff hc, sub_zero,
    inv_mul_le_iff₀ hσ] at h2
  exact h2

private theorem infDist_le_add_of_hs_le {n ℓ : ℕ} (T S : Grassmannian n (Amb n ℓ))
    (x : Amb n ℓ) {a b : ℝ} (hx : infDist x (T.toSubmodule : Set (Amb n ℓ)) ≤ a)
    (hS : (S.starProjection - T.starProjection).hilbertSchmidtInner
      (S.starProjection - T.starProjection) ≤ b ^ 2) (hb : 0 ≤ b) :
    infDist x (S.toSubmodule : Set (Amb n ℓ)) ≤ a + b * ‖x‖ := by
  have h1 : infDist x (S.toSubmodule : Set (Amb n ℓ)) ≤ ‖x - S.starProjection x‖ := by
    rw [← dist_eq_norm]
    exact infDist_le_dist_of_mem (S.toSubmodule.starProjection_apply_mem x)
  have h2 : ‖x - T.starProjection x‖ = infDist x (T.toSubmodule : Set (Amb n ℓ)) := by
    rw [← dist_eq_norm]
    exact T.toSubmodule.dist_starProjection_eq_infDist x
  have h3 : ‖(T.starProjection - S.starProjection) x‖ ≤ b * ‖x‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [norm_sub_rev]
    exact (Real.le_sqrt_of_sq_le (sq_norm_le_hilbertSchmidtInner_self _)).trans
      ((Real.sqrt_le_left hb).2 hS)
  calc infDist x (S.toSubmodule : Set (Amb n ℓ)) ≤ ‖x - S.starProjection x‖ := h1
    _ = ‖(x - T.starProjection x) + (T.starProjection - S.starProjection) x‖ := by
        rw [sub_apply]; congr 1; abel
    _ ≤ ‖x - T.starProjection x‖ + ‖(T.starProjection - S.starProjection) x‖ :=
        norm_add_le _ _
    _ ≤ a + b * ‖x‖ := by rw [h2]; linarith

private theorem tiltExcess_le_of_plane_family {n ℓ : ℕ} {U : Set (Amb n ℓ)} {V : Varifold n U}
    {P : Amb n ℓ → Grassmannian n (Amb n ℓ)} (hP : AEMeasurable P V.weight)
    (hVP : V.toMeasure = V.weight.map (fun x => (x, P x))) {ξ : Amb n ℓ} {σ a b w : ℝ}
    (hσ : 0 < σ) (hσU : closedBall ξ σ ⊆ U) (T S₁ S₂ : Grassmannian n (Amb n ℓ))
    (hmass : (σ ^ n)⁻¹ * (V.weight (closedBall ξ σ)).toReal ≤ w)
    (h1 : V.tiltExcess ξ σ S₁ ≤ ENNReal.ofReal a) (ha : 0 ≤ a)
    (h2 : (S₁.starProjection - T.starProjection).hilbertSchmidtInner
      (S₁.starProjection - T.starProjection) ≤ b)
    (h3 : (S₂.starProjection - T.starProjection).hilbertSchmidtInner
      (S₂.starProjection - T.starProjection) ≤ b) :
    V.tiltExcess ξ σ S₂ ≤ ENNReal.ofReal (2 * a + 2 * w * (4 * b)) := by
  rw [tiltExcess_eq_ofReal_tiltReal hP hVP hσ hσU] at h1 ⊢
  have h1' : tiltReal V P ξ σ S₁ ≤ a := (ENNReal.ofReal_le_ofReal_iff ha).1 h1
  have htri := tiltReal_triangle hP hVP hσ hσU S₁ S₂
  have hS12 : (S₁.starProjection - S₂.starProjection).hilbertSchmidtInner
      (S₁.starProjection - S₂.starProjection) ≤ 4 * b := by
    have h := hsSq_add_le (S₁.starProjection - T.starProjection)
      (T.starProjection - S₂.starProjection)
    rw [sub_add_sub_cancel, show T.starProjection - S₂.starProjection =
      -(S₂.starProjection - T.starProjection) by abel, hsSq_neg] at h
    linarith
  have hm0 : 0 ≤ (σ ^ n)⁻¹ * (V.weight (closedBall ξ σ)).toReal := by positivity
  have hhs0 := hilbertSchmidtInner_self_nonneg (S₁.starProjection - S₂.starProjection)
  refine ENNReal.ofReal_le_ofReal (htri.trans ?_)
  have h4 : (σ ^ n)⁻¹ * (V.weight (closedBall ξ σ)).toReal *
      (S₁.starProjection - S₂.starProjection).hilbertSchmidtInner
        (S₁.starProjection - S₂.starProjection) ≤ w * (4 * b) :=
    mul_le_mul hmass hS12 hhs0 (hm0.trans hmass)
  nlinarith

private theorem norm_le_norm_graph {n ℓ : ℕ} (q : Amb n ℓ ≃ₗᵢ[ℝ] Amb n ℓ) (x : Rn n)
    (y : Rn ℓ) :
    ‖x‖ ≤ ‖q (EuclideanSpace.finAddEquivProd.symm (x, y))‖ ∧
      ‖q (EuclideanSpace.finAddEquivProd.symm (x, y))‖ ≤ ‖x‖ + ‖y‖ := by
  rw [LinearIsometryEquiv.norm_map]
  have h := norm_sq_finAddEquivProd_symm x y
  constructor
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [h]
    nlinarith [sq_nonneg ‖y‖]
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [h]
    nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg y)]

private theorem graph_apply_zero {n ℓ : ℕ} {U : Set (Amb n ℓ)} {V : Varifold n U}
    {q : Amb n ℓ ≃ₗᵢ[ℝ] Amb n ℓ} {f : Rn n → Rn ℓ} {R : ℝ} (hR : 0 ≤ R)
    (h0 : (0 : Amb n ℓ) ∈ V.supportInDomain)
    (hgraph : V.supportInDomain ∩ closedBall 0 R =
      q '' graphOver f (closedBall 0 R) ∩ closedBall 0 R) :
    f 0 = 0 := by
  have h0in : (0 : Amb n ℓ) ∈ V.supportInDomain ∩ closedBall 0 R :=
    ⟨h0, mem_closedBall_self hR⟩
  rw [hgraph] at h0in
  obtain ⟨⟨w, ⟨x, -, rfl⟩, hw⟩, -⟩ := h0in
  have hg : (EuclideanSpace.finAddEquivProd.symm (x, f x) : Amb n ℓ) =
      EuclideanSpace.finAddEquivProd.symm 0 := by
    rw [map_zero]
    have := congrArg q.symm hw
    simpa using this
  have hxy := Prod.mk_eq_zero.1 (EuclideanSpace.finAddEquivProd.symm.injective hg)
  rw [← hxy.1]
  exact hxy.2

private theorem exists_graph_point {n ℓ : ℕ} {U : Set (Amb n ℓ)} {V : Varifold n U}
    {q : Amb n ℓ ≃ₗᵢ[ℝ] Amb n ℓ} {f : Rn n → Rn ℓ} {R : ℝ}
    (hgraph : V.supportInDomain ∩ closedBall 0 R =
      q '' graphOver f (closedBall 0 R) ∩ closedBall 0 R)
    {w : Amb n ℓ} (hw : w ∈ V.supportInDomain) (hwn : ‖w‖ ≤ R) :
    ∃ x : Rn n, x ∈ closedBall 0 R ∧
      q (EuclideanSpace.finAddEquivProd.symm (x, f x)) = w ∧ ‖x‖ ≤ ‖w‖ := by
  have hw' : w ∈ V.supportInDomain ∩ closedBall 0 R := ⟨hw, mem_closedBall_zero_iff.2 hwn⟩
  rw [hgraph] at hw'
  obtain ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, -⟩ := hw'
  exact ⟨x, hx, rfl, (norm_le_norm_graph q x (f x)).1⟩

private theorem graph_point_mem {n ℓ : ℕ} {U : Set (Amb n ℓ)} {V : Varifold n U}
    {q : Amb n ℓ ≃ₗᵢ[ℝ] Amb n ℓ} {f : Rn n → Rn ℓ} {R : ℝ}
    (hgraph : V.supportInDomain ∩ closedBall 0 R =
      q '' graphOver f (closedBall 0 R) ∩ closedBall 0 R)
    {x : Rn n} (hx : x ∈ closedBall 0 R)
    (hxn : ‖q (EuclideanSpace.finAddEquivProd.symm (x, f x))‖ ≤ R) :
    q (EuclideanSpace.finAddEquivProd.symm (x, f x)) ∈ V.supportInDomain := by
  have : q (EuclideanSpace.finAddEquivProd.symm (x, f x)) ∈
      q '' graphOver f (closedBall 0 R) ∩ closedBall 0 R :=
    ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, mem_closedBall_zero_iff.2 hxn⟩
  rw [← hgraph] at this
  exact this.1

private theorem graph_eq_of_le {n ℓ : ℕ} {U : Set (Amb n ℓ)} {V : Varifold n U}
    {q : Amb n ℓ ≃ₗᵢ[ℝ] Amb n ℓ} {f : Rn n → Rn ℓ} {R : ℝ}
    (hgraph : V.supportInDomain ∩ closedBall 0 R =
      q '' graphOver f (closedBall 0 R) ∩ closedBall 0 R) {r : ℝ} (hr : r ≤ R) :
    V.supportInDomain ∩ closedBall 0 r = q '' graphOver f (closedBall 0 r) ∩ closedBall 0 r := by
  ext w
  constructor
  · rintro ⟨hwV, hwr⟩
    have hwn : ‖w‖ ≤ r := mem_closedBall_zero_iff.1 hwr
    obtain ⟨x, -, rfl, hxw⟩ := exists_graph_point hgraph hwV (hwn.trans hr)
    exact ⟨⟨_, ⟨x, mem_closedBall_zero_iff.2 (hxw.trans hwn), rfl⟩, rfl⟩, hwr⟩
  · rintro ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, hwr⟩
    have hxr : ‖x‖ ≤ r := mem_closedBall_zero_iff.1 hx
    exact ⟨graph_point_mem hgraph (mem_closedBall_zero_iff.2 (hxr.trans hr))
      ((mem_closedBall_zero_iff.1 hwr).trans hr), hwr⟩

private theorem fderiv_bounds_of_lipschitzOn {n ℓ : ℕ} {f : Rn n → Rn ℓ} {R L L₀ : ℝ}
    (hL : 0 ≤ L) (hfLip : LipschitzOnWith (Real.toNNReal L) f (closedBall 0 R))
    (hLL₀ : Real.sqrt n * L ≤ L₀) {x : Rn n} (hx : x ∈ ball (0 : Rn n) R) :
    ‖fderiv ℝ f x‖ ≤ L ∧
      Real.sqrt ((fderiv ℝ f x).hilbertSchmidtInner (fderiv ℝ f x)) ≤ L₀ := by
  have h1 : ‖fderiv ℝ f x‖ ≤ L := by
    have := norm_fderiv_le_of_lipschitzOn ℝ
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall) hfLip
    rwa [Real.coe_toNNReal _ hL] at this
  refine ⟨h1, ?_⟩
  have h2 := ContinuousLinearMap.hilbertSchmidtInner_self_le_finrank_mul_norm_sq (fderiv ℝ f x)
  rw [finrank_euclideanSpace_fin] at h2
  calc Real.sqrt ((fderiv ℝ f x).hilbertSchmidtInner (fderiv ℝ f x))
      ≤ Real.sqrt ((n : ℝ) * ‖fderiv ℝ f x‖ ^ 2) := Real.sqrt_le_sqrt h2
    _ = Real.sqrt n * ‖fderiv ℝ f x‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    _ ≤ Real.sqrt n * L := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ ≤ L₀ := hLL₀

private theorem allard_lipschitz_graph {n ℓ : ℕ} {p : ℝ} (hp : (n : ℝ) < p)
    (hα : 0 < 1 - (n : ℝ) / p) {U : Set (Amb n ℓ)} {V : Varifold n U}
    {H : Amb n ℓ → Amb n ℓ} {P : Amb n ℓ → Grassmannian n (Amb n ℓ)}
    (hP : AEMeasurable P V.weight) (hVP : V.toMeasure = V.weight.map (fun x => (x, P x)))
    {δ₀ ρ t₀ CA CII CIII C₀ C₂ K β L : ℝ} (hδ₀ : 0 < δ₀) (hδ₀4 : δ₀ ≤ 1 / 4) (hρ : 0 < ρ)
    (ht₀ : t₀ = δ₀ ^ (1 / (2 * (n : ℝ) + 2))) (hδ₀t₀ : δ₀ ≤ t₀) (hδ₀t₀2 : δ₀ ≤ t₀ ^ 2)
    (hCA : 0 < CA) (hCII : 0 ≤ CII) (hCIII : 0 ≤ CIII) (hC₀ : C₀ * δ₀ ≤ 1)
    (hC₂ : C₂ = 2 ^ n * (2 ^ n * (CA * (CA + 1)) ^ 2) + 1)
    (hK : K = 2 * CA + 2 * Real.sqrt (CII * C₂))
    (hC₃ : (2 * CIII + 16 * euclideanUnitBallVolume n * CII) * (C₂ * t₀ ^ 2) ≤ β ^ 2 * L ^ 2)
    (hyp₀ : V.allardHypotheses H p δ₀ ρ)
    (hAffT : ∃ T : Grassmannian n (Amb n ℓ),
      ENNReal.ofReal (CA⁻¹ * Real.sqrt (((2 * δ₀ * ρ) ^ n)⁻¹ *
          ∫ z in closedBall (0 : Amb n ℓ) (2 * δ₀ * ρ / 2) ×ˢ
              (univ : Set (Grassmannian n (Amb n ℓ))),
            (z.2.starProjection - T.starProjection).hilbertSchmidtInner
              (z.2.starProjection - T.starProjection) ∂V.toMeasure)) ≤
        ENNReal.ofReal (2 * δ₀ * ρ)⁻¹ * V.heightSup 0 (2 * δ₀ * ρ) T +
          V.scaledLpNorm H p 0 (2 * δ₀ * ρ) ∧
      ENNReal.ofReal (2 * δ₀ * ρ)⁻¹ * V.heightSup 0 (2 * δ₀ * ρ) T ≤
        ENNReal.ofReal (CA * δ₀ ^ (1 / (2 * (n : ℝ) + 2))))
    (hdec : ∀ ξ ∈ V.supportInDomain ∩ closedBall 0 (δ₀ * ρ), ∀ σ : ℝ, 0 < σ →
      σ ≤ δ₀ * ρ / 2 → ∀ S₀ : Grassmannian n (Amb n ℓ), ∃ S : Grassmannian n (Amb n ℓ),
        ENNReal.ofReal ((S.starProjection - S₀.starProjection).hilbertSchmidtInner
            (S.starProjection - S₀.starProjection)) ≤
          ENNReal.ofReal CII * V.tiltExcessStar H p δ₀ ξ σ S₀ ∧
        ∀ s : ℝ, 0 < s → s ≤ σ →
          V.tiltExcess ξ s S ≤
            ENNReal.ofReal (CIII * (s / σ) ^ (2 * (1 - (n : ℝ) / p))) *
              V.tiltExcessStar H p δ₀ ξ σ S₀)
    (hdens0 : ∀ y : Amb n ℓ, ‖y‖ ≤ 3 * δ₀ * ρ → ∀ s : ℝ, 0 < s → s ≤ ρ / 2 →
      V.weight (closedBall y s) ≤
        ENNReal.ofReal ((1 + C₀ * δ₀) * (euclideanUnitBallVolume n * s ^ n)))
    (hLGq : ∀ q : Amb n ℓ ≃ₗᵢ[ℝ] Amb n ℓ,
      (∀ x ∈ V.supportInDomain ∩ closedBall 0 (2 * (δ₀ * ρ)),
        infDist x (rotatedPlane q : Set (Amb n ℓ)) ≤
          K * δ₀ ^ (1 / (2 * (n : ℝ) + 2)) * (δ₀ * ρ)) →
      (∀ ξ ∈ V.supportInDomain ∩ closedBall 0 (δ₀ * ρ / 2), ∀ σ : ℝ, 0 < σ →
        σ ≤ δ₀ * ρ / 2 → V.tiltExcess ξ σ ⟨rotatedPlane q, finrank_rotatedPlane q⟩ ≤
          ENNReal.ofReal (β ^ 2 * L ^ 2)) →
      ∃ f : Rn n → Rn ℓ, LipschitzOnWith (Real.toNNReal L) f (closedBall 0 (δ₀ * ρ / 4)) ∧
        (∀ x ∈ closedBall (0 : Rn n) (δ₀ * ρ / 4),
          ‖f x‖ ≤ K * δ₀ ^ (1 / (2 * (n : ℝ) + 2)) * (δ₀ * ρ)) ∧
        V.supportInDomain ∩ closedBall 0 (δ₀ * ρ / 4) =
          q '' graphOver f (closedBall 0 (δ₀ * ρ / 4)) ∩ closedBall 0 (δ₀ * ρ / 4)) :
    ∃ (q : Amb n ℓ ≃ₗᵢ[ℝ] Amb n ℓ) (S : Amb n ℓ → Grassmannian n (Amb n ℓ))
      (f : Rn n → Rn ℓ),
      (∀ ξ ∈ V.supportInDomain ∩ closedBall 0 (δ₀ * ρ / 2), ∀ s : ℝ, 0 < s →
        s ≤ δ₀ * ρ / 2 → V.tiltExcess ξ s (S ξ) ≤
          ENNReal.ofReal (CIII * (s / (δ₀ * ρ / 2)) ^ (2 * (1 - (n : ℝ) / p)) *
            (C₂ * t₀ ^ 2))) ∧
      S 0 = ⟨rotatedPlane q, finrank_rotatedPlane q⟩ ∧
      LipschitzOnWith (Real.toNNReal L) f (closedBall 0 (δ₀ * ρ / 4)) ∧
      V.supportInDomain ∩ closedBall 0 (δ₀ * ρ / 4) =
        q '' graphOver f (closedBall 0 (δ₀ * ρ / 4)) ∩ closedBall 0 (δ₀ * ρ / 4) := by
  obtain ⟨T, htilt, hht⟩ := hAffT
  rw [← ht₀] at hht
  have ht₀0 : 0 ≤ t₀ := hδ₀.le.trans hδ₀t₀
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  have hδρ : 0 < δ₀ * ρ := mul_pos hδ₀ hρ
  have hδρρ : δ₀ * ρ ≤ ρ / 4 := by nlinarith
  have h0 : (0 : Amb n ℓ) ∈ V.supportInDomain := hyp₀.2.2.2.1
  have hBU : closedBall (0 : Amb n ℓ) ρ ⊆ U := hyp₀.2.2.2.2.1
  have hKρ : V.scaledLpNorm H p 0 ρ ≤ ENNReal.ofReal δ₀ := hyp₀.2.2.2.2.2.2
  have hX0 := tiltReal_zero_le_of_affine hp hP hVP hδ₀.le hδ₀t₀ hδ₀ hδ₀4 hρ hCA hKρ T htilt hht
  have hδρU : closedBall (0 : Amb n ℓ) (δ₀ * ρ) ⊆ U :=
    (closedBall_subset_closedBall (by linarith)).trans hBU
  have hstar : ∀ ξ ∈ V.supportInDomain ∩ closedBall 0 (δ₀ * ρ / 2),
      V.tiltExcessStar H p δ₀ ξ (δ₀ * ρ / 2) T ≤ ENNReal.ofReal (C₂ * t₀ ^ 2) := by
    intro ξ hξ
    have hξn : ‖ξ‖ ≤ δ₀ * ρ / 2 := mem_closedBall_zero_iff.1 hξ.2
    have hsub : closedBall ξ (δ₀ * ρ / 2) ⊆ closedBall 0 (δ₀ * ρ) :=
      closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)
    have h1 := tiltReal_le_of_tiltReal_zero hP hVP hδρ hδρU T hX0 hξn
    have h2 := tiltExcessStar_le_ofReal_max (H := H) (p := p) hP hVP (by positivity)
      (hsub.trans hδρU) hδ₀.le hδ₀ T h1
      (scaledLpNorm_le_ofReal_of_subset V H hp (by positivity) (by linarith)
        (hsub.trans (closedBall_subset_closedBall (by linarith))) hKρ)
    refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 := max_le_of_le_sq (A := 2 ^ n * (2 ^ n * (CA * (CA + 1)) ^ 2)) (by positivity)
      hδ₀.le le_rfl hδ₀ hδ₀t₀2
    rw [hC₂, show 2 ^ n * (2 ^ n * (CA * (CA + 1) * t₀) ^ 2) =
      2 ^ n * (2 ^ n * (CA * (CA + 1)) ^ 2) * t₀ ^ 2 by ring]
    exact h3
  obtain ⟨S, hS⟩ := exists_plane_family (by positivity) le_rfl (by linarith) hCII hCIII
    (by positivity) T hdec hstar
  have h0mem : (0 : Amb n ℓ) ∈ V.supportInDomain ∩ closedBall 0 (δ₀ * ρ / 2) :=
    ⟨h0, mem_closedBall_self (by positivity)⟩
  obtain ⟨hS0T, -⟩ := hS 0 h0mem
  obtain ⟨q, hq⟩ := exists_rotatedPlane_eq (S 0).toSubmodule (S 0).finrank_eq
  have hSq : S 0 = ⟨rotatedPlane q, finrank_rotatedPlane q⟩ := Grassmannian.ext hq.symm
  have hheight : ∀ x ∈ V.supportInDomain ∩ closedBall 0 (2 * (δ₀ * ρ)),
      infDist x (rotatedPlane q : Set (Amb n ℓ)) ≤
        K * δ₀ ^ (1 / (2 * (n : ℝ) + 2)) * (δ₀ * ρ) := by
    intro x hx
    rw [← ht₀]
    have hx' : x ∈ V.supportInDomain ∩ closedBall 0 (2 * δ₀ * ρ) := by
      rwa [show 2 * δ₀ * ρ = 2 * (δ₀ * ρ) by ring]
    have h1 := infDist_le_of_heightSup_le (by positivity) (by positivity) hht x hx'
    have h2 : ((S 0).starProjection - T.starProjection).hilbertSchmidtInner
        ((S 0).starProjection - T.starProjection) ≤ (Real.sqrt (CII * C₂) * t₀) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hCII hC₂0)]
      linarith
    have h3 := infDist_le_add_of_hs_le T (S 0) x h1 h2 (by positivity)
    rw [← hq] at h3
    have hxn : ‖x‖ ≤ 2 * (δ₀ * ρ) := mem_closedBall_zero_iff.1 hx.2
    have h4 := mul_le_mul_of_nonneg_left hxn (mul_nonneg (Real.sqrt_nonneg (CII * C₂)) ht₀0)
    rw [hK]
    nlinarith
  have htilt7 : ∀ ξ ∈ V.supportInDomain ∩ closedBall 0 (δ₀ * ρ / 2), ∀ σ : ℝ, 0 < σ →
      σ ≤ δ₀ * ρ / 2 → V.tiltExcess ξ σ ⟨rotatedPlane q, finrank_rotatedPlane q⟩ ≤
        ENNReal.ofReal (β ^ 2 * L ^ 2) := by
    intro ξ hξ σ hσ hσ'
    rw [← hSq]
    have hξn : ‖ξ‖ ≤ δ₀ * ρ / 2 := mem_closedBall_zero_iff.1 hξ.2
    obtain ⟨hSξT, hSξdec⟩ := hS ξ hξ
    have hσU : closedBall ξ σ ⊆ U :=
      (closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)).trans hδρU
    have hm := weight_closedBall_toReal_le hσ hC₀
      (hdens0 ξ (by nlinarith) σ hσ (by linarith))
    have hmass : (σ ^ n)⁻¹ * (V.weight (closedBall ξ σ)).toReal ≤
        2 * euclideanUnitBallVolume n := by
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith [hm.2]
    have hE0 : 0 ≤ C₂ * t₀ ^ 2 := by positivity
    have h1 : V.tiltExcess ξ σ (S ξ) ≤ ENNReal.ofReal (CIII * (C₂ * t₀ ^ 2)) := by
      refine (hSξdec σ hσ hσ').trans (ENNReal.ofReal_le_ofReal ?_)
      have h5 : (σ / (δ₀ * ρ / 2)) ^ (2 * (1 - (n : ℝ) / p)) ≤ 1 :=
        Real.rpow_le_one (by positivity) (by rw [div_le_one (by positivity)]; exact hσ')
          (by linarith)
      have h6 := mul_le_mul_of_nonneg_left h5 hCIII
      nlinarith
    have h2 := tiltExcess_le_of_plane_family hP hVP hσ hσU T (S ξ) (S 0) hmass h1
      (by positivity) hSξT hS0T
    refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith
  obtain ⟨f, hfLip, -, hgraph⟩ := hLGq q hheight htilt7
  exact ⟨q, S, f, fun ξ hξ => (hS ξ hξ).2, hSq, hfLip, hgraph⟩

private theorem allard_campanato_first {n ℓ : ℕ} {p : ℝ} (hα : 0 < 1 - (n : ℝ) / p)
    {U : Set (Amb n ℓ)} {V : Varifold n U} {δ₀ ρ CIII E L Lc L₀ Cc : ℝ}
    (hδ₀ : 0 < δ₀) (hδ₀4 : δ₀ ≤ 1 / 4) (hρ : 0 < ρ) (hCIII : 0 ≤ CIII) (hE : 0 ≤ E)
    (hE1 : E ≤ 1) (hL : 0 < L) (hLLc : L ≤ Lc) (hLL₀ : Real.sqrt n * L ≤ L₀) (hCc : 0 ≤ Cc)
    (h0 : (0 : Amb n ℓ) ∈ V.supportInDomain)
    (q : Amb n ℓ ≃ₗᵢ[ℝ] Amb n ℓ) (S : Amb n ℓ → Grassmannian n (Amb n ℓ)) (f : Rn n → Rn ℓ)
    (hSdec : ∀ ξ ∈ V.supportInDomain ∩ closedBall 0 (δ₀ * ρ / 2), ∀ s : ℝ, 0 < s →
      s ≤ δ₀ * ρ / 2 → V.tiltExcess ξ s (S ξ) ≤
        ENNReal.ofReal (CIII * (s / (δ₀ * ρ / 2)) ^ (2 * (1 - (n : ℝ) / p)) * E))
    (hSq : S 0 = ⟨rotatedPlane q, finrank_rotatedPlane q⟩)
    (hfLip : LipschitzOnWith (Real.toNNReal L) f (closedBall 0 (δ₀ * ρ / 4)))
    (hgraph : V.supportInDomain ∩ closedBall 0 (δ₀ * ρ / 4) =
      q '' graphOver f (closedBall 0 (δ₀ * ρ / 4)) ∩ closedBall 0 (δ₀ * ρ / 4))
    (hCamp : ∀ (q : Amb n ℓ ≃ₗᵢ[ℝ] Amb n ℓ) (f : Rn n → Rn ℓ) (R : ℝ), 0 < R → R ≤ ρ →
      f 0 = 0 → LipschitzOnWith (Real.toNNReal Lc) f (closedBall 0 R) →
      V.supportInDomain ∩ closedBall 0 R = q '' graphOver f (closedBall 0 R) ∩ closedBall 0 R →
      ∀ (S : Amb n ℓ → Grassmannian n (Amb n ℓ)) (A : ℝ), 0 ≤ A →
        (∀ ζ ∈ V.supportInDomain ∩ closedBall 0 (R / 2), ∀ s : ℝ, 0 < s → s ≤ R / 2 →
          V.tiltExcess ζ s (S ζ) ≤ ENNReal.ofReal (A * (s / R) ^ (2 * (1 - n / p)))) →
        ContDiffOn ℝ 1 f (ball 0 (R / 16)) ∧
          (∀ x ∈ ball (0 : Rn n) (R / 16), ∀ y ∈ ball (0 : Rn n) (R / 16),
            Real.sqrt ((fderiv ℝ f x - fderiv ℝ f y).hilbertSchmidtInner
              (fderiv ℝ f x - fderiv ℝ f y)) ≤ Cc * Real.sqrt A * (‖x - y‖ / R) ^ (1 - n / p)) ∧
          ∀ z ∈ ball (0 : Rn n) (R / 16),
            Submodule.span ℝ (Set.range fun v =>
              q (EuclideanSpace.finAddEquivProd.symm (v, fderiv ℝ f z v))) =
              (S (q (EuclideanSpace.finAddEquivProd.symm (z, f z)))).toSubmodule)
    (hGPA : ∀ (q : Amb n ℓ ≃ₗᵢ[ℝ] Amb n ℓ) (A : Rn n →L[ℝ] Rn ℓ),
      Real.sqrt (A.hilbertSchmidtInner A) ≤ L₀ →
        A.hilbertSchmidtInner A ≤
          ((Submodule.span ℝ (Set.range fun v =>
              q (EuclideanSpace.finAddEquivProd.symm (v, A v)))).starProjection -
            (rotatedPlane q).starProjection).hilbertSchmidtInner
            ((Submodule.span ℝ (Set.range fun v =>
              q (EuclideanSpace.finAddEquivProd.symm (v, A v)))).starProjection -
            (rotatedPlane q).starProjection)) :
    f 0 = 0 ∧ ContDiffOn ℝ 1 f (ball 0 (δ₀ * ρ / 4 / 16)) ∧
      (∀ x ∈ ball (0 : Rn n) (δ₀ * ρ / 4 / 16),
        Real.sqrt ((fderiv ℝ f x).hilbertSchmidtInner (fderiv ℝ f x)) ≤
          Cc * Real.sqrt CIII * (‖x‖ / (δ₀ * ρ / 4 / 16)) ^ (1 - (n : ℝ) / p)) ∧
      fderiv ℝ f 0 = 0 := by
  have hδρ : 0 < δ₀ * ρ := mul_pos hδ₀ hρ
  have hR₂ : 0 < δ₀ * ρ / 4 := by positivity
  have hR₂ρ : δ₀ * ρ / 4 ≤ ρ := by nlinarith
  have hf0 : f 0 = 0 := graph_apply_zero hR₂.le h0 hgraph
  have hfLipc : LipschitzOnWith (Real.toNNReal Lc) f (closedBall 0 (δ₀ * ρ / 4)) :=
    hfLip.weaken (Real.toNNReal_le_toNNReal hLLc)
  have hdecay : ∀ ζ ∈ V.supportInDomain ∩ closedBall 0 (δ₀ * ρ / 4 / 2), ∀ s : ℝ, 0 < s →
      s ≤ δ₀ * ρ / 4 / 2 → V.tiltExcess ζ s (S ζ) ≤
        ENNReal.ofReal (CIII * E * (s / (δ₀ * ρ / 4)) ^ (2 * (1 - (n : ℝ) / p))) := by
    intro ζ hζ s hs hs'
    have hζ' : ζ ∈ V.supportInDomain ∩ closedBall 0 (δ₀ * ρ / 2) :=
      ⟨hζ.1, closedBall_subset_closedBall (by linarith) hζ.2⟩
    refine (hSdec ζ hζ' s hs (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hle : (s / (δ₀ * ρ / 2)) ^ (2 * (1 - (n : ℝ) / p)) ≤
        (s / (δ₀ * ρ / 4)) ^ (2 * (1 - (n : ℝ) / p)) :=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hs.le hR₂ (by linarith))
        (by linarith)
    calc CIII * (s / (δ₀ * ρ / 2)) ^ (2 * (1 - (n : ℝ) / p)) * E
        ≤ CIII * (s / (δ₀ * ρ / 4)) ^ (2 * (1 - (n : ℝ) / p)) * E :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hCIII) hE
      _ = CIII * E * (s / (δ₀ * ρ / 4)) ^ (2 * (1 - (n : ℝ) / p)) := by ring
  obtain ⟨hC1, hHol, hPlane⟩ := hCamp q f (δ₀ * ρ / 4) hR₂ hR₂ρ hf0 hfLipc hgraph S (CIII * E)
    (mul_nonneg hCIII hE) hdecay
  have hR₃ : 0 < δ₀ * ρ / 4 / 16 := by positivity
  have hDf0 : fderiv ℝ f 0 = 0 := by
    have hpl : Submodule.span ℝ (Set.range fun v =>
        q (EuclideanSpace.finAddEquivProd.symm (v, fderiv ℝ f 0 v))) = rotatedPlane q := by
      have h := hPlane 0 (mem_ball_self hR₃)
      have hq0 : q (EuclideanSpace.finAddEquivProd.symm (0, f 0)) = 0 := by
        rw [hf0, Prod.mk_zero_zero, map_zero, map_zero]
      rw [hq0, hSq] at h
      exact h
    have hb := (fderiv_bounds_of_lipschitzOn hL.le hfLip hLL₀ (mem_ball_self hR₂)).2
    have h1 := hGPA q (fderiv ℝ f 0) hb
    rw [starProjection_congr hpl, sub_self] at h1
    have h2 : (0 : Amb n ℓ →L[ℝ] Amb n ℓ).hilbertSchmidtInner 0 = 0 := by
      simp [ContinuousLinearMap.hilbertSchmidtInner]
    rw [h2] at h1
    have h4 : ‖fderiv ℝ f 0‖ ^ 2 ≤ 0 :=
      (sq_norm_le_hilbertSchmidtInner_self (fderiv ℝ f 0)).trans h1
    exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg (fderiv ℝ f 0)])
  refine ⟨hf0, hC1, fun x hx => ?_, hDf0⟩
  have h1 := hHol x hx 0 (mem_ball_self hR₃)
  rw [hDf0, sub_zero, sub_zero] at h1
  refine h1.trans ?_
  have hsq : Real.sqrt (CIII * E) ≤ Real.sqrt CIII :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hpow : (‖x‖ / (δ₀ * ρ / 4)) ^ (1 - (n : ℝ) / p) ≤
      (‖x‖ / (δ₀ * ρ / 4 / 16)) ^ (1 - (n : ℝ) / p) :=
    Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left (norm_nonneg _) hR₃ (by linarith)) hα.le
  exact mul_le_mul (mul_le_mul_of_nonneg_left hsq hCc) hpow (by positivity) (by positivity)

private theorem exp_mul_le_of_small {n : ℕ} {p δ : ℝ} (hp : (n : ℝ) < p) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hδκ : δ ≤ (p - n) / (4 * p)) :
    Real.exp (4 * p * δ / (p - n)) *
        (Real.exp (4 * p * δ / (p - n)) * (1 + δ) * euclideanUnitBallVolume n +
          4 * p * δ / (p - n) - euclideanUnitBallVolume n) ≤
      3 * (euclideanUnitBallVolume n * (4 * (4 * p / (p - n)) + 1) + 4 * p / (p - n)) * δ := by
  have hpn : 0 < p - n := sub_pos.2 hp
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg n) hp
  have hω := (euclideanUnitBallVolume_pos n).le
  obtain ⟨c, hc⟩ : ∃ c, c = 4 * p / (p - n) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hκ : 4 * p * δ / (p - n) = c * δ := by rw [hc]; ring
  have hκ1 : c * δ ≤ 1 := by
    rw [← hκ, div_le_one hpn]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * p)).1 hδκ
    linarith
  rw [hκ, ← hc]
  have hκ0 : 0 ≤ c * δ := mul_nonneg hc0 hδ.le
  have hexp : Real.exp (c * δ) ≤ 1 + 2 * (c * δ) := by
    have h := Real.abs_exp_sub_one_le (x := c * δ) (by rw [abs_of_nonneg hκ0]; exact hκ1)
    rw [abs_of_nonneg hκ0] at h
    have := le_abs_self (Real.exp (c * δ) - 1)
    linarith
  have hexp1 : 1 ≤ Real.exp (c * δ) := Real.one_le_exp hκ0
  have hin0 : 0 ≤ Real.exp (c * δ) * (1 + δ) * euclideanUnitBallVolume n + c * δ -
      euclideanUnitBallVolume n := by
    have h1 : 1 ≤ Real.exp (c * δ) * (1 + δ) := by nlinarith
    nlinarith
  have hin : Real.exp (c * δ) * (1 + δ) * euclideanUnitBallVolume n + c * δ -
      euclideanUnitBallVolume n ≤ (euclideanUnitBallVolume n * (4 * c + 1) + c) * δ := by
    have h1 : Real.exp (c * δ) * (1 + δ) ≤ (1 + 2 * (c * δ)) * (1 + δ) :=
      mul_le_mul_of_nonneg_right hexp (by linarith)
    have h2 : (1 + 2 * (c * δ)) * (1 + δ) ≤ 1 + δ + 4 * (c * δ) := by
      nlinarith [mul_le_mul_of_nonneg_left hδ1 hκ0]
    nlinarith [mul_le_mul_of_nonneg_right (h1.trans h2) hω]
  have h3 : Real.exp (c * δ) ≤ 3 := by linarith
  calc Real.exp (c * δ) * (Real.exp (c * δ) * (1 + δ) * euclideanUnitBallVolume n + c * δ -
        euclideanUnitBallVolume n)
      ≤ 3 * (Real.exp (c * δ) * (1 + δ) * euclideanUnitBallVolume n + c * δ -
        euclideanUnitBallVolume n) := mul_le_mul_of_nonneg_right h3 hin0
    _ ≤ 3 * ((euclideanUnitBallVolume n * (4 * c + 1) + c) * δ) :=
        mul_le_mul_of_nonneg_left hin (by norm_num)
    _ = 3 * (euclideanUnitBallVolume n * (4 * c + 1) + c) * δ := by ring

private theorem real_conical_le {n : ℕ} {a b u v : ℝ} (ha : 0 ≤ a) (hab : a ≤ 2 * b)
    (hu : 0 ≤ u) (huv : u ≤ v) (hvu : v ≤ 2 * u) :
    a ^ 2 / u ^ (n + 2) ≤ 2 ^ (n + 4) * (b ^ 2 / v ^ (n + 2)) := by
  rcases hu.eq_or_lt with rfl | hu0
  · rw [zero_pow (by omega), div_zero]
    exact mul_nonneg (by positivity) (div_nonneg (sq_nonneg b) (pow_nonneg huv _))
  · have hv0 : 0 < v := hu0.trans_le huv
    have h1 : a ^ 2 ≤ (2 * b) ^ 2 := pow_le_pow_left₀ ha hab 2
    have h2 : v ^ (n + 2) ≤ 2 ^ (n + 2) * u ^ (n + 2) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hv0.le hvu _
    rw [div_le_iff₀ (pow_pos hu0 _)]
    calc a ^ 2 ≤ (2 * b) ^ 2 := h1
      _ = 2 ^ (n + 4) * (b ^ 2 / v ^ (n + 2)) * (v ^ (n + 2) / 2 ^ (n + 2)) := by
          field_simp; ring
      _ ≤ 2 ^ (n + 4) * (b ^ 2 / v ^ (n + 2)) * u ^ (n + 2) := by
          gcongr
          rw [div_le_iff₀ (by positivity)]; linarith

private theorem lintegral_conical_graph_le {n ℓ : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : (n : ℝ) < p)
    {U : Set (Amb n ℓ)} {V : Varifold n U} {H : Amb n ℓ → Amb n ℓ} {δ₀ ρ B R R₃ : ℝ}
    (hyp₀ : V.allardHypotheses H p δ₀ ρ) (q : Amb n ℓ ≃ₗᵢ[ℝ] Amb n ℓ) {f : Rn n → Rn ℓ}
    (hR : 0 < R) (hRρ : R ≤ ρ) (hR₃ : R₃ ≤ R / 2) (hf0 : f 0 = 0)
    (hf1 : LipschitzOnWith 1 f (closedBall 0 R))
    (hgraph : V.supportInDomain ∩ closedBall 0 R =
      q '' graphOver f (closedBall 0 R) ∩ closedBall 0 R)
    (hDf : ∀ x ∈ ball (0 : Rn n) R, ‖fderiv ℝ f x‖ ≤ 1)
    (hcone : ∫⁻ z in ball (0 : Amb n ℓ) ρ ×ˢ (univ : Set (Grassmannian n (Amb n ℓ))),
        ENNReal.ofReal (‖z.1 - z.2.starProjection z.1‖ ^ 2 / ‖z.1‖ ^ (n + 2)) ∂V.toMeasure ≤
      ENNReal.ofReal B) :
    ∫⁻ x in ball (0 : Rn n) R₃, ENNReal.ofReal (‖f x - fderiv ℝ f x x‖ ^ 2 / ‖x‖ ^ (n + 2)) ≤
      ENNReal.ofReal (2 ^ (n + 4) * B) := by
  have hfn : ∀ x ∈ closedBall (0 : Rn n) R, ‖f x‖ ≤ ‖x‖ := by
    intro x hx
    have := hf1.norm_sub_le hx (mem_closedBall_self hR.le)
    rwa [hf0, sub_zero, sub_zero, NNReal.coe_one, one_mul] at this
  have hcomp := lintegral_graph_le_lintegral_toMeasure hn hp hyp₀ q hRρ hf0 hf1 hgraph
    (fun w P => ENNReal.ofReal (‖w - P w‖ ^ 2 / ‖w‖ ^ (n + 2))) measurableSet_ball
    (ball_subset_ball hR₃)
  have hpt : ∀ x ∈ ball (0 : Rn n) R₃,
      ENNReal.ofReal (‖f x - fderiv ℝ f x x‖ ^ 2 / ‖x‖ ^ (n + 2)) ≤
        ENNReal.ofReal (2 ^ (n + 4)) *
          ENNReal.ofReal (‖q (EuclideanSpace.finAddEquivProd.symm (x, f x)) -
            (Submodule.span ℝ (Set.range fun v =>
              q (EuclideanSpace.finAddEquivProd.symm (v, fderiv ℝ f x v)))).starProjection
              (q (EuclideanSpace.finAddEquivProd.symm (x, f x)))‖ ^ 2 /
            ‖q (EuclideanSpace.finAddEquivProd.symm (x, f x))‖ ^ (n + 2)) := by
    intro x hx
    have hxn : ‖x‖ < R₃ := mem_ball_zero_iff.1 hx
    have hxR : x ∈ ball (0 : Rn n) R := mem_ball_zero_iff.2 (by linarith)
    have hF := norm_le_norm_graph q x (f x)
    have hfx := hfn x (ball_subset_closedBall hxR)
    have h3 := norm_sub_le_two_mul_norm_sub_starProjection_graph q (hDf x hxR) x (f x)
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (real_conical_le (norm_nonneg _) h3 (norm_nonneg _) hF.1 (by linarith [hF.2]))
  have himg : q '' graphOver f (ball 0 R₃) ⊆ ball (0 : Amb n ℓ) ρ := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hxn : ‖x‖ < R₃ := mem_ball_zero_iff.1 hx
    have hF := norm_le_norm_graph q x (f x)
    have hfx := hfn x (mem_closedBall_zero_iff.2 (by linarith))
    rw [mem_ball_zero_iff]
    linarith [hF.2]
  refine (setLIntegral_mono' measurableSet_ball hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity)]
  gcongr
  exact hcomp.trans ((lintegral_mono_set (prod_mono himg subset_rfl)).trans hcone)

private theorem allard_radial_height {n ℓ : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : (n : ℝ) < p)
    {U : Set (Amb n ℓ)} {V : Varifold n U} {H : Amb n ℓ → Amb n ℓ}
    {δ δ₀ ρ R₂ R₃ L M B CR : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hyp₀ : V.allardHypotheses H p δ₀ ρ) (q : Amb n ℓ ≃ₗᵢ[ℝ] Amb n ℓ) {f : Rn n → Rn ℓ}
    (hR₂ : 0 < R₂) (hR₂ρ : R₂ ≤ ρ) (hR₃ : 0 < R₃) (hR₃₂ : R₃ ≤ R₂ / 2) (hL : 0 < L)
    (hL1 : L ≤ 1) (hf0 : f 0 = 0)
    (hfLip : LipschitzOnWith (Real.toNNReal L) f (closedBall 0 R₂))
    (hgraph : V.supportInDomain ∩ closedBall 0 R₂ =
      q '' graphOver f (closedBall 0 R₂) ∩ closedBall 0 R₂)
    (hC1 : ContDiffOn ℝ 1 f (ball 0 R₃))
    (hDb : ∀ x ∈ ball (0 : Rn n) R₃,
      Real.sqrt ((fderiv ℝ f x).hilbertSchmidtInner (fderiv ℝ f x)) ≤
        M * (‖x‖ / R₃) ^ (1 - (n : ℝ) / p))
    (hcone : ∫⁻ z in ball (0 : Amb n ℓ) ρ ×ˢ (univ : Set (Grassmannian n (Amb n ℓ))),
        ENNReal.ofReal (‖z.1 - z.2.starProjection z.1‖ ^ 2 / ‖z.1‖ ^ (n + 2)) ∂V.toMeasure ≤
      ENNReal.ofReal (B * δ))
    (hRad : ∀ (f : Rn n → Rn ℓ) (R δ : ℝ), 0 < R → 0 < δ → δ ≤ 1 → f 0 = 0 →
      ContDiffOn ℝ 1 f (ball 0 R) → LipschitzOnWith 1 f (ball 0 R) →
      (∀ x ∈ ball (0 : Rn n) R,
        Real.sqrt ((fderiv ℝ f x).hilbertSchmidtInner (fderiv ℝ f x)) ≤
          M * (‖x‖ / R) ^ (1 - (n : ℝ) / p)) →
      ∫⁻ x in ball (0 : Rn n) R,
          ENNReal.ofReal (‖f x - fderiv ℝ f x x‖ ^ 2 / ‖x‖ ^ (n + 2)) ≤
        ENNReal.ofReal (2 ^ (n + 4) * B * δ) →
      ∀ x ∈ ball (0 : Rn n) R, ‖f x‖ ≤ CR * δ ^ (1 / (2 * (n : ℝ) + 2)) * ‖x‖) :
    ∀ x ∈ ball (0 : Rn n) R₃, ‖f x‖ ≤ CR * δ ^ (1 / (2 * (n : ℝ) + 2)) * ‖x‖ := by
  have hf1 : LipschitzOnWith 1 f (closedBall 0 R₂) :=
    hfLip.weaken (Real.toNNReal_le_one.2 hL1)
  have hDf : ∀ x ∈ ball (0 : Rn n) R₂, ‖fderiv ℝ f x‖ ≤ 1 := fun x hx =>
    (fderiv_bounds_of_lipschitzOn hL.le hfLip le_rfl hx).1.trans hL1
  have hI := lintegral_conical_graph_le hn hp hyp₀ q hR₂ hR₂ρ hR₃₂ hf0 hf1 hgraph hDf hcone
  rw [show 2 ^ (n + 4) * (B * δ) = 2 ^ (n + 4) * B * δ by ring] at hI
  have hf1' : LipschitzOnWith 1 f (ball 0 R₃) :=
    hf1.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  exact hRad f R₃ δ hR₃ hδ hδ1 hf0 hC1 hf1' hDb hI

private theorem lemmaA_eq {n : ℕ} {R' δ₀ t δ ω CL₁ CL₂ CR : ℝ} (hR' : 0 < R') (_hδ₀ : 0 < δ₀) :
    (R' ^ n)⁻¹ * (CL₁ * ((2 * R') ^ 2)⁻¹ * ((CR * t * (4 * R')) ^ 2 * (2 * ω * (2 * R') ^ n)) +
      CL₂ * (CR * t * (4 * R')) * ((2 * ω + 1) * δ * (256 / δ₀ * R') ^ n / (256 / δ₀ * R'))) =
    8 * 2 ^ n * CL₁ * CR ^ 2 * ω * t ^ 2 +
      4 * CL₂ * CR * (2 * ω + 1) * (256 / δ₀) ^ n * (δ₀ / 256) * (t * δ) := by
  rw [mul_pow (2 : ℝ) R' n, mul_pow (256 / δ₀) R' n]
  field_simp
  ring

private theorem tiltReal_le_of_graph_height {n ℓ : ℕ} {p : ℝ} (hp : (n : ℝ) < p)
    {U : Set (Amb n ℓ)} {V : Varifold n U} {H : Amb n ℓ → Amb n ℓ}
    {P : Amb n ℓ → Grassmannian n (Amb n ℓ)} (hP : AEMeasurable P V.weight)
    (hVP : V.toMeasure = V.weight.map (fun x => (x, P x)))
    {δ δ₀ ρ R' t CR C₀ : ℝ} (hδt : δ ≤ t) (ht0 : 0 ≤ t) (hδ₀ : 0 < δ₀)
    (hδ₀4 : δ₀ ≤ 1 / 4) (hρ : 0 < ρ) (hR' : δ₀ * ρ = 256 * R') (hCR : 0 ≤ CR)
    (hC₀ : C₀ * δ₀ ≤ 1) (hH : V.hasMeanCurvature H) (hBU : closedBall (0 : Amb n ℓ) ρ ⊆ U)
    (hHint : IntegrableOn H (closedBall 0 ρ) V.weight)
    (hHb : ∫ x in closedBall (0 : Amb n ℓ) ρ, ‖H x‖ ∂V.weight ≤
      (2 * euclideanUnitBallVolume n + 1) * δ * ρ ^ n / ρ)
    (hdens0 : ∀ y : Amb n ℓ, ‖y‖ ≤ 3 * δ₀ * ρ → ∀ s : ℝ, 0 < s → s ≤ ρ / 2 →
      V.weight (closedBall y s) ≤
        ENNReal.ofReal ((1 + C₀ * δ₀) * (euclideanUnitBallVolume n * s ^ n)))
    (q : Amb n ℓ ≃ₗᵢ[ℝ] Amb n ℓ) {f : Rn n → Rn ℓ}
    (hgraph : V.supportInDomain ∩ closedBall 0 (64 * R') =
      q '' graphOver f (closedBall 0 (64 * R')) ∩ closedBall 0 (64 * R'))
    (hHf : ∀ x ∈ ball (0 : Rn n) (4 * R'), ‖f x‖ ≤ CR * t * ‖x‖)
    {ζ : Amb n ℓ} (hζ : ζ ∈ V.supportInDomain ∩ closedBall 0 (R' / 2)) :
    tiltReal V P ζ R' ⟨rotatedPlane q, finrank_rotatedPlane q⟩ ≤
      (8 * 2 ^ n * regularityCL₁ * CR ^ 2 * euclideanUnitBallVolume n +
        4 * regularityCL₂ * CR * (2 * euclideanUnitBallVolume n + 1) * (256 / δ₀) ^ n *
          (δ₀ / 256)) * t ^ 2 := by
  have hR'0 : 0 < R' := by nlinarith [mul_pos hδ₀ hρ]
  have hζn : ‖ζ‖ ≤ R' / 2 := mem_closedBall_zero_iff.1 hζ.2
  have hρR' : ρ = 256 / δ₀ * R' := by field_simp; linarith
  have hR'ρ : R' ≤ ρ / 1024 := by nlinarith
  have hsubρ : closedBall ζ (2 * R') ⊆ closedBall 0 ρ :=
    closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)
  have hheight : ∀ x ∈ V.supportInDomain ∩ closedBall ζ (2 * R'),
      infDist (x - ζ) (((⟨rotatedPlane q, finrank_rotatedPlane q⟩ :
        Grassmannian n (Amb n ℓ)).toSubmodule : Set (Amb n ℓ))) ≤ CR * t * (4 * R') := by
    intro x hx
    have hxζ : ‖x - ζ‖ ≤ 2 * R' := by rw [← dist_eq_norm]; exact mem_closedBall.1 hx.2
    have hxn : ‖x‖ ≤ 5 * R' / 2 := by
      have := norm_le_insert' x ζ
      linarith
    obtain ⟨x', -, hx', hx'n⟩ := exists_graph_point hgraph hx.1 (by linarith)
    obtain ⟨z', -, hz', hz'n⟩ := exists_graph_point hgraph hζ.1 (by linarith)
    change infDist (x - ζ) (rotatedPlane q : Set (Amb n ℓ)) ≤ CR * t * (4 * R')
    rw [← hx', ← hz', ← map_sub, ← map_sub, Prod.mk_sub_mk, infDist_rotatedPlane]
    have h1 := hHf x' (mem_ball_zero_iff.2 (by linarith))
    have h2 := hHf z' (mem_ball_zero_iff.2 (by linarith))
    have hsum : ‖x'‖ + ‖z'‖ ≤ 4 * R' := by linarith
    have h3 := mul_le_mul_of_nonneg_left hsum (mul_nonneg hCR ht0)
    calc ‖f x' - f z'‖ ≤ ‖f x'‖ + ‖f z'‖ := norm_sub_le _ _
      _ ≤ CR * t * ‖x'‖ + CR * t * ‖z'‖ := add_le_add h1 h2
      _ ≤ CR * t * (4 * R') := by linarith
  have hζ3 : ‖ζ‖ ≤ 3 * δ₀ * ρ := by nlinarith
  have hm := weight_closedBall_toReal_le (by positivity : (0 : ℝ) < 2 * R') hC₀
    (hdens0 ζ hζ3 (2 * R') (by positivity) (by linarith))
  have hHb' : ∫ x in closedBall ζ (2 * R'), ‖H x‖ ∂V.weight ≤
      (2 * euclideanUnitBallVolume n + 1) * δ * ρ ^ n / ρ :=
    (integral_norm_le_of_subset hHint hsubρ).trans hHb
  have hA := tiltReal_le_of_height hp hP hVP hH hR'0 (by positivity : 0 ≤ CR * t * (4 * R'))
    ⟨rotatedPlane q, finrank_rotatedPlane q⟩ hheight (hsubρ.trans hBU) hm.1 hm.2 hHb'
  refine hA.trans ?_
  rw [hρR', lemmaA_eq hR'0 hδ₀]
  have htδ : t * δ ≤ t ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hδt ht0
  have hc : 0 ≤ 4 * regularityCL₂ * CR * (2 * euclideanUnitBallVolume n + 1) *
      (256 / δ₀) ^ n * (δ₀ / 256) := by
    have := regularityCL₂_nonneg
    have := (euclideanUnitBallVolume_pos n).le
    positivity
  nlinarith [mul_le_mul_of_nonneg_left htδ hc]

private theorem allard_rate_data {n ℓ : ℕ} {p : ℝ} (hp : (n : ℝ) < p)
    {U : Set (Amb n ℓ)} {V : Varifold n U} {H : Amb n ℓ → Amb n ℓ}
    {P : Amb n ℓ → Grassmannian n (Amb n ℓ)} (hP : AEMeasurable P V.weight)
    (hVP : V.toMeasure = V.weight.map (fun x => (x, P x)))
    {δ δ₀ ρ R' t C₉ C₁₀ CII CIII L Lc L₀ Cc : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hδ₀ : 0 < δ₀) (hρ : 0 < ρ)
    (hR' : δ₀ * ρ = 256 * R') (hR'ρ : 64 * R' ≤ ρ) (hC₉ : 0 ≤ C₉) (hC₁₀ : C₁₀ = C₉ + δ₀⁻¹)
    (hCII : 0 ≤ CII)
    (hCIII : 0 ≤ CIII) (hL : 0 < L) (hLLc : L ≤ Lc) (hLL₀ : Real.sqrt n * L ≤ L₀)
    (hL1 : L ≤ 1) (hBU : closedBall (0 : Amb n ℓ) ρ ⊆ U)
    (hKρ : V.scaledLpNorm H p 0 ρ ≤ ENNReal.ofReal δ)
    (q : Amb n ℓ ≃ₗᵢ[ℝ] Amb n ℓ) {f : Rn n → Rn ℓ} (hf0 : f 0 = 0)
    (hfLip : LipschitzOnWith (Real.toNNReal L) f (closedBall 0 (64 * R')))
    (hgraph : V.supportInDomain ∩ closedBall 0 (64 * R') =
      q '' graphOver f (closedBall 0 (64 * R')) ∩ closedBall 0 (64 * R'))
    (htiltA : ∀ ζ ∈ V.supportInDomain ∩ closedBall 0 (R' / 2),
      tiltReal V P ζ R' ⟨rotatedPlane q, finrank_rotatedPlane q⟩ ≤ C₉ * t ^ 2)
    (hdec : ∀ ξ ∈ V.supportInDomain ∩ closedBall 0 (δ₀ * ρ), ∀ σ : ℝ, 0 < σ →
      σ ≤ δ₀ * ρ / 2 → ∀ S₀ : Grassmannian n (Amb n ℓ), ∃ S : Grassmannian n (Amb n ℓ),
        ENNReal.ofReal ((S.starProjection - S₀.starProjection).hilbertSchmidtInner
            (S.starProjection - S₀.starProjection)) ≤
          ENNReal.ofReal CII * V.tiltExcessStar H p δ₀ ξ σ S₀ ∧
        ∀ s : ℝ, 0 < s → s ≤ σ →
          V.tiltExcess ξ s S ≤
            ENNReal.ofReal (CIII * (s / σ) ^ (2 * (1 - (n : ℝ) / p))) *
              V.tiltExcessStar H p δ₀ ξ σ S₀)
    (hCamp : ∀ (q : Amb n ℓ ≃ₗᵢ[ℝ] Amb n ℓ) (f : Rn n → Rn ℓ) (R : ℝ), 0 < R → R ≤ ρ →
      f 0 = 0 → LipschitzOnWith (Real.toNNReal Lc) f (closedBall 0 R) →
      V.supportInDomain ∩ closedBall 0 R = q '' graphOver f (closedBall 0 R) ∩ closedBall 0 R →
      ∀ (S : Amb n ℓ → Grassmannian n (Amb n ℓ)) (A : ℝ), 0 ≤ A →
        (∀ ζ ∈ V.supportInDomain ∩ closedBall 0 (R / 2), ∀ s : ℝ, 0 < s → s ≤ R / 2 →
          V.tiltExcess ζ s (S ζ) ≤ ENNReal.ofReal (A * (s / R) ^ (2 * (1 - n / p)))) →
        ContDiffOn ℝ 1 f (ball 0 (R / 16)) ∧
          (∀ x ∈ ball (0 : Rn n) (R / 16), ∀ y ∈ ball (0 : Rn n) (R / 16),
            Real.sqrt ((fderiv ℝ f x - fderiv ℝ f y).hilbertSchmidtInner
              (fderiv ℝ f x - fderiv ℝ f y)) ≤ Cc * Real.sqrt A * (‖x - y‖ / R) ^ (1 - n / p)) ∧
          ∀ z ∈ ball (0 : Rn n) (R / 16),
            Submodule.span ℝ (Set.range fun v =>
              q (EuclideanSpace.finAddEquivProd.symm (v, fderiv ℝ f z v))) =
              (S (q (EuclideanSpace.finAddEquivProd.symm (z, f z)))).toSubmodule)
    (hGPA : ∀ (q : Amb n ℓ ≃ₗᵢ[ℝ] Amb n ℓ) (A : Rn n →L[ℝ] Rn ℓ),
      Real.sqrt (A.hilbertSchmidtInner A) ≤ L₀ →
        A.hilbertSchmidtInner A ≤
          ((Submodule.span ℝ (Set.range fun v =>
              q (EuclideanSpace.finAddEquivProd.symm (v, A v)))).starProjection -
            (rotatedPlane q).starProjection).hilbertSchmidtInner
            ((Submodule.span ℝ (Set.range fun v =>
              q (EuclideanSpace.finAddEquivProd.symm (v, A v)))).starProjection -
            (rotatedPlane q).starProjection)) :
    (∀ z ∈ ball (0 : Rn n) (R' / 16),
      Real.sqrt ((fderiv ℝ f z).hilbertSchmidtInner (fderiv ℝ f z)) ≤
        Real.sqrt (CII * C₁₀) * t) ∧
    (∀ x ∈ ball (0 : Rn n) (R' / 16), ∀ y ∈ ball (0 : Rn n) (R' / 16),
      Real.sqrt ((fderiv ℝ f x - fderiv ℝ f y).hilbertSchmidtInner
        (fderiv ℝ f x - fderiv ℝ f y)) ≤
          Cc * (Real.sqrt (CIII * C₁₀) * t) * (‖x - y‖ / R') ^ (1 - (n : ℝ) / p)) := by
  have hR'0 : 0 < R' := by nlinarith [mul_pos hδ₀ hρ]
  have ht0 : 0 ≤ t := hδ.le.trans hδt
  have hC₁₀0 : 0 ≤ C₁₀ := by rw [hC₁₀]; positivity
  have hstar : ∀ ζ ∈ V.supportInDomain ∩ closedBall 0 (R' / 2),
      V.tiltExcessStar H p δ₀ ζ R' ⟨rotatedPlane q, finrank_rotatedPlane q⟩ ≤
        ENNReal.ofReal (C₁₀ * t ^ 2) := by
    intro ζ hζ
    have hζn : ‖ζ‖ ≤ R' / 2 := mem_closedBall_zero_iff.1 hζ.2
    have hsub : closedBall ζ R' ⊆ closedBall 0 ρ :=
      closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)
    have h2 := tiltExcessStar_le_ofReal_max (H := H) (p := p) hP hVP hR'0 (hsub.trans hBU)
      hδ.le hδ₀ _ (htiltA ζ hζ)
      (scaledLpNorm_le_ofReal_of_subset V H hp hR'0 (by linarith) hsub hKρ)
    refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hC₁₀]
    exact max_le_of_le_sq' hC₉ hδ.le hδt hδ₀
  obtain ⟨S', hS'⟩ := exists_plane_family hR'0 (by linarith) (by linarith) hCII hCIII
    (by positivity) _ hdec hstar
  have hfLipc : LipschitzOnWith (Real.toNNReal Lc) f (closedBall 0 R') :=
    (hfLip.weaken (Real.toNNReal_le_toNNReal hLLc)).mono
      (closedBall_subset_closedBall (by linarith))
  have hdecay : ∀ ζ ∈ V.supportInDomain ∩ closedBall 0 (R' / 2), ∀ s : ℝ, 0 < s →
      s ≤ R' / 2 → V.tiltExcess ζ s (S' ζ) ≤
        ENNReal.ofReal (CIII * (C₁₀ * t ^ 2) * (s / R') ^ (2 * (1 - (n : ℝ) / p))) := by
    intro ζ hζ s hs hs'
    refine ((hS' ζ hζ).2 s hs (by linarith)).trans (le_of_eq ?_)
    congr 1
    ring
  obtain ⟨-, hHol, hPlane⟩ := hCamp q f R' hR'0 (by linarith) hf0 hfLipc
    (graph_eq_of_le hgraph (by linarith)) S' (CIII * (C₁₀ * t ^ 2)) (by positivity) hdecay
  have hsqA : Real.sqrt (CIII * (C₁₀ * t ^ 2)) = Real.sqrt (CIII * C₁₀) * t := by
    rw [← mul_assoc, Real.sqrt_mul (mul_nonneg hCIII hC₁₀0), Real.sqrt_sq ht0]
  refine ⟨fun z hz => ?_, fun x hx y hy => by rw [← hsqA]; exact hHol x hx y hy⟩
  have hzn : ‖z‖ < R' / 16 := mem_ball_zero_iff.1 hz
  have hz64 : z ∈ ball (0 : Rn n) (64 * R') := mem_ball_zero_iff.2 (by linarith)
  have hf1 : LipschitzOnWith 1 f (closedBall 0 (64 * R')) :=
    hfLip.weaken (Real.toNNReal_le_one.2 hL1)
  have hfz : ‖f z‖ ≤ ‖z‖ := by
    have := hf1.norm_sub_le (ball_subset_closedBall hz64) (mem_closedBall_self (by positivity))
    rwa [hf0, sub_zero, sub_zero, NNReal.coe_one, one_mul] at this
  have hF := norm_le_norm_graph q z (f z)
  have hwmem : q (EuclideanSpace.finAddEquivProd.symm (z, f z)) ∈
      V.supportInDomain ∩ closedBall 0 (R' / 2) :=
    ⟨graph_point_mem hgraph (ball_subset_closedBall hz64) (by linarith [hF.2]),
      mem_closedBall_zero_iff.2 (by linarith [hF.2])⟩
  have hb := (fderiv_bounds_of_lipschitzOn hL.le hfLip hLL₀ hz64).2
  have h1 := hGPA q (fderiv ℝ f z) hb
  rw [starProjection_congr (hPlane z hz)] at h1
  have h2 := (hS' _ hwmem).1
  have hsqB : Real.sqrt (CII * C₁₀) * t = Real.sqrt (CII * (C₁₀ * t ^ 2)) := by
    rw [← mul_assoc, Real.sqrt_mul (mul_nonneg hCII hC₁₀0), Real.sqrt_sq ht0]
  rw [hsqB]
  exact Real.sqrt_le_sqrt (h1.trans h2)

private theorem scaledC1AlphaNorm_le_of_bounds {n ℓ : ℕ} {p : ℝ} {f : Rn n → Rn ℓ} {δ₀ ρ R' t CR A₁ A₂ Cc : ℝ} (hδ₀ : 0 < δ₀) (hρ : 0 < ρ)
    (hR' : δ₀ * ρ = 256 * R') (ht0 : 0 ≤ t) (hCR : 0 ≤ CR) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hCc : 0 ≤ Cc) (hC1 : ContDiffOn ℝ 1 f (ball 0 (4 * R'))) (hDf0 : fderiv ℝ f 0 = 0)
    (hH : ∀ x ∈ ball (0 : Rn n) (4 * R'), ‖f x‖ ≤ CR * t * ‖x‖)
    (hDsup : ∀ z ∈ ball (0 : Rn n) (R' / 16),
      Real.sqrt ((fderiv ℝ f z).hilbertSchmidtInner (fderiv ℝ f z)) ≤ A₁ * t)
    (hHol : ∀ x ∈ ball (0 : Rn n) (R' / 16), ∀ y ∈ ball (0 : Rn n) (R' / 16),
      Real.sqrt ((fderiv ℝ f x - fderiv ℝ f y).hilbertSchmidtInner
        (fderiv ℝ f x - fderiv ℝ f y)) ≤ Cc * (A₂ * t) * (‖x - y‖ / R') ^ (1 - (n : ℝ) / p)) :
    ContDiffOn ℝ 1 f (closedBall 0 (δ₀ / 8192 * ρ)) ∧
      fderivWithin ℝ f (closedBall 0 (δ₀ / 8192 * ρ)) 0 = 0 ∧
      scaledC1AlphaNorm f (closedBall 0 (δ₀ / 8192 * ρ)) (1 - (n : ℝ) / p) ρ ≤
        ENNReal.ofReal ((CR * (δ₀ / 8192) + A₁ + Cc * A₂ * (256 / δ₀) ^ (1 - (n : ℝ) / p)) * t) := by
  have hR'0 : 0 < R' := by nlinarith [mul_pos hδ₀ hρ]
  have hγρ : δ₀ / 8192 * ρ = R' / 32 := by rw [div_mul_eq_mul_div, hR']; ring
  have hγρ0 : 0 < δ₀ / 8192 * ρ := by positivity
  have hB16 : closedBall (0 : Rn n) (δ₀ / 8192 * ρ) ⊆ ball 0 (R' / 16) := by
    rw [hγρ]; exact closedBall_subset_ball (by linarith)
  have hBR₃ : ball (0 : Rn n) (R' / 16) ⊆ ball 0 (4 * R') := ball_subset_ball (by linarith)
  have hdiffB : ∀ x ∈ closedBall (0 : Rn n) (δ₀ / 8192 * ρ), DifferentiableAt ℝ f x :=
    fun x hx => (hC1.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds (hBR₃ (hB16 hx)))
  have huniq : UniqueDiffOn ℝ (closedBall (0 : Rn n) (δ₀ / 8192 * ρ)) :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      (by rw [interior_closedBall _ hγρ0.ne']; exact ⟨0, mem_ball_self hγρ0⟩)
  have hfdw : ∀ x ∈ closedBall (0 : Rn n) (δ₀ / 8192 * ρ),
      fderivWithin ℝ f (closedBall 0 (δ₀ / 8192 * ρ)) x = fderiv ℝ f x :=
    fun x hx => (hdiffB x hx).fderivWithin (huniq x hx)
  refine ⟨hC1.mono (hB16.trans hBR₃), by rw [hfdw 0 (mem_closedBall_self hγρ0.le), hDf0], ?_⟩
  unfold scaledC1AlphaNorm
  rw [ENNReal.ofReal_rpow_of_pos hρ, ← ENNReal.ofReal_inv_of_pos hρ]
  have h1 : (⨆ x ∈ closedBall (0 : Rn n) (δ₀ / 8192 * ρ), ‖f x‖ₑ) ≤
      ENNReal.ofReal (CR * t * (δ₀ / 8192 * ρ)) := by
    refine iSup₂_le fun x hx => ?_
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((hH x (hBR₃ (hB16 hx))).trans ?_)
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx) (by positivity)
  have h2 : (⨆ x ∈ closedBall (0 : Rn n) (δ₀ / 8192 * ρ),
      ENNReal.ofReal (Real.sqrt
        ((fderivWithin ℝ f (closedBall 0 (δ₀ / 8192 * ρ)) x).hilbertSchmidtInner
          (fderivWithin ℝ f (closedBall 0 (δ₀ / 8192 * ρ)) x)))) ≤ ENNReal.ofReal (A₁ * t) := by
    refine iSup₂_le fun x hx => ?_
    rw [hfdw x hx]
    exact ENNReal.ofReal_le_ofReal (hDsup x (hB16 hx))
  have h3 : (⨆ x ∈ closedBall (0 : Rn n) (δ₀ / 8192 * ρ),
      ⨆ y ∈ closedBall (0 : Rn n) (δ₀ / 8192 * ρ), ⨆ (_ : x ≠ y),
        ENNReal.ofReal (Real.sqrt
          ((fderivWithin ℝ f (closedBall 0 (δ₀ / 8192 * ρ)) x -
              fderivWithin ℝ f (closedBall 0 (δ₀ / 8192 * ρ)) y).hilbertSchmidtInner
            (fderivWithin ℝ f (closedBall 0 (δ₀ / 8192 * ρ)) x -
              fderivWithin ℝ f (closedBall 0 (δ₀ / 8192 * ρ)) y)) /
          ‖x - y‖ ^ (1 - (n : ℝ) / p))) ≤
      ENNReal.ofReal (Cc * (A₂ * t) / R' ^ (1 - (n : ℝ) / p)) := by
    refine iSup₂_le fun x hx => iSup₂_le fun y hy => iSup_le fun hxy => ?_
    rw [hfdw x hx, hfdw y hy]
    apply ENNReal.ofReal_le_ofReal
    have hd : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have hdα : 0 < ‖x - y‖ ^ (1 - (n : ℝ) / p) := Real.rpow_pos_of_pos hd _
    have hR'α : 0 < R' ^ (1 - (n : ℝ) / p) := Real.rpow_pos_of_pos hR'0 _
    rw [div_le_div_iff₀ hdα hR'α]
    have h := hHol x (hB16 hx) y (hB16 hy)
    rw [Real.div_rpow (norm_nonneg _) hR'0.le] at h
    calc Real.sqrt ((fderiv ℝ f x - fderiv ℝ f y).hilbertSchmidtInner
          (fderiv ℝ f x - fderiv ℝ f y)) * R' ^ (1 - (n : ℝ) / p)
        ≤ Cc * (A₂ * t) * (‖x - y‖ ^ (1 - (n : ℝ) / p) / R' ^ (1 - (n : ℝ) / p)) *
            R' ^ (1 - (n : ℝ) / p) := mul_le_mul_of_nonneg_right h hR'α.le
      _ = Cc * (A₂ * t) * ‖x - y‖ ^ (1 - (n : ℝ) / p) := by field_simp
  have hρR'α : ρ ^ (1 - (n : ℝ) / p) / R' ^ (1 - (n : ℝ) / p) =
      (256 / δ₀) ^ (1 - (n : ℝ) / p) := by
    rw [← Real.div_rpow hρ.le hR'0.le]
    congr 1
    field_simp
    linarith
  refine (add_le_add (add_le_add (mul_le_mul_right h1 _) h2) (mul_le_mul_right h3 _)).trans
    (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  have e1 : ρ ^ (1 - (n : ℝ) / p) * (Cc * (A₂ * t) / R' ^ (1 - (n : ℝ) / p)) =
      Cc * A₂ * (256 / δ₀) ^ (1 - (n : ℝ) / p) * t := by
    rw [← hρR'α]; ring
  have e2 : ρ⁻¹ * (CR * t * (δ₀ / 8192 * ρ)) = CR * (δ₀ / 8192) * t := by
    field_simp
  rw [e1, e2]
  ring

private theorem allardHypotheses_mono {n ℓ : ℕ} {U : Set (Amb n ℓ)} {V : Varifold n U}
    {H : Amb n ℓ → Amb n ℓ} {p δ δ₀ ρ : ℝ} (hyp : V.allardHypotheses H p δ ρ)
    (hδδ₀ : δ ≤ δ₀) : V.allardHypotheses H p δ₀ ρ := by
  obtain ⟨hρ, hH, hM, h0, hBU, hmass, hK⟩ := hyp
  refine ⟨hρ, hH, hM, h0, hBU, hmass.trans (ENNReal.ofReal_le_ofReal ?_),
    hK.trans (ENNReal.ofReal_le_ofReal hδδ₀)⟩
  have hω := (euclideanUnitBallVolume_pos n).le
  have : 0 ≤ euclideanUnitBallVolume n * ρ ^ n := by positivity
  nlinarith

private theorem rpow_bounds (n : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 < x ^ (1 / (2 * (n : ℝ) + 2)) ∧ x ^ (1 / (2 * (n : ℝ) + 2)) ≤ 1 ∧
      x ≤ x ^ (1 / (2 * (n : ℝ) + 2)) ∧ x ≤ (x ^ (1 / (2 * (n : ℝ) + 2))) ^ 2 := by
  have ha0 : 0 < 1 / (2 * (n : ℝ) + 2) := by positivity
  have ha1 : 2 * (1 / (2 * (n : ℝ) + 2)) ≤ 1 := by
    rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  refine ⟨Real.rpow_pos_of_pos hx0 _, Real.rpow_le_one hx0.le hx1 ha0.le, ?_, ?_⟩
  · calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (1 / (2 * (n : ℝ) + 2)) :=
          Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)
  · calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (1 / (2 * (n : ℝ) + 2) * 2) :=
          Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)
      _ = (x ^ (1 / (2 * (n : ℝ) + 2))) ^ 2 := by rw [Real.rpow_mul hx0.le, Real.rpow_two]

private theorem exists_small_scale {β L C₂ C₃ : ℝ} (hβ0 : 0 < β) (hL0 : 0 < L) (hC₂1 : 1 ≤ C₂)
    (hC₃0 : 0 ≤ C₃) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ β * L ∧ C₃ * (C₂ * ε ^ 2) ≤ β ^ 2 * L ^ 2 ∧
      C₂ * ε ^ 2 ≤ 1 := by
  have hD : 1 ≤ C₃ * C₂ + C₂ + 1 := by
    have := mul_nonneg hC₃0 (by linarith : (0 : ℝ) ≤ C₂)
    linarith
  have hm0 : 0 < min 1 (β * L) := lt_min one_pos (mul_pos hβ0 hL0)
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = min 1 (β * L) / (C₃ * C₂ + C₂ + 1) := ⟨_, rfl⟩
  have hεD : e * (C₃ * C₂ + C₂ + 1) = min 1 (β * L) := by
    rw [he]; field_simp
  have hεm : e ≤ min 1 (β * L) := by rw [he]; exact div_le_self hm0.le hD
  have he0 : 0 < e := by rw [he]; exact div_pos hm0 (by linarith)
  have he1 : e ≤ 1 := hεm.trans (min_le_left _ _)
  have heβ : e ≤ β * L := hεm.trans (min_le_right _ _)
  refine ⟨e, he0, he1, heβ, ?_, ?_⟩
  · have h := mul_nonneg (by linarith : (0 : ℝ) ≤ C₂ + 1) (sq_nonneg e)
    calc C₃ * (C₂ * e ^ 2) ≤ C₃ * (C₂ * e ^ 2) + (C₂ + 1) * e ^ 2 := le_add_of_nonneg_right h
      _ = (e * (C₃ * C₂ + C₂ + 1)) * e := by ring
      _ = min 1 (β * L) * e := by rw [hεD]
      _ ≤ (β * L) * (β * L) := mul_le_mul (min_le_right _ _) heβ he0.le (by positivity)
      _ = β ^ 2 * L ^ 2 := by ring
  · have h := mul_nonneg (add_nonneg (mul_nonneg hC₃0 (by linarith : (0 : ℝ) ≤ C₂)) zero_le_one)
      (sq_nonneg e)
    calc C₂ * e ^ 2 ≤ C₂ * e ^ 2 + (C₃ * C₂ + 1) * e ^ 2 := le_add_of_nonneg_right h
      _ = (e * (C₃ * C₂ + C₂ + 1)) * e := by ring
      _ = min 1 (β * L) * e := by rw [hεD]
      _ ≤ 1 * 1 := mul_le_mul (min_le_left _ _) he1 he0.le zero_le_one
      _ = 1 := one_mul 1

private theorem allard_regularity_instance {n ℓ : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : (n : ℝ) < p)
    (hα : 0 < 1 - (n : ℝ) / p) {U : Set (Amb n ℓ)} {V : Varifold n U} {H : Amb n ℓ → Amb n ℓ}
    {δ δ₀ ρ t₀ CA CII CIII C₀ C₂ K β L Lc L₀ Cc Bc CR C₉ C₁₀ : ℝ}
    (hδ : 0 < δ) (hδδ₀ : δ ≤ δ₀) (hδ₀ : 0 < δ₀) (hδ₀4 : δ₀ ≤ 1 / 4)
    (ht₀ : t₀ = δ₀ ^ (1 / (2 * (n : ℝ) + 2))) (hδ₀t₀ : δ₀ ≤ t₀) (hδ₀t₀2 : δ₀ ≤ t₀ ^ 2)
    (hCA : 0 < CA) (hCII : 0 ≤ CII) (hCIII : 0 ≤ CIII) (hC₀ : C₀ * δ₀ ≤ 1)
    (hC₂ : C₂ = 2 ^ n * (2 ^ n * (CA * (CA + 1)) ^ 2) + 1)
    (hK : K = 2 * CA + 2 * Real.sqrt (CII * C₂))
    (hC₃ : (2 * CIII + 16 * euclideanUnitBallVolume n * CII) * (C₂ * t₀ ^ 2) ≤ β ^ 2 * L ^ 2)
    (hE1 : C₂ * t₀ ^ 2 ≤ 1) (hL : 0 < L) (hLLc : L ≤ Lc) (hLc : Lc ≤ 1 / 4)
    (hLL₀ : Real.sqrt n * L ≤ L₀) (hCc : 0 ≤ Cc) (hCR : 0 ≤ CR)
    (hC₉ : C₉ = 8 * 2 ^ n * regularityCL₁ * CR ^ 2 * euclideanUnitBallVolume n +
      4 * regularityCL₂ * CR * (2 * euclideanUnitBallVolume n + 1) * (256 / δ₀) ^ n *
        (δ₀ / 256))
    (hC₁₀ : C₁₀ = C₉ + δ₀⁻¹)
    (hyp : V.allardHypotheses H p δ ρ) (hyp₀ : V.allardHypotheses H p δ₀ ρ)
    (hAffT : ∃ T : Grassmannian n (Amb n ℓ),
      ENNReal.ofReal (CA⁻¹ * Real.sqrt (((2 * δ₀ * ρ) ^ n)⁻¹ *
          ∫ z in closedBall (0 : Amb n ℓ) (2 * δ₀ * ρ / 2) ×ˢ
              (univ : Set (Grassmannian n (Amb n ℓ))),
            (z.2.starProjection - T.starProjection).hilbertSchmidtInner
              (z.2.starProjection - T.starProjection) ∂V.toMeasure)) ≤
        ENNReal.ofReal (2 * δ₀ * ρ)⁻¹ * V.heightSup 0 (2 * δ₀ * ρ) T +
          V.scaledLpNorm H p 0 (2 * δ₀ * ρ) ∧
      ENNReal.ofReal (2 * δ₀ * ρ)⁻¹ * V.heightSup 0 (2 * δ₀ * ρ) T ≤
        ENNReal.ofReal (CA * δ₀ ^ (1 / (2 * (n : ℝ) + 2))))
    (hdec : ∀ ξ ∈ V.supportInDomain ∩ closedBall 0 (δ₀ * ρ), ∀ σ : ℝ, 0 < σ →
      σ ≤ δ₀ * ρ / 2 → ∀ S₀ : Grassmannian n (Amb n ℓ), ∃ S : Grassmannian n (Amb n ℓ),
        ENNReal.ofReal ((S.starProjection - S₀.starProjection).hilbertSchmidtInner
            (S.starProjection - S₀.starProjection)) ≤
          ENNReal.ofReal CII * V.tiltExcessStar H p δ₀ ξ σ S₀ ∧
        ∀ s : ℝ, 0 < s → s ≤ σ →
          V.tiltExcess ξ s S ≤
            ENNReal.ofReal (CIII * (s / σ) ^ (2 * (1 - (n : ℝ) / p))) *
              V.tiltExcessStar H p δ₀ ξ σ S₀)
    (hdens0 : ∀ y : Amb n ℓ, ‖y‖ ≤ 3 * δ₀ * ρ → ∀ s : ℝ, 0 < s → s ≤ ρ / 2 →
      V.weight (closedBall y s) ≤
        ENNReal.ofReal ((1 + C₀ * δ₀) * (euclideanUnitBallVolume n * s ^ n)))
    (hLGq : ∀ q : Amb n ℓ ≃ₗᵢ[ℝ] Amb n ℓ,
      (∀ x ∈ V.supportInDomain ∩ closedBall 0 (2 * (δ₀ * ρ)),
        infDist x (rotatedPlane q : Set (Amb n ℓ)) ≤
          K * δ₀ ^ (1 / (2 * (n : ℝ) + 2)) * (δ₀ * ρ)) →
      (∀ ξ ∈ V.supportInDomain ∩ closedBall 0 (δ₀ * ρ / 2), ∀ σ : ℝ, 0 < σ →
        σ ≤ δ₀ * ρ / 2 → V.tiltExcess ξ σ ⟨rotatedPlane q, finrank_rotatedPlane q⟩ ≤
          ENNReal.ofReal (β ^ 2 * L ^ 2)) →
      ∃ f : Rn n → Rn ℓ, LipschitzOnWith (Real.toNNReal L) f (closedBall 0 (δ₀ * ρ / 4)) ∧
        (∀ x ∈ closedBall (0 : Rn n) (δ₀ * ρ / 4),
          ‖f x‖ ≤ K * δ₀ ^ (1 / (2 * (n : ℝ) + 2)) * (δ₀ * ρ)) ∧
        V.supportInDomain ∩ closedBall 0 (δ₀ * ρ / 4) =
          q '' graphOver f (closedBall 0 (δ₀ * ρ / 4)) ∩ closedBall 0 (δ₀ * ρ / 4))
    (hCampV : ∀ (q : Amb n ℓ ≃ₗᵢ[ℝ] Amb n ℓ) (f : Rn n → Rn ℓ) (R : ℝ), 0 < R → R ≤ ρ →
      f 0 = 0 → LipschitzOnWith (Real.toNNReal Lc) f (closedBall 0 R) →
      V.supportInDomain ∩ closedBall 0 R = q '' graphOver f (closedBall 0 R) ∩ closedBall 0 R →
      ∀ (S : Amb n ℓ → Grassmannian n (Amb n ℓ)) (A : ℝ), 0 ≤ A →
        (∀ ζ ∈ V.supportInDomain ∩ closedBall 0 (R / 2), ∀ s : ℝ, 0 < s → s ≤ R / 2 →
          V.tiltExcess ζ s (S ζ) ≤ ENNReal.ofReal (A * (s / R) ^ (2 * (1 - n / p)))) →
        ContDiffOn ℝ 1 f (ball 0 (R / 16)) ∧
          (∀ x ∈ ball (0 : Rn n) (R / 16), ∀ y ∈ ball (0 : Rn n) (R / 16),
            Real.sqrt ((fderiv ℝ f x - fderiv ℝ f y).hilbertSchmidtInner
              (fderiv ℝ f x - fderiv ℝ f y)) ≤ Cc * Real.sqrt A * (‖x - y‖ / R) ^ (1 - n / p)) ∧
          ∀ z ∈ ball (0 : Rn n) (R / 16),
            Submodule.span ℝ (Set.range fun v =>
              q (EuclideanSpace.finAddEquivProd.symm (v, fderiv ℝ f z v))) =
              (S (q (EuclideanSpace.finAddEquivProd.symm (z, f z)))).toSubmodule)
    (hGPA : ∀ (q : Amb n ℓ ≃ₗᵢ[ℝ] Amb n ℓ) (A : Rn n →L[ℝ] Rn ℓ),
      Real.sqrt (A.hilbertSchmidtInner A) ≤ L₀ →
        A.hilbertSchmidtInner A ≤
          ((Submodule.span ℝ (Set.range fun v =>
              q (EuclideanSpace.finAddEquivProd.symm (v, A v)))).starProjection -
            (rotatedPlane q).starProjection).hilbertSchmidtInner
            ((Submodule.span ℝ (Set.range fun v =>
              q (EuclideanSpace.finAddEquivProd.symm (v, A v)))).starProjection -
            (rotatedPlane q).starProjection))
    (hcone : ∫⁻ z in ball (0 : Amb n ℓ) ρ ×ˢ (univ : Set (Grassmannian n (Amb n ℓ))),
        ENNReal.ofReal (‖z.1 - z.2.starProjection z.1‖ ^ 2 / ‖z.1‖ ^ (n + 2)) ∂V.toMeasure ≤
      ENNReal.ofReal (Bc * δ))
    (hRad : ∀ (f : Rn n → Rn ℓ) (R δ : ℝ), 0 < R → 0 < δ → δ ≤ 1 → f 0 = 0 →
      ContDiffOn ℝ 1 f (ball 0 R) → LipschitzOnWith 1 f (ball 0 R) →
      (∀ x ∈ ball (0 : Rn n) R,
        Real.sqrt ((fderiv ℝ f x).hilbertSchmidtInner (fderiv ℝ f x)) ≤
          Cc * Real.sqrt CIII * (‖x‖ / R) ^ (1 - (n : ℝ) / p)) →
      ∫⁻ x in ball (0 : Rn n) R,
          ENNReal.ofReal (‖f x - fderiv ℝ f x x‖ ^ 2 / ‖x‖ ^ (n + 2)) ≤
        ENNReal.ofReal (2 ^ (n + 4) * Bc * δ) →
      ∀ x ∈ ball (0 : Rn n) R, ‖f x‖ ≤ CR * δ ^ (1 / (2 * (n : ℝ) + 2)) * ‖x‖) :
    ∃ (q : Amb n ℓ ≃ₗᵢ[ℝ] Amb n ℓ) (u : Rn n → Rn ℓ),
      ContDiffOn ℝ 1 u (closedBall 0 (δ₀ / 8192 * ρ)) ∧ u 0 = 0 ∧
      fderivWithin ℝ u (closedBall 0 (δ₀ / 8192 * ρ)) 0 = 0 ∧
      V.supportInDomain ∩ closedBall 0 (δ₀ / 8192 * ρ) =
        q '' graphOver u (closedBall 0 (δ₀ / 8192 * ρ)) ∩ closedBall 0 (δ₀ / 8192 * ρ) ∧
      scaledC1AlphaNorm u (closedBall 0 (δ₀ / 8192 * ρ)) (1 - (n : ℝ) / p) ρ ≤
        ENNReal.ofReal ((CR * (δ₀ / 8192) + Real.sqrt (CII * C₁₀) +
          Cc * Real.sqrt (CIII * C₁₀) * (256 / δ₀) ^ (1 - (n : ℝ) / p)) *
            δ ^ (1 / (2 * (n : ℝ) + 2))) := by
  have hρ : 0 < ρ := hyp.1
  have hδ1 : δ ≤ 1 := by linarith
  have hp1 : 1 ≤ p := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  obtain ⟨M, θ, hVM, -⟩ := hyp.2.2.1
  obtain ⟨P, hP, -, hVP⟩ := hVM.exists_aemeasurable_toMeasure_eq_map
  obtain ⟨q, S, f, hSdec, hSq, hfLip, hgraph⟩ := allard_lipschitz_graph hp hα hP hVP hδ₀ hδ₀4
    hρ ht₀ hδ₀t₀ hδ₀t₀2 hCA hCII hCIII hC₀ hC₂ hK hC₃ hyp₀ hAffT hdec hdens0 hLGq
  obtain ⟨hf0, hC1, hDb, hDf0⟩ := allard_campanato_first hα hδ₀ hδ₀4 hρ hCIII
    (mul_nonneg hC₂0 (sq_nonneg t₀)) hE1 hL hLLc hLL₀ hCc hyp.2.2.2.1 q S f hSdec hSq hfLip
    hgraph hCampV hGPA
  obtain ⟨R', hR'⟩ : ∃ R' : ℝ, δ₀ * ρ = 256 * R' := ⟨δ₀ * ρ / 256, by ring⟩
  have hR'0 : 0 < R' := by nlinarith [mul_pos hδ₀ hρ]
  have hR'ρ : 64 * R' ≤ ρ := by nlinarith
  rw [show δ₀ * ρ / 4 = 64 * R' by linarith] at hfLip hgraph
  rw [show δ₀ * ρ / 4 / 16 = 4 * R' by linarith] at hC1 hDb
  have hHf := allard_radial_height hn hp hδ hδ1 hyp₀ q (by positivity) hR'ρ (by positivity)
    (by linarith) hL (by linarith) hf0 hfLip hgraph hC1 hDb hcone hRad
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = δ ^ (1 / (2 * (n : ℝ) + 2)) := ⟨_, rfl⟩
  obtain ⟨ht0, -, hδt, -⟩ := rpow_bounds n hδ hδ1
  rw [← ht] at hHf ht0 hδt
  have hHint : IntegrableOn H (closedBall 0 ρ) V.weight :=
    hyp.2.1.1.integrableOn_compact_subset hyp.2.2.2.2.1 (isCompact_closedBall _ _)
  have hHb := integral_norm_meanCurvature_le hp hp1 hδ hδ1 hyp
  have htiltA : ∀ ζ ∈ V.supportInDomain ∩ closedBall 0 (R' / 2),
      tiltReal V P ζ R' ⟨rotatedPlane q, finrank_rotatedPlane q⟩ ≤ C₉ * t ^ 2 := by
    intro ζ hζ
    rw [hC₉]
    exact tiltReal_le_of_graph_height hp hP hVP hδt ht0.le hδ₀ hδ₀4 hρ hR' hCR hC₀ hyp.2.1
      hyp.2.2.2.2.1 hHint hHb hdens0 q hgraph hHf hζ
  have hC₉0 : 0 ≤ C₉ := by
    rw [hC₉]
    have := regularityCL₁_nonneg
    have := regularityCL₂_nonneg
    have := (euclideanUnitBallVolume_pos n).le
    positivity
  obtain ⟨hDsup, hHol2⟩ := allard_rate_data hp hP hVP hδ hδt hδ₀ hρ hR' hR'ρ hC₉0 hC₁₀ hCII
    hCIII hL hLLc hLL₀ (by linarith) hyp.2.2.2.2.1 hyp.2.2.2.2.2.2 q hf0 hfLip hgraph htiltA
    hdec hCampV hGPA
  obtain ⟨hC1B, hfdw0, hnorm⟩ := scaledC1AlphaNorm_le_of_bounds (p := p) hδ₀ hρ hR' ht0.le hCR
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hCc hC1 hDf0 hHf hDsup hHol2
  have hγρ : δ₀ / 8192 * ρ ≤ 64 * R' := by
    have : δ₀ / 8192 * ρ = R' / 32 := by rw [div_mul_eq_mul_div, hR']; ring
    linarith
  refine ⟨q, f, hC1B, hf0, hfdw0, graph_eq_of_le hgraph hγρ, ?_⟩
  rw [← ht]
  exact hnorm

theorem allard_regularity {n ℓ : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : (n : ℝ) < p) :
    ∃ δ₀ γ C : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ 0 < γ ∧ γ < 1 ∧
      ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U)
        (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (δ ρ : ℝ),
        0 < δ → δ ≤ δ₀ → V.allardHypotheses H p δ ρ →
        ∃ (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
          (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)),
          ContDiffOn ℝ 1 u (closedBall 0 (γ * ρ)) ∧ u 0 = 0 ∧
          fderivWithin ℝ u (closedBall 0 (γ * ρ)) 0 = 0 ∧
          V.supportInDomain ∩ closedBall 0 (γ * ρ) =
            q '' graphOver u (closedBall 0 (γ * ρ)) ∩ closedBall 0 (γ * ρ) ∧
          scaledC1AlphaNorm u (closedBall 0 (γ * ρ)) (1 - (n : ℝ) / p) ρ ≤
            ENNReal.ofReal (C * δ ^ (1 / (2 * (n : ℝ) + 2))) := by
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg n) hp
  have hα : 0 < 1 - (n : ℝ) / p := by rw [sub_pos, div_lt_one hp0]; exact hp
  have hpn : 0 < p - n := sub_pos.2 hp
  have hω := euclideanUnitBallVolume_pos n
  obtain ⟨CA, hCA, hAff⟩ := affine_approximation (ℓ := ℓ) hn hp
  obtain ⟨β, hβ0, -, hLGC⟩ := support_eq_rotated_graphOver_of_small_tiltExcess (ℓ := ℓ) hn hp
  obtain ⟨δI, CII, CIII, hδI, hCII, hCIII, hIter⟩ :=
    exists_tiltExcess_decay_plane (ℓ := ℓ) hn hp
  obtain ⟨C₀, δP, hC₀, hδP, -, hC₀δP, hDens⟩ :=
    density_and_multiplicity_bounds_of_allardHypotheses ℓ hn hp
  obtain ⟨Lc, Cc, hLc0, hLc4, hCc, hCamp⟩ := graph_c1_holder_of_tiltExcess_decay (ℓ := ℓ) hn hp
  obtain ⟨L₀, hL₀, -, -, hGPA⟩ := exists_starProjection_graph_bilipschitz n ℓ
  obtain ⟨L, hL0, hLLc, hLL₀⟩ : ∃ L : ℝ, 0 < L ∧ L ≤ Lc ∧ Real.sqrt n * L ≤ L₀ := by
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    refine ⟨min Lc (L₀ / Real.sqrt n), lt_min hLc0 (div_pos hL₀ hsn), min_le_left _ _, ?_⟩
    calc Real.sqrt n * min Lc (L₀ / Real.sqrt n) ≤ Real.sqrt n * (L₀ / Real.sqrt n) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hsn.le
      _ = L₀ := by field_simp
  obtain ⟨Bc, hBc⟩ : ∃ Bc : ℝ, Bc = 3 * (euclideanUnitBallVolume n * (4 * (4 * p / (p - n)) + 1) +
      4 * p / (p - n)) := ⟨_, rfl⟩
  have hBc0 : 0 ≤ Bc := by rw [hBc]; positivity
  obtain ⟨CR, hCR, hRad⟩ := norm_le_of_radial_derivative_energy (ℓ := ℓ) hn hα
    (mul_nonneg hCc (Real.sqrt_nonneg CIII))
    (mul_nonneg (by positivity) hBc0 : (0 : ℝ) ≤ 2 ^ (n + 4) * Bc)
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = 2 ^ n * (2 ^ n * (CA * (CA + 1)) ^ 2) + 1 := ⟨_, rfl⟩
  have hC₂1 : 1 ≤ C₂ := by
    have : 0 ≤ 2 ^ n * (2 ^ n * (CA * (CA + 1)) ^ 2) := by positivity
    linarith
  have hC₃0 : 0 ≤ 2 * CIII + 16 * euclideanUnitBallVolume n * CII := by positivity
  obtain ⟨ε, hε0, -, hεβL, hεC₃, hεC₂⟩ := exists_small_scale hβ0 hL0 hC₂1 hC₃0
  obtain ⟨δ₀, hδ₀0, hδ₀4, hδ₀P, hδ₀I, hδ₀ε, hδ₀κ⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧
      δ₀ ≤ δP ∧ δ₀ ≤ δI ∧ δ₀ ≤ ε ^ (2 * n + 2) ∧ δ₀ ≤ (p - n) / (4 * p) := by
    refine ⟨min (min (1 / 4) δP) (min δI (min (ε ^ (2 * n + 2)) ((p - n) / (4 * p)))),
      by positivity, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [min_le_iff, le_refl, true_or, or_true]
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = δ₀ ^ (1 / (2 * (n : ℝ) + 2)) := ⟨_, rfl⟩
  obtain ⟨ht₀0, -, hδ₀t₀, hδ₀t₀2⟩ := rpow_bounds n hδ₀0 (by linarith)
  rw [← ht₀] at ht₀0 hδ₀t₀ hδ₀t₀2
  have ht₀ε : t₀ ≤ ε := by
    have h1 : t₀ ≤ (ε ^ (2 * n + 2)) ^ (1 / (2 * (n : ℝ) + 2)) := by
      rw [ht₀]; exact Real.rpow_le_rpow hδ₀0.le hδ₀ε (by positivity)
    have h2 : (ε ^ (2 * n + 2)) ^ (1 / (2 * (n : ℝ) + 2)) = ε := by
      have : (1 / (2 * (n : ℝ) + 2)) = ((2 * n + 2 : ℕ) : ℝ)⁻¹ := by push_cast; ring
      rw [this, Real.pow_rpow_inv_natCast hε0.le (by omega)]
    rwa [h2] at h1
  have hδ₀β : δ₀ ≤ (β * L) ^ (2 * n + 2) := hδ₀ε.trans (pow_le_pow_left₀ hε0.le hεβL _)
  have ht₀sq : t₀ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ ht₀0.le ht₀ε 2
  have hE1 : C₂ * t₀ ^ 2 ≤ 1 := (mul_le_mul_of_nonneg_left ht₀sq (by linarith)).trans hεC₂
  have hC₃ : (2 * CIII + 16 * euclideanUnitBallVolume n * CII) * (C₂ * t₀ ^ 2) ≤
      β ^ 2 * L ^ 2 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht₀sq (by linarith)) hC₃0).trans hεC₃
  have hC₀δ₀ : C₀ * δ₀ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hδ₀P hC₀.le]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * CA + 2 * Real.sqrt (CII * C₂) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨C₉, hC₉⟩ : ∃ C₉ : ℝ, C₉ = 8 * 2 ^ n * regularityCL₁ * CR ^ 2 * euclideanUnitBallVolume n +
      4 * regularityCL₂ * CR * (2 * euclideanUnitBallVolume n + 1) * (256 / δ₀) ^ n *
        (δ₀ / 256) := ⟨_, rfl⟩
  obtain ⟨C₁₀, hC₁₀⟩ : ∃ C₁₀ : ℝ, C₁₀ = C₉ + δ₀⁻¹ := ⟨_, rfl⟩
  refine ⟨δ₀, δ₀ / 8192, CR * (δ₀ / 8192) + Real.sqrt (CII * C₁₀) +
      Cc * Real.sqrt (CIII * C₁₀) * (256 / δ₀) ^ (1 - (n : ℝ) / p), hδ₀0, by linarith,
    by positivity, by linarith, ?_⟩
  intro U V H δ ρ hδ hδδ₀ hyp
  have hyp₀ := allardHypotheses_mono hyp hδδ₀
  have hδ1 : δ ≤ 1 := by linarith
  have hδκ : δ ≤ (p - n) / (4 * p) := hδδ₀.trans hδ₀κ
  have hρ : 0 < ρ := hyp.1
  have h0 : (0 : Amb n ℓ) ∈ V.supportInDomain ∩ closedBall 0 (δ₀ * ρ) :=
    ⟨hyp.2.2.2.1, mem_closedBall_self (by positivity)⟩
  have hcone : ∫⁻ z in ball (0 : Amb n ℓ) ρ ×ˢ (univ : Set (Grassmannian n (Amb n ℓ))),
      ENNReal.ofReal (‖z.1 - z.2.starProjection z.1‖ ^ 2 / ‖z.1‖ ^ (n + 2)) ∂V.toMeasure ≤
      ENNReal.ofReal (Bc * δ) := by
    rw [hBc]
    exact (monotonicity_bounds_of_allardBounds hn hp V H δ ρ hδ hδκ hyp).2.2.trans
      (ENNReal.ofReal_le_ofReal (exp_mul_le_of_small hp hδ hδ1 hδκ))
  exact allard_regularity_instance hn hp hα hδ hδδ₀ hδ₀0 hδ₀4 ht₀ hδ₀t₀ hδ₀t₀2 hCA hCII.le
    hCIII.le hC₀δ₀ hC₂ hK hC₃ hE1 hL0 hLLc hLc4 hLL₀ hCc hCR hC₉ hC₁₀ hyp hyp₀
    (hAff U V H δ₀ ρ hδ₀0 hδ₀4 hyp₀ 0 h0 (2 * δ₀ * ρ) (by positivity) le_rfl)
    (hIter V H δ₀ ρ hδ₀0 hδ₀I hyp₀) (hDens U V H δ₀ ρ hδ₀0 hδ₀P hyp₀).1
    (hLGC L K hL0 (by linarith) hK0 U V H δ₀ ρ hδ₀0 hδ₀β hyp₀) (hCamp U V H δ₀ ρ hyp₀) hGPA
    hcone hRad

end DifferentialGeometry.Analysis.GeometricMeasure.Allard

end
