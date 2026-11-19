/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Allard.RegularPointsDense
public import DifferentialGeometry.Analysis.GeometricMeasure.Allard.TiltExcessDecayAtOrigin

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.Allard

open Varifold
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

private theorem setLIntegral_map_embedding {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (e : α → β) (he : MeasurableEmbedding e) (μ : Measure α)
    (s : Set β) (hs : MeasurableSet s) (F : β → ℝ≥0∞) :
    ∫⁻ y in s, F y ∂(μ.map e) = ∫⁻ x in e ⁻¹' s, F (e x) ∂μ := by
  rw [show ∫⁻ y in s, F y ∂(μ.map e) = ∫⁻ y, F y ∂((μ.map e).restrict s) from rfl]
  rw [Measure.restrict_map he.measurable hs]
  exact he.lintegral_map F

theorem translate_tiltExcess_and_scaledLpNorm {n ℓ : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (V : Varifold n U) (ξ : EuclideanSpace ℝ (Fin (n + ℓ))) :
    (V.translate (-ξ)).weight = V.weight.map (fun y => y + -ξ) ∧
    (V.translate (-ξ)).supportInDomain = (fun y => y + -ξ) '' V.supportInDomain ∧
    (∀ H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)),
      V.hasMeanCurvature H →
        (V.translate (-ξ)).hasMeanCurvature (fun y => H (y + ξ))) ∧
    (∀ (z : EuclideanSpace ℝ (Fin (n + ℓ))) (s : ℝ)
      (T : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))),
      (V.translate (-ξ)).tiltExcess z s T = V.tiltExcess (z + ξ) s T) ∧
    (∀ (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)))
      (p : ℝ) (z : EuclideanSpace ℝ (Fin (n + ℓ))) (s : ℝ),
      (V.translate (-ξ)).scaledLpNorm (fun y => H (y + ξ)) p z s =
        V.scaledLpNorm H p (z + ξ) s) := by
  refine ⟨translate_weight V (-ξ), translate_supportInDomain V (-ξ), ?_, ?_, ?_⟩
  · intro H hH
    simpa only [sub_neg_eq_add, add_comm] using hH.translate (-ξ)
  · intro z s T
    unfold Varifold.tiltExcess
    rw [show (V.translate (-ξ)).toMeasure =
        V.toMeasure.map (translatePointMap (n := n) (-ξ)) from rfl]
    let F : EuclideanSpace ℝ (Fin (n + ℓ)) ×
        Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))) → ℝ≥0∞ := fun w =>
      ENNReal.ofReal ((w.2.starProjection - T.starProjection).hilbertSchmidtInner
        (w.2.starProjection - T.starProjection))
    let g := translatePointMap (n := n) (-ξ)
    have he : MeasurableEmbedding g :=
      (measurableEmbedding_addRight (-ξ)).prodMap MeasurableEmbedding.id
    have hpre : g ⁻¹' (closedBall z s ×ˢ (univ : Set (Grassmannian n
        (EuclideanSpace ℝ (Fin (n + ℓ)))))) =
        closedBall (z + ξ) s ×ˢ (univ : Set (Grassmannian n
          (EuclideanSpace ℝ (Fin (n + ℓ))))) := by
      ext y
      simp only [g, translatePointMap, mem_preimage, mem_prod, mem_univ, and_true]
      rw [mem_closedBall, mem_closedBall, dist_eq_norm, dist_eq_norm]
      abel_nf
    have hInt := setLIntegral_map_embedding g he V.toMeasure
      (closedBall z s ×ˢ (univ : Set (Grassmannian n
        (EuclideanSpace ℝ (Fin (n + ℓ)))))) (measurableSet_closedBall.prod MeasurableSet.univ) F
    rw [hInt, hpre]
    congr 1
  · intro H p z s
    unfold Varifold.scaledLpNorm
    rw [translate_weight V (-ξ)]
    let F : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ≥0∞ := fun x => ‖H x‖ₑ ^ p
    let g : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)) :=
      fun y => y + -ξ
    have he : MeasurableEmbedding g := measurableEmbedding_addRight (-ξ)
    have hpre : g ⁻¹' closedBall z s = closedBall (z + ξ) s := by
      ext y
      simp only [g, mem_preimage, mem_closedBall, dist_eq_norm]
      abel_nf
    have hInt := setLIntegral_map_embedding g he V.weight (closedBall z s)
      measurableSet_closedBall (fun x => ‖(fun y => H (y + ξ)) x‖ₑ ^ p)
    rw [hInt, hpre]
    congr 2
    exact setLIntegral_congr_fun (μ := V.weight) measurableSet_closedBall fun x _ => by
      simp only [g]
      have hx : x + -ξ + ξ = x := by abel_nf
      rw [hx]

private theorem scaledLpNorm_le_of_subset {n ℓ : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} (V : Varifold n U)
    (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) {p : ℝ}
    {z w : EuclideanSpace ℝ (Fin (n + ℓ))} {s t : ℝ}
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

theorem tilt_excess_decay {n ℓ : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : (n : ℝ) < p) :
    ∃ η δ₀ : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧
      ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (_hU : IsOpen U)
        (V : Varifold n U)
        (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)))
        (δ ρ : ℝ), 0 < δ → δ ≤ δ₀ → V.allardHypotheses H p δ ρ →
        ∀ σ : ℝ, 0 < σ → σ ≤ δ * ρ / 2 →
        ∀ ξ ∈ V.supportInDomain ∩ closedBall 0 (δ * ρ),
        ∀ T : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))),
        ∃ S : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))),
          V.tiltExcessStar H p δ ξ (η * σ) S ≤
            ENNReal.ofReal (η ^ (2 * (1 - (n : ℝ) / p))) *
              V.tiltExcessStar H p δ ξ σ T := by
  have hp0 : 0 < p := (Nat.cast_nonneg n).trans_lt hp
  have hp1 : (0 : ℝ) ≤ 1 / p := one_div_nonneg.2 hp0.le
  obtain ⟨C, hC, hdecay⟩ := tiltExcess_decay_at_origin (ℓ := ℓ) hn hp
  obtain ⟨C₀, δP, hC₀, hδP, hδP8, hC₀δP, hdens⟩ :=
    density_and_multiplicity_bounds_of_allardHypotheses ℓ hn hp
  let CP : ℝ := max C₀ 1
  have hCP1 : 1 ≤ CP := le_max_right _ _
  have hCPC : C₀ ≤ CP := le_max_left _ _
  have hCP0 : 0 < CP := one_pos.trans_le hCP1
  have hCPδP : CP * δP ≤ 1 / 2 := by
    rw [show CP * δP = max (C₀ * δP) δP by
      dsimp [CP]
      rw [max_mul_of_nonneg _ _ hδP.le, one_mul]]
    exact max_le hC₀δP (by linarith)
  set e : ℝ := 2 * ((n : ℝ) / p) with he_def
  have he : 0 < e := mul_pos two_pos (div_pos (Nat.cast_pos.2 hn) hp0)
  set η : ℝ := min (1 / 128) (C⁻¹ ^ e⁻¹) with hη_def
  have hη0 : 0 < η := lt_min (by norm_num) (Real.rpow_pos_of_pos (inv_pos.2 hC) _)
  have hη128 : η ≤ 1 / 128 := min_le_left _ _
  have hη1 : η ≤ 1 := hη128.trans (by norm_num)
  have hCη : C * η ^ 2 ≤ η ^ (2 * (1 - (n : ℝ) / p)) := by
    have hηe : η ^ e ≤ C⁻¹ :=
      (Real.rpow_le_rpow hη0.le (min_le_right _ _) he.le).trans_eq
        (Real.rpow_inv_rpow (inv_nonneg.2 hC.le) he.ne')
    have hsplit : η ^ (2 * (1 - (n : ℝ) / p)) = η ^ 2 / η ^ e := by
      rw [show 2 * (1 - (n : ℝ) / p) = 2 - e by rw [he_def]; ring, Real.rpow_sub hη0,
        Real.rpow_two]
    rw [hsplit, le_div_iff₀ (Real.rpow_pos_of_pos hη0 e)]
    calc C * η ^ 2 * η ^ e = η ^ 2 * (C * η ^ e) := by ring
      _ ≤ η ^ 2 * (C * C⁻¹) := by gcongr
      _ = η ^ 2 := by rw [mul_inv_cancel₀ hC.ne', mul_one]
  obtain ⟨δ₁, hδ₁, hdec₁⟩ := hdecay η hη0 hη128
  refine ⟨η, min δP (δ₁ / CP), hη0, hη128.trans (by norm_num), lt_min hδP (div_pos hδ₁ hCP0),
    (min_le_left _ _).trans (hδP8.trans (by norm_num)), ?_⟩
  intro U hU V H δ ρ hδ hδδ₀ hA σ hσ hσδρ ξ hξ T
  obtain ⟨hρ, hGMC, ⟨M, θ, hVM, hθ1M⟩, h0spt, hballU, -, hLpV⟩ := id hA
  have hδP' : δ ≤ δP := hδδ₀.trans (min_le_left _ _)
  have hδ'' : CP * δ ≤ δ₁ := (le_div_iff₀' hCP0).1 (hδδ₀.trans (min_le_right _ _))
  have hδle : δ ≤ CP * δ := le_mul_of_one_le_left hδ.le hCP1
  have hδρ : 0 ≤ δ * ρ := mul_nonneg hδ.le hρ.le
  have hξn : ‖ξ‖ ≤ δ * ρ := mem_closedBall_zero_iff.1 hξ.2
  have hδρ8 : δ * ρ ≤ ρ / 8 := by
    have := mul_le_mul_of_nonneg_right (hδP'.trans hδP8) hρ.le
    linarith
  obtain ⟨ρ'', hρ''0, hρ''2, hσ''⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ ρ / 2 ∧ CP * δ * r = σ := by
    have hCPδ : 0 < CP * δ := mul_pos hCP0 hδ
    refine ⟨σ / (CP * δ), div_pos hσ hCPδ, ?_, mul_div_cancel₀ σ hCPδ.ne'⟩
    rw [div_le_iff₀ hCPδ]
    nlinarith [mul_nonneg (sub_nonneg.2 hCP1) hδρ]
  let W : Varifold n ((fun y => y + -ξ) '' U) := V.translate (-ξ)
  let HW : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)) :=
    fun y => H (y + ξ)
  obtain ⟨hWtr, hSupptr, hMeantr, hTilttr, hLptr⟩ :=
    translate_tiltExcess_and_scaledLpNorm V ξ
  have hWH : W.hasMeanCurvature HW := by
    change (V.translate (-ξ)).hasMeanCurvature (fun y => H (y + ξ))
    simpa only [sub_neg_eq_add, add_comm] using hGMC.translate (-ξ)
  have hVW : W.isVarifoldOf ((fun y => y + -ξ) '' M) (fun y => θ (y + ξ)) := by
    change (V.translate (-ξ)).isVarifoldOf ((fun y => y + -ξ) '' M) (fun y => θ (y + ξ))
    simpa only [sub_neg_eq_add] using hVM.translate (-ξ)
  have hθ1V : ∀ᵐ x ∂V.weight, 1 ≤ θ x := hVM.ae_of_ae_restrict hθ1M
  have hθ1W : ∀ᵐ y ∂W.weight, 1 ≤ θ (y + ξ) := by
    rw [show W.weight = V.weight.map (fun y => y + -ξ) from translate_weight V (-ξ)]
    refine (measurableEmbedding_addRight (-ξ)).ae_map_iff.2 ?_
    filter_upwards [hθ1V] with x hx
    have hx' : x + -ξ + ξ = x := by abel_nf
    simpa [hx'] using hx
  have hθ1M' : ∀ᵐ y ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict
      ((fun y => y + -ξ) '' M)), 1 ≤ θ (y + ξ) := by
    have hq := hθ1W
    rw [hVW.weight_eq] at hq
    have hd : AEMeasurable (fun y => ENNReal.ofReal (θ (y + ξ)))
        ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict
          ((fun y => y + -ξ) '' M)) :=
      hVW.2.1.2.2.2.1.ennreal_ofReal
    have hne : ∀ᵐ y ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict
        ((fun y => y + -ξ) '' M)), ENNReal.ofReal (θ (y + ξ)) ≠ 0 := by
      filter_upwards [ae_restrict_mem₀ hVW.2.1.2.1] with y hy
      exact ENNReal.ofReal_ne_zero_iff.mpr (hVW.2.1.2.2.1 y hy)
    exact (withDensity_absolutelyContinuous' hd hne).ae_le hq
  have h0W : (0 : EuclideanSpace ℝ (Fin (n + ℓ))) ∈ W.supportInDomain := by
    rw [show W.supportInDomain = (fun y => y + -ξ) '' V.supportInDomain from
      translate_supportInDomain V (-ξ)]
    exact ⟨ξ, hξ.1, by simp⟩
  have hUW : closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) ρ'' ⊆
      (fun y => y + -ξ) '' U := by
    intro y hy
    refine ⟨y + ξ, hballU (mem_closedBall_zero_iff.2 ?_), by abel_nf⟩
    calc ‖y + ξ‖ ≤ ‖y‖ + ‖ξ‖ := norm_add_le _ _
      _ ≤ ρ'' + δ * ρ := add_le_add (mem_closedBall_zero_iff.1 hy) hξn
      _ ≤ ρ := by
        have hξ8 : ‖ξ‖ ≤ ρ / 8 := hξn.trans hδρ8
        linarith
  have hmassW : W.weight (closedBall 0 ρ'') ≤
      ENNReal.ofReal ((1 + CP * δ) * (euclideanUnitBallVolume n * ρ'' ^ n)) := by
    rw [show W.weight = V.weight.map (fun y => y + -ξ) from translate_weight V (-ξ)]
    rw [show (V.weight.map (fun y => y + -ξ)) (closedBall 0 ρ'') =
      V.weight ((fun y => y + -ξ) ⁻¹' closedBall 0 ρ'') from
        Measure.map_apply (measurable_add_const (-ξ)) measurableSet_closedBall]
    have hpre : (fun y : EuclideanSpace ℝ (Fin (n + ℓ)) => y + -ξ) ⁻¹' closedBall 0 ρ'' =
        closedBall ξ ρ'' := by
      ext y
      simp only [mem_preimage, mem_closedBall, dist_eq_norm, sub_eq_add_neg]
      abel_nf
    rw [hpre]
    refine (hdens U V H δ ρ hδ hδP' hA).1 ξ (by linarith) ρ'' hρ''0 hρ''2 |>.trans ?_
    gcongr
    exact mul_nonneg (euclideanUnitBallVolume_pos n).le (pow_nonneg hρ''0.le _)
  have hLpW : W.scaledLpNorm HW p 0 ρ'' ≤ ENNReal.ofReal (CP * δ) := by
    have htrans : W.scaledLpNorm HW p 0 ρ'' = V.scaledLpNorm H p ξ ρ'' := by
      change (V.translate (-ξ)).scaledLpNorm (fun y => H (y + ξ)) p 0 ρ'' =
        V.scaledLpNorm H p ξ ρ''
      simpa using (translate_tiltExcess_and_scaledLpNorm V ξ).2.2.2.2 H p 0 ρ''
    rw [htrans]
    have hmono : V.scaledLpNorm H p ξ ρ'' ≤ V.scaledLpNorm H p 0 ρ := by
      have hρ''ρ : ρ'' ≤ ρ := by linarith
      unfold Varifold.scaledLpNorm
      refine ENNReal.rpow_le_rpow (mul_le_mul' ?_ ?_) hp1
      · exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hρ''ρ)
          (sub_nonneg.2 hp.le)
      · exact lintegral_mono_set (closedBall_subset_closedBall' (by
          rw [dist_zero_right]; linarith))
    exact hmono.trans (hLpV.trans (ENNReal.ofReal_le_ofReal hδle))
  have hA' : W.allardHypotheses HW p (CP * δ) ρ'' := by
    refine ⟨hρ''0, hWH, ⟨_, _, hVW, hθ1M'⟩, h0W, hUW, hmassW, hLpW⟩
  have hex := hdec₁ ((fun y => y + -ξ) '' U) W HW (CP * δ) ρ'' (mul_pos hCP0 hδ) hδ'' hA' T
  let S := Classical.choose hex
  have hdec := Classical.choose_spec hex
  have hdec' : W.tiltExcess 0 (η * σ) S ≤ ENNReal.ofReal (C * η ^ 2) *
      W.tiltExcessStar HW p (CP * δ) 0 σ T := by
    have harg : η * σ = η * (CP * δ * ρ'') := congrArg (fun r => η * r) hσ''.symm
    have hstar_eq : W.tiltExcessStar HW p (CP * δ) 0 (CP * δ * ρ'') T =
        W.tiltExcessStar HW p (CP * δ) 0 σ T :=
      congrArg (fun r => W.tiltExcessStar HW p (CP * δ) 0 r T) hσ''
    calc
      W.tiltExcess 0 (η * σ) S =
          W.tiltExcess 0 (η * (CP * δ * ρ'')) S :=
        congrArg (fun r => W.tiltExcess 0 r S) harg
      _ ≤ ENNReal.ofReal (C * η ^ 2) *
          W.tiltExcessStar HW p (CP * δ) 0 (CP * δ * ρ'') T := hdec
      _ = ENNReal.ofReal (C * η ^ 2) *
          W.tiltExcessStar HW p (CP * δ) 0 σ T :=
        congrArg (fun X => ENNReal.ofReal (C * η ^ 2) * X) hstar_eq
  have htransTilt : W.tiltExcess 0 σ T = V.tiltExcess ξ σ T := by
    change (V.translate (-ξ)).tiltExcess 0 σ T = V.tiltExcess ξ σ T
    simpa [W] using hTilttr 0 σ T
  have htransLp : W.scaledLpNorm HW p 0 σ = V.scaledLpNorm H p ξ σ := by
    change (V.translate (-ξ)).scaledLpNorm (fun y => H (y + ξ)) p 0 σ =
      V.scaledLpNorm H p ξ σ
    simpa [W, HW] using hLptr H p 0 σ
  have hstar : W.tiltExcessStar HW p (CP * δ) 0 σ T ≤ V.tiltExcessStar H p δ ξ σ T := by
    unfold Varifold.tiltExcessStar
    rw [htransTilt, htransLp]
    refine max_le_max le_rfl ?_
    gcongr
  have hsubη : closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (η * σ) ⊆
      closedBall 0 σ :=
    closedBall_subset_closedBall (mul_le_of_le_one_left hσ.le hη1)
  have hKscale : W.scaledLpNorm HW p 0 (η * σ) ≤
      ENNReal.ofReal (η ^ (1 - (n : ℝ) / p)) * W.scaledLpNorm HW p 0 σ := by
    have h := scaledLpNorm_le_of_subset W HW (z := 0) (w := 0) hp0 (mul_pos hη0 hσ)
      (mul_le_of_le_one_left hσ.le hη1) hsubη
    have hratio : ((η * σ) / σ) ^ ((p - n) / p) = η ^ (1 - (n : ℝ) / p) := by
      rw [mul_div_cancel_right₀ _ hσ.ne']
      congr 1
      field_simp
    rwa [hratio] at h
  have htransLpArg : W.scaledLpNorm HW p 0 (η * σ) = V.scaledLpNorm H p ξ (η * σ) := by
    change (V.translate (-ξ)).scaledLpNorm (fun y => H (y + ξ)) p 0 (η * σ) =
      V.scaledLpNorm H p ξ (η * σ)
    simpa [W, HW] using hLptr H p 0 (η * σ)
  have hexp : (η ^ (1 - (n : ℝ) / p)) ^ 2 =
      η ^ (2 * (1 - (n : ℝ) / p)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη0.le]
    ring_nf
  have hKsq : W.scaledLpNorm HW p 0 (η * σ) ^ 2 ≤
      ENNReal.ofReal (η ^ (2 * (1 - (n : ℝ) / p))) *
        W.scaledLpNorm HW p 0 σ ^ 2 := by
    calc W.scaledLpNorm HW p 0 (η * σ) ^ 2
        ≤ (ENNReal.ofReal (η ^ (1 - (n : ℝ) / p)) *
            W.scaledLpNorm HW p 0 σ) ^ 2 := by gcongr
      _ = ENNReal.ofReal ((η ^ (1 - (n : ℝ) / p)) ^ 2) *
            W.scaledLpNorm HW p 0 σ ^ 2 := by
          rw [mul_pow, ← ENNReal.ofReal_pow (Real.rpow_nonneg hη0.le _) 2]
      _ = ENNReal.ofReal (η ^ (2 * (1 - (n : ℝ) / p))) *
            W.scaledLpNorm HW p 0 σ ^ 2 := by
          rw [hexp]
  refine ⟨S, max_le ?_ ?_⟩
  · have hback : V.tiltExcess ξ (η * σ) S = W.tiltExcess 0 (η * σ) S := by
      simpa [W] using (hTilttr 0 (η * σ) S).symm
    calc V.tiltExcess ξ (η * σ) S = W.tiltExcess 0 (η * σ) S := hback
      _ ≤ ENNReal.ofReal (C * η ^ 2) * W.tiltExcessStar HW p (CP * δ) 0 σ T := hdec'
      _ ≤ ENNReal.ofReal (C * η ^ 2) * V.tiltExcessStar H p δ ξ σ T := by
          gcongr
      _ ≤ ENNReal.ofReal (η ^ (2 * (1 - (n : ℝ) / p))) *
            V.tiltExcessStar H p δ ξ σ T := by
          gcongr
  · calc (ENNReal.ofReal δ)⁻¹ * V.scaledLpNorm H p ξ (η * σ) ^ 2
        = (ENNReal.ofReal δ)⁻¹ * W.scaledLpNorm HW p 0 (η * σ) ^ 2 := by
          rw [← htransLpArg]
      _ ≤ (ENNReal.ofReal δ)⁻¹ *
            (ENNReal.ofReal (η ^ (2 * (1 - (n : ℝ) / p))) *
              W.scaledLpNorm HW p 0 σ ^ 2) := by
          gcongr
      _ = ENNReal.ofReal (η ^ (2 * (1 - (n : ℝ) / p))) *
            ((ENNReal.ofReal δ)⁻¹ * V.scaledLpNorm H p ξ σ ^ 2) := by
          rw [htransLp]
          ring
      _ ≤ ENNReal.ofReal (η ^ (2 * (1 - (n : ℝ) / p))) *
            V.tiltExcessStar H p δ ξ σ T := by
          gcongr
          exact le_max_right _ _

end DifferentialGeometry.Analysis.GeometricMeasure.Allard

end
