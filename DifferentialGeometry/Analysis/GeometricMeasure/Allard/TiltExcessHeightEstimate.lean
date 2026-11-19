/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Allard.GraphTangentialEstimate
public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.PieceWeightedBlowup

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.Allard

open Varifold

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem ae_tendsto_measure_inter_closedBall_div_pow_zero (n ℓ : ℕ)
    (ν : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) {A : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hA : MeasurableSet A) (hνA : ν A < ⊤) :
    ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))), x ∉ A →
      Tendsto (fun r : ℝ => ν (A ∩ closedBall x r) / ENNReal.ofReal (r ^ n)) (𝓝[>] 0) (𝓝 0) := by
  have : IsFiniteMeasure (ν.restrict A) := isFiniteMeasure_restrict.2 hνA.ne
  filter_upwards [Varifold.ae_tendsto_density_compl_zero n ℓ (ν.restrict A) A inferInstance hA]
    with x hx hxA
  have hlim := ENNReal.tendsto_ofReal (hx hxA)
  rw [ENNReal.ofReal_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hfin : ν (A ∩ closedBall x r) ≠ ⊤ :=
    ne_top_of_le_ne_top hνA.ne (measure_mono inter_subset_left)
  rw [ENNReal.ofReal_div_of_pos (pow_pos hr n), measureReal_def,
    Measure.restrict_apply' hA, inter_assoc, inter_comm (closedBall x r) A, ← inter_assoc,
    inter_self, ENNReal.ofReal_toReal hfin]


private theorem tangentialDivergence_height_test_field_eq {ζ : E → ℝ} {ξ x : E}
    (S T : Grassmannian n E) (hζ : DifferentiableAt ℝ ζ x) :
    tangentialDivergence (fun y => ζ y ^ 2 • T.toSubmoduleᗮ.starProjection (y - ξ)) x S =
      ζ x ^ 2 * ((S.starProjection - T.starProjection).hilbertSchmidtInner
          (S.starProjection - T.starProjection) / 2) +
        2 * ζ x * fderiv ℝ ζ x
          ((S.starProjection - T.starProjection) (T.toSubmoduleᗮ.starProjection (x - ξ))) := by
  have hsq : HasFDerivAt (fun y => ζ y ^ 2) ((2 * ζ x) • fderiv ℝ ζ x) x := by
    simpa using hζ.hasFDerivAt.pow 2
  have hlin : HasFDerivAt (fun y => T.toSubmoduleᗮ.starProjection (y - ξ)) T.toSubmoduleᗮ.starProjection x :=
    (T.toSubmoduleᗮ.starProjection.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const ξ)).congr_fderiv
      (ContinuousLinearMap.comp_id _)
  have hX := hsq.fun_smul hlin
  have hx' : T.starProjection (T.toSubmoduleᗮ.starProjection (x - ξ)) = 0 :=
    (T.toSubmodule.starProjection_apply_eq_zero_iff).mpr
      (T.toSubmoduleᗮ.starProjection_apply_mem _)
  have htr : LinearMap.trace ℝ E
      (T.toSubmoduleᗮ.starProjection.toLinearMap ∘ₗ S.starProjection.toLinearMap) =
        (S.starProjection - T.starProjection).hilbertSchmidtInner
          (S.starProjection - T.starProjection) / 2 :=
    trace_starProjection_orthogonal_comp_starProjection S.toSubmodule T.toSubmodule
      (S.finrank_eq.trans T.finrank_eq.symm)
  have hrk : (((2 * ζ x) • fderiv ℝ ζ x).smulRight (T.toSubmoduleᗮ.starProjection (x - ξ))).toLinearMap ∘ₗ
      S.starProjection.toLinearMap =
        (((2 * ζ x) • fderiv ℝ ζ x).toLinearMap ∘ₗ S.starProjection.toLinearMap).smulRight
          (T.toSubmoduleᗮ.starProjection (x - ξ)) := by
    ext v
    simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.smulRight_apply, LinearMap.smulRight_apply]
  rw [tangentialDivergence, hX.fderiv, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, LinearMap.add_comp, LinearMap.smul_comp, hrk, map_add,
    map_smul, htr, LinearMap.trace_smulRight]
  simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
    smul_apply, smul_eq_mul, sub_apply, hx', sub_zero]

private theorem ballCutoffFDerivBound_half (ρ : ℝ) (hρ : 0 < ρ) :
    Analysis.ballCutoffFDerivBound (ρ / 2) ρ = Analysis.CutoffProfile.derivBound * (8 / 3) / ρ := by
  rw [Analysis.ballCutoffFDerivBound]
  have h : ρ ^ 2 - (ρ / 2) ^ 2 = 3 / 4 * ρ ^ 2 := by ring
  rw [h]
  field_simp
  ring

variable [MeasurableSpace E] [BorelSpace E] {U : Set E}

private theorem integral_cutoff_tilt_le {V : Varifold n U} {H : E → E}
    (hH : V.hasMeanCurvature H) {ξ : E} {ρ : ℝ} (hρ : 0 < ρ) (hBU : closedBall ξ ρ ⊆ U)
    (T : Grassmannian n E) (hHfin : ∫⁻ x in closedBall ξ ρ, ‖H x‖ₑ ^ 2 ∂V.weight < ∞) :
    ∫ z in closedBall ξ ρ ×ˢ (univ : Set (Grassmannian n E)),
        Analysis.ballCutoff ξ (ρ / 2) ρ z.1 ^ 2 *
          (z.2.starProjection - T.starProjection).hilbertSchmidtInner
            (z.2.starProjection - T.starProjection) ∂V.toMeasure ≤
      (16 * (Analysis.CutoffProfile.derivBound * (8 / 3)) ^ 2 + 2) / ρ ^ 2 *
          ∫ x in closedBall ξ ρ, ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ ^ 2 ∂V.weight +
        2 * ρ ^ 2 * ∫ x in closedBall ξ ρ, ‖H x‖ ^ 2 ∂V.weight := by
  set c₀ : ℝ := Analysis.CutoffProfile.derivBound * (8 / 3) with hc₀
  have hc₀0 : 0 ≤ c₀ := mul_nonneg Analysis.CutoffProfile.derivBound_nonneg (by norm_num)
  set ζ : E → ℝ := Analysis.ballCutoff ξ (ρ / 2) ρ with hζ_def
  have h0 : (0 : ℝ) ≤ ρ / 2 := by positivity
  have hlt : ρ / 2 < ρ := by linarith
  have hζs : ContDiff ℝ 1 ζ := (Analysis.ballCutoff_contDiff ξ (ρ / 2) ρ).of_le (by simp)
  have hζ01 : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1 := fun x => Analysis.ballCutoff_mem_Icc ξ (ρ / 2) ρ x
  have hζout : ∀ x, x ∉ closedBall ξ ρ → ζ x = 0 := fun x hx =>
    Analysis.ballCutoff_eq_zero_of_le_dist h0 hlt
      (not_le.1 fun h => hx (mem_closedBall.2 h)).le
  have hζd : ∀ x, ‖fderiv ℝ ζ x‖ ≤ c₀ / ρ := fun x => by
    rw [hζ_def, Analysis.fderiv_ballCutoff]
    exact (Analysis.norm_ballCutoffFDeriv_le h0 hlt x).trans_eq
      (ballCutoffFDerivBound_half ρ hρ)
  have hPc : Continuous fun z : E × Grassmannian n E => z.2.starProjection :=
    Grassmannian.continuous_starProjection.comp continuous_snd
  have hproj1 : ∀ S : Grassmannian n E, ‖S.starProjection‖ ≤ 1 := fun S =>
    Submodule.starProjection_norm_le _
  have hA2 : ∀ S : Grassmannian n E, ‖S.starProjection - T.starProjection‖ ≤ 2 := fun S =>
    (norm_sub_le _ _).trans (by linarith [hproj1 S, hproj1 T])
  have hw_le : ∀ x, ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ ≤ ‖x - ξ‖ := by
    intro x
    calc ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ ≤ ‖T.toSubmoduleᗮ.starProjection‖ * ‖x - ξ‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖x - ξ‖ := by gcongr; exact Submodule.starProjection_norm_le _
      _ = ‖x - ξ‖ := one_mul _
  have hwB : ∀ x ∈ closedBall ξ ρ, ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ ≤ ρ := fun x hx =>
    (hw_le x).trans (by rw [← dist_eq_norm]; exact mem_closedBall.1 hx)
  have hg0 : ∀ S : Grassmannian n E, 0 ≤ (S.starProjection - T.starProjection).hilbertSchmidtInner
      (S.starProjection - T.starProjection) := fun S => hilbertSchmidtInner_self_nonneg _
  have hgle : ∀ S : Grassmannian n E,
      (S.starProjection - T.starProjection).hilbertSchmidtInner
        (S.starProjection - T.starProjection) ≤ Module.finrank ℝ E * 4 := fun S => by
    refine (ContinuousLinearMap.hilbertSchmidtInner_self_le_finrank_mul_norm_sq _).trans ?_
    gcongr
    nlinarith [hA2 S, norm_nonneg (S.starProjection - T.starProjection)]
  have hμB : V.toMeasure (closedBall ξ ρ ×ˢ (univ : Set (Grassmannian n E))) < ∞ :=
    (V.finite_on_compact _ (isCompact_closedBall ξ ρ) hBU).lt_top
  have hνB : V.weight (closedBall ξ ρ) < ∞ := by
    rw [V.weight_apply measurableSet_closedBall]
    exact hμB
  have : IsFiniteMeasure (V.toMeasure.restrict (closedBall ξ ρ ×ˢ (univ : Set (Grassmannian n E)))) :=
    isFiniteMeasure_restrict.2 hμB.ne
  have : IsFiniteMeasure (V.weight.restrict (closedBall ξ ρ)) := isFiniteMeasure_restrict.2 hνB.ne
  have hζcont : Continuous ζ := hζs.continuous
  have hDζcont : Continuous (fderiv ℝ ζ) := hζs.continuous_fderiv one_ne_zero
  have hwcont : Continuous fun x => T.toSubmoduleᗮ.starProjection (x - ξ) := by fun_prop
  have hgcont : Continuous fun z : E × Grassmannian n E =>
      (z.2.starProjection - T.starProjection).hilbertSchmidtInner
        (z.2.starProjection - T.starProjection) :=
    ContinuousLinearMap.continuous_hilbertSchmidtInner.comp
      ((hPc.sub continuous_const).prodMk (hPc.sub continuous_const))
  have hbcont : Continuous fun z : E × Grassmannian n E =>
      2 * ζ z.1 * fderiv ℝ ζ z.1
        ((z.2.starProjection - T.starProjection) (T.toSubmoduleᗮ.starProjection (z.1 - ξ))) :=
    (continuous_const.mul (hζcont.comp continuous_fst)).mul
      ((hDζcont.comp continuous_fst).clm_apply
        ((hPc.sub continuous_const).clm_apply (hwcont.comp continuous_fst)))
  have hHint : Integrable H (V.weight.restrict (closedBall ξ ρ)) :=
    hH.1.integrableOn_compact_subset hBU (isCompact_closedBall ξ ρ)
  have hzg : Integrable (fun z : E × Grassmannian n E => ζ z.1 ^ 2 *
      (z.2.starProjection - T.starProjection).hilbertSchmidtInner
        (z.2.starProjection - T.starProjection))
      (V.toMeasure.restrict (closedBall ξ ρ ×ˢ (univ : Set (Grassmannian n E)))) := by
    refine Integrable.of_bound (((hζcont.comp continuous_fst).pow 2).mul hgcont).aestronglyMeasurable
      (Module.finrank ℝ E * 4) (ae_of_all _ fun z => ?_)
    obtain ⟨hz0, hz1⟩ := hζ01 z.1
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hg0 z.2))]
    calc ζ z.1 ^ 2 * _ ≤ 1 * (Module.finrank ℝ E * 4) :=
          mul_le_mul (by nlinarith) (hgle z.2) (hg0 z.2) zero_le_one
      _ = Module.finrank ℝ E * 4 := one_mul _
  have hbi : Integrable (fun z : E × Grassmannian n E =>
      2 * ζ z.1 * fderiv ℝ ζ z.1
        ((z.2.starProjection - T.starProjection) (T.toSubmoduleᗮ.starProjection (z.1 - ξ))))
      (V.toMeasure.restrict (closedBall ξ ρ ×ˢ (univ : Set (Grassmannian n E)))) := by
    refine Integrable.of_bound hbcont.aestronglyMeasurable (4 * c₀)
      ((ae_restrict_iff' (measurableSet_closedBall.prod MeasurableSet.univ)).2
        (Eventually.of_forall fun z hz => ?_))
    obtain ⟨hz0, hz1⟩ := hζ01 z.1
    have hD : ‖fderiv ℝ ζ z.1 ((z.2.starProjection - T.starProjection)
        (T.toSubmoduleᗮ.starProjection (z.1 - ξ)))‖ ≤ c₀ / ρ * (2 * ρ) := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hζd _) ?_ (norm_nonneg _) (by positivity))
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hA2 z.2) (hwB z.1 hz.1) (norm_nonneg _) zero_le_two)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hz0, Real.norm_of_nonneg zero_le_two]
    calc 2 * ζ z.1 * ‖fderiv ℝ ζ z.1 ((z.2.starProjection - T.starProjection)
          (T.toSubmoduleᗮ.starProjection (z.1 - ξ)))‖
        ≤ 2 * 1 * (c₀ / ρ * (2 * ρ)) := by gcongr
      _ = 4 * c₀ := by field_simp; ring
  have hh2 : Integrable (fun x => ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ ^ 2)
      (V.weight.restrict (closedBall ξ ρ)) := by
    refine Integrable.of_bound (hwcont.norm.pow 2).aestronglyMeasurable (ρ ^ 2)
      ((ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall fun x hx => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hwB x hx) 2
  have hk2 : Integrable (fun x => ‖H x‖ ^ 2) (V.weight.restrict (closedBall ξ ρ)) := by
    refine ⟨hHint.aestronglyMeasurable.norm.pow 2, ?_⟩
    simp only [HasFiniteIntegral, enorm_pow, enorm_norm]
    exact hHfin
  have hXcont : Continuous fun x => ζ x ^ 2 • T.toSubmoduleᗮ.starProjection (x - ξ) :=
    (hζcont.pow 2).smul hwcont
  have hXH : Integrable (fun x => inner ℝ (ζ x ^ 2 • T.toSubmoduleᗮ.starProjection (x - ξ)) (H x))
      (V.weight.restrict (closedBall ξ ρ)) := by
    refine Integrable.mono' (hHint.norm.const_mul ρ)
      (continuous_inner.comp_aestronglyMeasurable
        (hXcont.aestronglyMeasurable.prodMk hHint.aestronglyMeasurable))
      ((ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall fun x hx => ?_))
    obtain ⟨hz0, hz1⟩ := hζ01 x
    have hz2 : ζ x ^ 2 ≤ 1 := by nlinarith
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    gcongr
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    calc ζ x ^ 2 * ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ ≤ 1 * ρ :=
          mul_le_mul hz2 (hwB x hx) (norm_nonneg _) zero_le_one
      _ = ρ := one_mul _
  have hX1 : ContDiff ℝ 1 fun x => ζ x ^ 2 • T.toSubmoduleᗮ.starProjection (x - ξ) :=
    (hζs.pow 2).smul ((T.toSubmoduleᗮ.starProjection).contDiff.comp (contDiff_id.sub contDiff_const))
  have hXout : ∀ x, x ∉ closedBall ξ ρ → ζ x ^ 2 • T.toSubmoduleᗮ.starProjection (x - ξ) = 0 := fun x hx => by
    rw [hζout x hx]
    simp
  have hXcs : HasCompactSupport fun x => ζ x ^ 2 • T.toSubmoduleᗮ.starProjection (x - ξ) :=
    HasCompactSupport.intro (isCompact_closedBall ξ ρ) hXout
  have hXts : tsupport (fun x => ζ x ^ 2 • T.toSubmoduleᗮ.starProjection (x - ξ)) ⊆ U := by
    refine (closure_minimal (fun x hx => ?_) isClosed_closedBall).trans hBU
    by_contra h
    exact hx (hXout x h)
  have hdiv : ∀ z : E × Grassmannian n E,
      tangentialDivergence (fun y => ζ y ^ 2 • T.toSubmoduleᗮ.starProjection (y - ξ)) z.1 z.2 =
        1 / 2 * (ζ z.1 ^ 2 * (z.2.starProjection - T.starProjection).hilbertSchmidtInner
          (z.2.starProjection - T.starProjection)) +
        2 * ζ z.1 * fderiv ℝ ζ z.1
          ((z.2.starProjection - T.starProjection) (T.toSubmoduleᗮ.starProjection (z.1 - ξ))) := by
    intro z
    rw [tangentialDivergence_height_test_field_eq z.2 T (hζs.differentiable one_ne_zero z.1)]
    ring
  have hFV : V.firstVariation (fun x => ζ x ^ 2 • T.toSubmoduleᗮ.starProjection (x - ξ)) =
      -∫ x, inner ℝ (ζ x ^ 2 • T.toSubmoduleᗮ.starProjection (x - ξ)) (H x) ∂V.weight :=
    hH.2 ⟨_, hX1, hXcs, hXts⟩
  have hL : V.firstVariation (fun x => ζ x ^ 2 • T.toSubmoduleᗮ.starProjection (x - ξ)) =
      ∫ z in closedBall ξ ρ ×ˢ (univ : Set (Grassmannian n E)),
        (1 / 2 * (ζ z.1 ^ 2 * (z.2.starProjection - T.starProjection).hilbertSchmidtInner
          (z.2.starProjection - T.starProjection)) +
        2 * ζ z.1 * fderiv ℝ ζ z.1
          ((z.2.starProjection - T.starProjection) (T.toSubmoduleᗮ.starProjection (z.1 - ξ)))) ∂V.toMeasure := by
    rw [Varifold.firstVariation]
    simp_rw [hdiv]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
    have hz1 : z.1 ∉ closedBall ξ ρ := fun h => hz ⟨h, mem_univ _⟩
    rw [hζout z.1 hz1]
    ring
  have hR : ∫ x, inner ℝ (ζ x ^ 2 • T.toSubmoduleᗮ.starProjection (x - ξ)) (H x) ∂V.weight =
      ∫ x in closedBall ξ ρ, inner ℝ (ζ x ^ 2 • T.toSubmoduleᗮ.starProjection (x - ξ)) (H x) ∂V.weight :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hXout x hx, inner_zero_left]).symm
  have hb_bd : ∀ z : E × Grassmannian n E,
      -(2 * ζ z.1 * fderiv ℝ ζ z.1
          ((z.2.starProjection - T.starProjection) (T.toSubmoduleᗮ.starProjection (z.1 - ξ)))) ≤
        1 / 4 * (ζ z.1 ^ 2 * (z.2.starProjection - T.starProjection).hilbertSchmidtInner
          (z.2.starProjection - T.starProjection)) +
        4 * c₀ ^ 2 / ρ ^ 2 * ‖T.toSubmoduleᗮ.starProjection (z.1 - ξ)‖ ^ 2 := by
    intro z
    obtain ⟨hz0, hz1⟩ := hζ01 z.1
    set g := (z.2.starProjection - T.starProjection).hilbertSchmidtInner
      (z.2.starProjection - T.starProjection) with hg
    set w := ‖T.toSubmoduleᗮ.starProjection (z.1 - ξ)‖ with hw
    have hsq : Real.sqrt g ^ 2 = g := Real.sq_sqrt (hg0 z.2)
    have hop : ‖z.2.starProjection - T.starProjection‖ ≤ Real.sqrt g :=
      Real.le_sqrt_of_sq_le (sq_norm_le_hilbertSchmidtInner_self _)
    have hD : |fderiv ℝ ζ z.1 ((z.2.starProjection - T.starProjection)
        (T.toSubmoduleᗮ.starProjection (z.1 - ξ)))| ≤ c₀ / ρ * (Real.sqrt g * w) := by
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hζd _) ?_ (norm_nonneg _) (by positivity))
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
    have h1 : -(2 * ζ z.1 * fderiv ℝ ζ z.1
        ((z.2.starProjection - T.starProjection) (T.toSubmoduleᗮ.starProjection (z.1 - ξ)))) ≤
        2 * ζ z.1 * (c₀ / ρ * (Real.sqrt g * w)) := by
      calc _ = 2 * ζ z.1 * -fderiv ℝ ζ z.1
            ((z.2.starProjection - T.starProjection) (T.toSubmoduleᗮ.starProjection (z.1 - ξ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hD) (by positivity)
    have e : 1 / 4 * (ζ z.1 ^ 2 * g) + 4 * c₀ ^ 2 / ρ ^ 2 * w ^ 2 -
        2 * ζ z.1 * (c₀ / ρ * (Real.sqrt g * w)) =
        (ζ z.1 * Real.sqrt g / 2 - 2 * c₀ / ρ * w) ^ 2 := by
      linear_combination (-(1 / 4) * ζ z.1 ^ 2) * hsq
    nlinarith [sq_nonneg (ζ z.1 * Real.sqrt g / 2 - 2 * c₀ / ρ * w)]
  have hXH_bd : ∀ x, -inner ℝ (ζ x ^ 2 • T.toSubmoduleᗮ.starProjection (x - ξ)) (H x) ≤
      1 / 2 / ρ ^ 2 * ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ ^ 2 + ρ ^ 2 / 2 * ‖H x‖ ^ 2 := by
    intro x
    obtain ⟨hz0, hz1⟩ := hζ01 x
    have hz2 : ζ x ^ 2 ≤ 1 := by nlinarith
    have h1 : -inner ℝ (ζ x ^ 2 • T.toSubmoduleᗮ.starProjection (x - ξ)) (H x) ≤
        ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ * ‖H x‖ := by
      refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
      gcongr
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      calc ζ x ^ 2 * ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ ≤ 1 * ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ :=
            mul_le_mul_of_nonneg_right hz2 (norm_nonneg _)
        _ = _ := one_mul _
    have e : 1 / 2 / ρ ^ 2 * ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ ^ 2 + ρ ^ 2 / 2 * ‖H x‖ ^ 2 -
        ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ * ‖H x‖ =
        (‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ / ρ - ρ * ‖H x‖) ^ 2 / 2 := by
      field_simp
      ring
    linarith [sq_nonneg (‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ / ρ - ρ * ‖H x‖)]
  have hwμ : ∫ z in closedBall ξ ρ ×ˢ (univ : Set (Grassmannian n E)),
      ‖T.toSubmoduleᗮ.starProjection (z.1 - ξ)‖ ^ 2 ∂V.toMeasure =
      ∫ x in closedBall ξ ρ, ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ ^ 2 ∂V.weight :=
    (setIntegral_weight_eq V measurableSet_closedBall hh2.aestronglyMeasurable).symm
  have hh2μ : Integrable (fun z : E × Grassmannian n E => ‖T.toSubmoduleᗮ.starProjection (z.1 - ξ)‖ ^ 2)
      (V.toMeasure.restrict (closedBall ξ ρ ×ˢ (univ : Set (Grassmannian n E)))) := by
    refine Integrable.of_bound ((hwcont.comp continuous_fst).norm.pow 2).aestronglyMeasurable
      (ρ ^ 2) ((ae_restrict_iff' (measurableSet_closedBall.prod MeasurableSet.univ)).2
        (Eventually.of_forall fun z hz => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hwB z.1 hz.1) 2
  have e1 := integral_add (hzg.const_mul (1 / 2)) hbi
  rw [integral_const_mul] at e1
  have e2 : -∫ z in closedBall ξ ρ ×ˢ (univ : Set (Grassmannian n E)),
      2 * ζ z.1 * fderiv ℝ ζ z.1
        ((z.2.starProjection - T.starProjection) (T.toSubmoduleᗮ.starProjection (z.1 - ξ))) ∂V.toMeasure ≤
      1 / 4 * ∫ z in closedBall ξ ρ ×ˢ (univ : Set (Grassmannian n E)), ζ z.1 ^ 2 *
          (z.2.starProjection - T.starProjection).hilbertSchmidtInner
            (z.2.starProjection - T.starProjection) ∂V.toMeasure +
        4 * c₀ ^ 2 / ρ ^ 2 * ∫ x in closedBall ξ ρ, ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ ^ 2 ∂V.weight := by
    have h := integral_mono hbi.neg ((hzg.const_mul (1 / 4)).add (hh2μ.const_mul (4 * c₀ ^ 2 / ρ ^ 2)))
      hb_bd
    simp only [Pi.neg_apply, Pi.add_apply] at h
    rwa [integral_neg, integral_add (hzg.const_mul _) (hh2μ.const_mul _), integral_const_mul,
      integral_const_mul, hwμ] at h
  have e3 : -∫ x in closedBall ξ ρ, inner ℝ (ζ x ^ 2 • T.toSubmoduleᗮ.starProjection (x - ξ)) (H x) ∂V.weight ≤
      1 / 2 / ρ ^ 2 * ∫ x in closedBall ξ ρ, ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ ^ 2 ∂V.weight +
        ρ ^ 2 / 2 * ∫ x in closedBall ξ ρ, ‖H x‖ ^ 2 ∂V.weight := by
    have h := integral_mono hXH.neg
      ((hh2.const_mul (1 / 2 / ρ ^ 2)).add (hk2.const_mul (ρ ^ 2 / 2))) hXH_bd
    simp only [Pi.neg_apply, Pi.add_apply] at h
    rwa [integral_neg, integral_add (hh2.const_mul _) (hk2.const_mul _), integral_const_mul,
      integral_const_mul] at h
  have hid := hFV
  rw [hL, hR, e1] at hid
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have r1 : (16 * c₀ ^ 2 + 2) / ρ ^ 2 *
      ∫ x in closedBall ξ ρ, ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ ^ 2 ∂V.weight =
      4 * (4 * c₀ ^ 2 / ρ ^ 2 *
        ∫ x in closedBall ξ ρ, ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ ^ 2 ∂V.weight) +
      4 * (1 / 2 / ρ ^ 2 * ∫ x in closedBall ξ ρ, ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ ^ 2 ∂V.weight) := by
    field_simp
    ring
  have r2 : 2 * ρ ^ 2 * ∫ x in closedBall ξ ρ, ‖H x‖ ^ 2 ∂V.weight =
      4 * (ρ ^ 2 / 2 * ∫ x in closedBall ξ ρ, ‖H x‖ ^ 2 ∂V.weight) := by ring
  linarith

theorem tiltExcess_eq_ofReal_integral (V : Varifold n U) {ξ : E} {r : ℝ} (hr : 0 < r)
    (hrU : closedBall ξ r ⊆ U) (T : Grassmannian n E) :
    V.tiltExcess ξ r T = ENNReal.ofReal ((r ^ n)⁻¹ *
      ∫ z in closedBall ξ r ×ˢ (univ : Set (Grassmannian n E)),
        (z.2.starProjection - T.starProjection).hilbertSchmidtInner
          (z.2.starProjection - T.starProjection) ∂V.toMeasure) := by
  have hgint : IntegrableOn (fun z : E × Grassmannian n E =>
      (z.2.starProjection - T.starProjection).hilbertSchmidtInner
        (z.2.starProjection - T.starProjection)) (closedBall ξ r ×ˢ univ) V.toMeasure :=
    integrableOn_hilbertSchmidtInner_tilt V (isCompact_closedBall ξ r) hrU T.toSubmodule
  rw [Varifold.tiltExcess, ← ofReal_integral_eq_lintegral_ofReal hgint
      (ae_of_all _ fun z => hilbertSchmidtInner_self_nonneg _),
    ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]

theorem tiltExcess_le_height_add_l2_meanCurvature (n : ℕ) :
    ∃ C : ℝ, ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] {U : Set E} (V : Varifold n U) (H : E → E),
      V.hasMeanCurvature H → ∀ (ξ : E) (ρ : ℝ), 0 < ρ → closedBall ξ ρ ⊆ U →
      ∀ T : Grassmannian n E,
        V.tiltExcess ξ (ρ / 2) T ≤
          ENNReal.ofReal (C * (ρ ^ n)⁻¹ *
            ∫ x in closedBall ξ ρ, (infDist (x - ξ) (T.toSubmodule : Set E) / ρ) ^ 2 ∂V.weight) +
          ENNReal.ofReal (C * ρ ^ ((2 : ℝ) - n)) *
            ∫⁻ x in closedBall ξ ρ, ‖H x‖ₑ ^ 2 ∂V.weight := by
  set c₀ : ℝ := Analysis.CutoffProfile.derivBound * (8 / 3) with hc₀
  refine ⟨(16 * c₀ ^ 2 + 2) * 2 ^ (n + 1), ?_⟩
  intro E _ _ _ _ _ U V H hH ξ ρ hρ hBU T
  have hC1 : (0 : ℝ) < (16 * c₀ ^ 2 + 2) * 2 ^ (n + 1) := by positivity
  by_cases hHinf : ∫⁻ x in closedBall ξ ρ, ‖H x‖ₑ ^ 2 ∂V.weight = ∞
  · have hc : (0 : ℝ) < (16 * c₀ ^ 2 + 2) * 2 ^ (n + 1) * ρ ^ ((2 : ℝ) - n) := by positivity
    rw [hHinf, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne', add_top]
    exact le_top
  have hHfin : ∫⁻ x in closedBall ξ ρ, ‖H x‖ₑ ^ 2 ∂V.weight < ∞ := lt_top_iff_ne_top.2 hHinf
  have key := integral_cutoff_tilt_le hH hρ hBU T hHfin
  set ζ : E → ℝ := Analysis.ballCutoff ξ (ρ / 2) ρ with hζ_def
  have hζ1 : ∀ x ∈ closedBall ξ (ρ / 2), ζ x = 1 := fun x hx =>
    Analysis.ballCutoff_eq_one_of_mem_closedBall (by positivity) (by linarith) hx
  have hζ01 : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1 := fun x => Analysis.ballCutoff_mem_Icc ξ (ρ / 2) ρ x
  have hBUh : closedBall ξ (ρ / 2) ⊆ U := (closedBall_subset_closedBall (by linarith)).trans hBU
  have hgint : IntegrableOn (fun z : E × Grassmannian n E =>
      (z.2.starProjection - T.starProjection).hilbertSchmidtInner
        (z.2.starProjection - T.starProjection)) (closedBall ξ ρ ×ˢ univ) V.toMeasure :=
    integrableOn_hilbertSchmidtInner_tilt V (isCompact_closedBall ξ ρ) hBU T.toSubmodule
  have hg0 : ∀ z : E × Grassmannian n E, 0 ≤ (z.2.starProjection - T.starProjection).hilbertSchmidtInner
      (z.2.starProjection - T.starProjection) := fun z => hilbertSchmidtInner_self_nonneg _
  have hzgint : IntegrableOn (fun z : E × Grassmannian n E => ζ z.1 ^ 2 *
      (z.2.starProjection - T.starProjection).hilbertSchmidtInner
        (z.2.starProjection - T.starProjection)) (closedBall ξ ρ ×ˢ univ) V.toMeasure := by
    refine hgint.integrable.bdd_mul (c := 1)
      ((((Analysis.ballCutoff_contDiff ξ (ρ / 2) ρ).continuous.comp continuous_fst).pow 2
        ).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    obtain ⟨hz0, hz1⟩ := hζ01 z.1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith
  have hB2 : ∫ z in closedBall ξ (ρ / 2) ×ˢ (univ : Set (Grassmannian n E)),
      (z.2.starProjection - T.starProjection).hilbertSchmidtInner
        (z.2.starProjection - T.starProjection) ∂V.toMeasure ≤
      ∫ z in closedBall ξ ρ ×ˢ (univ : Set (Grassmannian n E)), ζ z.1 ^ 2 *
        (z.2.starProjection - T.starProjection).hilbertSchmidtInner
          (z.2.starProjection - T.starProjection) ∂V.toMeasure := by
    calc _ = ∫ z in closedBall ξ (ρ / 2) ×ˢ (univ : Set (Grassmannian n E)), ζ z.1 ^ 2 *
          (z.2.starProjection - T.starProjection).hilbertSchmidtInner
            (z.2.starProjection - T.starProjection) ∂V.toMeasure :=
          setIntegral_congr_fun (measurableSet_closedBall.prod MeasurableSet.univ)
            fun z hz => by rw [hζ1 z.1 hz.1]; ring
      _ ≤ _ := setIntegral_mono_set hzgint
          (ae_of_all _ fun z => mul_nonneg (sq_nonneg _) (hg0 z))
          (prod_mono (closedBall_subset_closedBall (by linarith)) subset_rfl).eventuallyLE
  have hperp : ∀ v : E, ‖T.toSubmoduleᗮ.starProjection v‖ =
      infDist v (T.toSubmodule : Set E) := fun v => by
    rw [Submodule.norm_starProjection_eq_infDist, Submodule.orthogonal_orthogonal]
  have hId : ∫ x in closedBall ξ ρ, (infDist (x - ξ) (T.toSubmodule : Set E) / ρ) ^ 2 ∂V.weight =
      (∫ x in closedBall ξ ρ, ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ ^ 2 ∂V.weight) / ρ ^ 2 := by
    rw [← integral_div]
    congr 1
    funext x
    rw [hperp, div_pow]
  have hHint : Integrable H (V.weight.restrict (closedBall ξ ρ)) :=
    hH.1.integrableOn_compact_subset hBU (isCompact_closedBall ξ ρ)
  have hk2 : Integrable (fun x => ‖H x‖ ^ 2) (V.weight.restrict (closedBall ξ ρ)) := by
    refine ⟨hHint.aestronglyMeasurable.norm.pow 2, ?_⟩
    simp only [HasFiniteIntegral, enorm_pow, enorm_norm]
    exact hHfin
  have hk : ∫⁻ x in closedBall ξ ρ, ‖H x‖ₑ ^ 2 ∂V.weight =
      ENNReal.ofReal (∫ x in closedBall ξ ρ, ‖H x‖ ^ 2 ∂V.weight) := by
    rw [ofReal_integral_eq_lintegral_ofReal hk2 (ae_of_all _ fun x => sq_nonneg _)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have htilt := tiltExcess_eq_ofReal_integral V (by positivity : (0 : ℝ) < ρ / 2) hBUh T
  have hIk0 : 0 ≤ ∫ x in closedBall ξ ρ, ‖H x‖ ^ 2 ∂V.weight :=
    integral_nonneg fun x => sq_nonneg _
  have hIw0 : 0 ≤ ∫ x in closedBall ξ ρ, ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ ^ 2 ∂V.weight :=
    integral_nonneg fun x => sq_nonneg _
  have hrpow : ρ ^ ((2 : ℝ) - n) = ρ ^ 2 / ρ ^ n := by
    rw [Real.rpow_sub hρ, Real.rpow_two, Real.rpow_natCast]
  have hreal : ((ρ / 2) ^ n)⁻¹ *
      ∫ z in closedBall ξ (ρ / 2) ×ˢ (univ : Set (Grassmannian n E)),
        (z.2.starProjection - T.starProjection).hilbertSchmidtInner
          (z.2.starProjection - T.starProjection) ∂V.toMeasure ≤
      (16 * c₀ ^ 2 + 2) * 2 ^ (n + 1) * (ρ ^ n)⁻¹ *
          ∫ x in closedBall ξ ρ, (infDist (x - ξ) (T.toSubmodule : Set E) / ρ) ^ 2 ∂V.weight +
        (16 * c₀ ^ 2 + 2) * 2 ^ (n + 1) * ρ ^ ((2 : ℝ) - n) *
          ∫ x in closedBall ξ ρ, ‖H x‖ ^ 2 ∂V.weight := by
    have hG := hB2.trans key
    have h2n : ((ρ / 2) ^ n)⁻¹ = 2 ^ n / ρ ^ n := by rw [div_pow, inv_div]
    rw [h2n, hId, hrpow]
    set Iw := ∫ x in closedBall ξ ρ, ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ ^ 2 ∂V.weight
    set IH := ∫ x in closedBall ξ ρ, ‖H x‖ ^ 2 ∂V.weight
    have hρn : 0 < ρ ^ n := by positivity
    have hρ2 : 0 < ρ ^ 2 := by positivity
    calc 2 ^ n / ρ ^ n * _ ≤ 2 ^ n / ρ ^ n * ((16 * c₀ ^ 2 + 2) / ρ ^ 2 * Iw + 2 * ρ ^ 2 * IH) := by
          gcongr
      _ ≤ (16 * c₀ ^ 2 + 2) * 2 ^ (n + 1) * (ρ ^ n)⁻¹ * (Iw / ρ ^ 2) +
          (16 * c₀ ^ 2 + 2) * 2 ^ (n + 1) * (ρ ^ 2 / ρ ^ n) * IH := by
        have h0 : 0 ≤ 2 ^ n / ρ ^ n * ((16 * c₀ ^ 2 + 2) * (Iw / ρ ^ 2) +
            ((16 * c₀ ^ 2 + 2) * 2 - 2) * (ρ ^ 2 * IH)) := by
          have : 0 ≤ (16 * c₀ ^ 2 + 2) * 2 - 2 := by nlinarith [sq_nonneg c₀]
          positivity
        have e : (16 * c₀ ^ 2 + 2) * 2 ^ (n + 1) * (ρ ^ n)⁻¹ * (Iw / ρ ^ 2) +
              (16 * c₀ ^ 2 + 2) * 2 ^ (n + 1) * (ρ ^ 2 / ρ ^ n) * IH -
            2 ^ n / ρ ^ n * ((16 * c₀ ^ 2 + 2) / ρ ^ 2 * Iw + 2 * ρ ^ 2 * IH) =
            2 ^ n / ρ ^ n * ((16 * c₀ ^ 2 + 2) * (Iw / ρ ^ 2) +
              ((16 * c₀ ^ 2 + 2) * 2 - 2) * (ρ ^ 2 * IH)) := by
          field_simp
          ring
        linarith
  have hT0 : 0 ≤ (16 * c₀ ^ 2 + 2) * 2 ^ (n + 1) * (ρ ^ n)⁻¹ *
      ∫ x in closedBall ξ ρ, (infDist (x - ξ) (T.toSubmodule : Set E) / ρ) ^ 2 ∂V.weight :=
    mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)
  have hC0 : 0 ≤ (16 * c₀ ^ 2 + 2) * 2 ^ (n + 1) * ρ ^ ((2 : ℝ) - n) := by positivity
  rw [htilt, hk, ← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_add hT0 (mul_nonneg hC0 hIk0)]
  exact ENNReal.ofReal_le_ofReal hreal

end DifferentialGeometry.Analysis.GeometricMeasure.Allard

end
