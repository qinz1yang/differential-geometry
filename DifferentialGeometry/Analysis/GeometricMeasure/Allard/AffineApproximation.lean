/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Monotonicity.DensityBounds
public import DifferentialGeometry.Analysis.GeometricMeasure.Allard.GraphTangentialEstimate

@[expose] public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.Allard

open Varifold
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

private theorem exists_finset_net_of_measure_closedBall_ge : ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) (S E : Set X) (r a b : ℝ), 0 < r → 0 < a → 0 ≤ b → μ E ≤ ENNReal.ofReal b → (∀ y ∈ S, closedBall y r ⊆ E ∧ ENNReal.ofReal a ≤ μ (closedBall y r)) → ∃ F : Finset X, (↑F : Set X) ⊆ S ∧ (F.card : ℝ) * a ≤ b ∧ ∀ y ∈ S, ∃ z ∈ F, dist y z ≤ 2 * r := by
  intro X _ _ _ μ S E r a b hr ha hb hE hS
  classical
  have hbound : ∀ G : Finset X, (↑G : Set X) ⊆ S →
      (↑G : Set X).PairwiseDisjoint (fun z => closedBall z r) → (G.card : ℝ) * a ≤ b := by
    intro G hGS hGd
    have key : (G.card : ℝ≥0∞) * ENNReal.ofReal a ≤ ENNReal.ofReal b :=
      calc (G.card : ℝ≥0∞) * ENNReal.ofReal a = ∑ _z ∈ G, ENNReal.ofReal a := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ G, μ (closedBall z r) := Finset.sum_le_sum fun z hz => (hS z (hGS hz)).2
        _ = μ (⋃ z ∈ G, closedBall z r) :=
            (measure_biUnion_finset hGd fun z _ => measurableSet_closedBall).symm
        _ ≤ μ E := measure_mono (Set.iUnion₂_subset fun z hz => (hS z (hGS hz)).1)
        _ ≤ ENNReal.ofReal b := hE
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at key
    exact (ENNReal.ofReal_le_ofReal_iff hb).1 key
  let C : Set ℕ := {k | ∃ G : Finset X, (↑G : Set X) ⊆ S ∧
    (↑G : Set X).PairwiseDisjoint (fun z => closedBall z r) ∧ G.card = k}
  have hCne : C.Nonempty := ⟨0, ∅, by simp, by simp, rfl⟩
  have hCbdd : BddAbove C := by
    refine ⟨⌊b / a⌋₊, ?_⟩
    rintro k ⟨G, hGS, hGd, rfl⟩
    exact Nat.le_floor ((le_div_iff₀ ha).2 (hbound G hGS hGd))
  obtain ⟨F, hFS, hFd, hFcard⟩ := Nat.sSup_mem hCne hCbdd
  refine ⟨F, hFS, hbound F hFS hFd, ?_⟩
  intro y hy
  by_contra! hfar
  have hyF : y ∉ F := fun h => by
    have := hfar y h
    rw [dist_self] at this
    linarith
  have hmem : (insert y F).card ∈ C := by
    refine ⟨insert y F, ?_, ?_, rfl⟩
    · rw [Finset.coe_insert]
      exact Set.insert_subset hy hFS
    · rw [Finset.coe_insert]
      exact hFd.insert fun z hz _ => closedBall_disjoint_closedBall (by linarith [hfar z hz])
  have hle := le_csSup hCbdd hmem
  rw [Finset.card_insert_of_notMem hyF, hFcard] at hle
  omega

private theorem lintegral_normal_sq_le_conical : ∀ (n ℓ : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (P : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (y : EuclideanSpace ℝ (Fin (n + ℓ))) (s : ℝ), 0 < s → ∫⁻ x in closedBall y s, ENNReal.ofReal (‖(x - y) - P x (x - y)‖ ^ 2) ∂μ ≤ ENNReal.ofReal (s ^ (n + 2)) * ∫⁻ x in closedBall y s, ENNReal.ofReal (‖(x - y) - P x (x - y)‖ ^ 2 / ‖x - y‖ ^ (n + 2)) ∂μ := by
  intro n ℓ μ P y s hs
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_closedBall fun x hx => ?_
  rw [← ENNReal.ofReal_mul (pow_nonneg hs.le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hds : ‖x - y‖ ≤ s := by rwa [mem_closedBall, dist_eq_norm] at hx
    have hpow : 0 < ‖x - y‖ ^ (n + 2) := pow_pos hd _
    calc ‖(x - y) - P x (x - y)‖ ^ 2
        = ‖x - y‖ ^ (n + 2) * (‖(x - y) - P x (x - y)‖ ^ 2 / ‖x - y‖ ^ (n + 2)) :=
          (mul_div_cancel₀ _ hpow.ne').symm
      _ ≤ s ^ (n + 2) * (‖(x - y) - P x (x - y)‖ ^ 2 / ‖x - y‖ ^ (n + 2)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le hds _)
            (div_nonneg (sq_nonneg _) hpow.le)

private theorem exists_good_tangent_point : ∀ (n ℓ : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (P : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))), AEStronglyMeasurable P μ → (∀ᵐ x ∂μ, ∃ T : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))), Module.finrank ℝ T = n ∧ P x = T.starProjection) → ∀ (ξ : EuclideanSpace ℝ (Fin (n + ℓ))) (s R K lam : ℝ) (F : Finset (EuclideanSpace ℝ (Fin (n + ℓ)))), 0 < lam → s ≤ R → (∀ y ∈ F, ∫⁻ x in closedBall ξ R, ENNReal.ofReal (‖(x - y) - P x (x - y)‖ ^ 2) ∂μ ≤ ENNReal.ofReal K) → ENNReal.ofReal ((F.card : ℝ) * K) < ENNReal.ofReal lam * μ (closedBall ξ s) → ∃ x₀ ∈ closedBall ξ s, ∃ T : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))), Module.finrank ℝ T = n ∧ P x₀ = T.starProjection ∧ ∀ y ∈ F, ‖(x₀ - y) - T.starProjection (x₀ - y)‖ ^ 2 < lam := by
  intro n ℓ μ P hP hT ξ s R K lam F hlam hsR hK hlt
  by_contra! hcon
  have hmeas : ∀ y : EuclideanSpace ℝ (Fin (n + ℓ)),
      AEMeasurable (fun x => ENNReal.ofReal (‖(x - y) - P x (x - y)‖ ^ 2)) μ := by
    intro y
    have hPy : AEStronglyMeasurable (fun x => P x (x - y)) μ :=
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))).aestronglyMeasurable_comp₂ hP
        (continuous_id.sub continuous_const).aestronglyMeasurable
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      (((continuous_id.sub continuous_const).aestronglyMeasurable.sub hPy).norm.aemeasurable.pow_const 2)
  have hsum : ∫⁻ x in closedBall ξ R, ∑ y ∈ F, ENNReal.ofReal (‖(x - y) - P x (x - y)‖ ^ 2) ∂μ ≤
      ENNReal.ofReal ((F.card : ℝ) * K) := by
    rw [lintegral_finsetSum' F fun y _ => (hmeas y).restrict,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    calc ∑ y ∈ F, ∫⁻ x in closedBall ξ R, ENNReal.ofReal (‖(x - y) - P x (x - y)‖ ^ 2) ∂μ
        ≤ ∑ _y ∈ F, ENNReal.ofReal K := Finset.sum_le_sum hK
      _ = F.card * ENNReal.ofReal K := by rw [Finset.sum_const, nsmul_eq_mul]
  have hae : ∀ᵐ x ∂μ.restrict (closedBall ξ s),
      ENNReal.ofReal lam ≤ ∑ y ∈ F, ENNReal.ofReal (‖(x - y) - P x (x - y)‖ ^ 2) := by
    filter_upwards [ae_restrict_of_ae hT, ae_restrict_mem measurableSet_closedBall]
      with x ⟨T, hTn, hPT⟩ hx
    obtain ⟨y, hyF, hy⟩ := hcon x hx T hTn hPT
    calc ENNReal.ofReal lam ≤ ENNReal.ofReal (‖(x - y) - P x (x - y)‖ ^ 2) := by
          rw [hPT]; exact ENNReal.ofReal_le_ofReal hy
      _ ≤ ∑ y ∈ F, ENNReal.ofReal (‖(x - y) - P x (x - y)‖ ^ 2) :=
          Finset.single_le_sum (f := fun y => ENNReal.ofReal (‖(x - y) - P x (x - y)‖ ^ 2))
            (fun _ _ => zero_le) hyF
  refine absurd hlt (not_lt.mpr ?_)
  calc ENNReal.ofReal lam * μ (closedBall ξ s)
      = ∫⁻ _ in closedBall ξ s, ENNReal.ofReal lam ∂μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in closedBall ξ s, ∑ y ∈ F, ENNReal.ofReal (‖(x - y) - P x (x - y)‖ ^ 2) ∂μ :=
        lintegral_mono_ae hae
    _ ≤ ∫⁻ x in closedBall ξ R, ∑ y ∈ F, ENNReal.ofReal (‖(x - y) - P x (x - y)‖ ^ 2) ∂μ :=
        lintegral_mono_set (closedBall_subset_closedBall hsR)
    _ ≤ ENNReal.ofReal ((F.card : ℝ) * K) := hsum

private theorem infDist_le_of_net_plane : ∀ (n ℓ : ℕ) (T : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))) (ξ x₀ : EuclideanSpace ℝ (Fin (n + ℓ))) (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (F : Finset (EuclideanSpace ℝ (Fin (n + ℓ)))) (a b : ℝ), ‖x₀ - ξ‖ ≤ a → (∀ y ∈ F, ‖(x₀ - y) - T.starProjection (x₀ - y)‖ ≤ b) → (∀ x ∈ S, ∃ y ∈ F, dist x y ≤ a) → ∀ x ∈ S, infDist (x - ξ) (T : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ b + 2 * a := by
  intro n ℓ T ξ x₀ S F a b hx₀ hF hS x hx
  obtain ⟨y, hyF, hxy⟩ := hS x hx
  have ht : -T.starProjection (x₀ - y) ∈ T := T.neg_mem (T.starProjection_apply_mem _)
  have hid : (x - ξ) - -T.starProjection (x₀ - y) =
      (x - y) + (x₀ - ξ) - ((x₀ - y) - T.starProjection (x₀ - y)) := by abel
  have h₁ := norm_sub_le ((x - y) + (x₀ - ξ)) ((x₀ - y) - T.starProjection (x₀ - y))
  have h₂ := norm_add_le (x - y) (x₀ - ξ)
  rw [dist_eq_norm] at hxy
  have h₃ := hF y hyF
  calc infDist (x - ξ) (T : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ dist (x - ξ) (-T.starProjection (x₀ - y)) :=
        infDist_le_dist_of_mem ht
    _ = ‖(x - y) + (x₀ - ξ) - ((x₀ - y) - T.starProjection (x₀ - y))‖ := by
        rw [dist_eq_norm, hid]
    _ ≤ b + 2 * a := by linarith

section TiltHeight

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem tangentialDivergence_height_test_field_eq {ζ : E → ℝ} {ξ x : E}
    (S T : Grassmannian n E) (hζ : DifferentiableAt ℝ ζ x) :
    tangentialDivergence (fun y => ζ y ^ 2 • T.toSubmoduleᗮ.starProjection (y - ξ)) x S =
      ζ x ^ 2 * ((S.starProjection - T.starProjection).hilbertSchmidtInner
          (S.starProjection - T.starProjection) / 2) +
        2 * ζ x * fderiv ℝ ζ x
          ((S.starProjection - T.starProjection) (T.toSubmoduleᗮ.starProjection (x - ξ))) := by
  have hsq : HasFDerivAt (fun y => ζ y ^ 2) ((2 * ζ x) • fderiv ℝ ζ x) x := by
    simpa using hζ.hasFDerivAt.pow 2
  have hlin : HasFDerivAt (fun y => T.toSubmoduleᗮ.starProjection (y - ξ))
      T.toSubmoduleᗮ.starProjection x :=
    (T.toSubmoduleᗮ.starProjection.hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const ξ)).congr_fderiv (ContinuousLinearMap.comp_id _)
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
  have hrk : (((2 * ζ x) • fderiv ℝ ζ x).smulRight
      (T.toSubmoduleᗮ.starProjection (x - ξ))).toLinearMap ∘ₗ S.starProjection.toLinearMap =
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
    Analysis.ballCutoffFDerivBound (ρ / 2) ρ =
      Analysis.CutoffProfile.derivBound * (8 / 3) / ρ := by
  rw [Analysis.ballCutoffFDerivBound]
  have h : ρ ^ 2 - (ρ / 2) ^ 2 = 3 / 4 * ρ ^ 2 := by ring
  rw [h]
  field_simp
  ring

variable [MeasurableSpace E] [BorelSpace E] {U : Set E}

theorem integral_tilt_le_height_add_l1_meanCurvature {V : Varifold n U} {H : E → E}
    (hH : V.hasMeanCurvature H) {ξ : E} {ρ h : ℝ} (hρ : 0 < ρ) (hBU : closedBall ξ ρ ⊆ U)
    (T : Grassmannian n E)
    (hheight : ∀ x ∈ V.supportInDomain ∩ closedBall ξ ρ,
      infDist (x - ξ) (T.toSubmodule : Set E) ≤ h) :
    ∫ z in closedBall ξ (ρ / 2) ×ˢ (univ : Set (Grassmannian n E)),
        (z.2.starProjection - T.starProjection).hilbertSchmidtInner
          (z.2.starProjection - T.starProjection) ∂V.toMeasure ≤
      16 * (Analysis.CutoffProfile.derivBound * (8 / 3)) ^ 2 * (ρ ^ 2)⁻¹ *
          ∫ x in closedBall ξ ρ, infDist (x - ξ) (T.toSubmodule : Set E) ^ 2 ∂V.weight +
        4 * h * ∫ x in closedBall ξ ρ, ‖H x‖ ∂V.weight := by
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
  have hζ1 : ∀ x ∈ closedBall ξ (ρ / 2), ζ x = 1 := fun x hx =>
    Analysis.ballCutoff_eq_one_of_mem_closedBall h0 hlt hx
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
    calc ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ ≤
          ‖T.toSubmoduleᗮ.starProjection‖ * ‖x - ξ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖x - ξ‖ := by gcongr; exact Submodule.starProjection_norm_le _
      _ = ‖x - ξ‖ := one_mul _
  have hwB : ∀ x ∈ closedBall ξ ρ, ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ ≤ ρ := fun x hx =>
    (hw_le x).trans (by rw [← dist_eq_norm]; exact mem_closedBall.1 hx)
  have hperp : ∀ v : E, ‖T.toSubmoduleᗮ.starProjection v‖ = infDist v (T.toSubmodule : Set E) := by
    intro v
    rw [Submodule.starProjection_orthogonal_val, ← dist_eq_norm,
      Submodule.dist_starProjection_eq_infDist]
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
  have : IsFiniteMeasure
      (V.toMeasure.restrict (closedBall ξ ρ ×ˢ (univ : Set (Grassmannian n E)))) :=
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
    refine Integrable.of_bound
      (((hζcont.comp continuous_fst).pow 2).mul hgcont).aestronglyMeasurable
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
    (hζs.pow 2).smul
      ((T.toSubmoduleᗮ.starProjection).contDiff.comp (contDiff_id.sub contDiff_const))
  have hXout : ∀ x, x ∉ closedBall ξ ρ →
      ζ x ^ 2 • T.toSubmoduleᗮ.starProjection (x - ξ) = 0 := fun x hx => by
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
          ((z.2.starProjection - T.starProjection)
            (T.toSubmoduleᗮ.starProjection (z.1 - ξ)))) ∂V.toMeasure := by
    rw [Varifold.firstVariation]
    simp_rw [hdiv]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
    have hz1 : z.1 ∉ closedBall ξ ρ := fun h => hz ⟨h, mem_univ _⟩
    rw [hζout z.1 hz1]
    ring
  have hR : ∫ x, inner ℝ (ζ x ^ 2 • T.toSubmoduleᗮ.starProjection (x - ξ)) (H x) ∂V.weight =
      ∫ x in closedBall ξ ρ,
        inner ℝ (ζ x ^ 2 • T.toSubmoduleᗮ.starProjection (x - ξ)) (H x) ∂V.weight :=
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
            ((z.2.starProjection - T.starProjection)
              (T.toSubmoduleᗮ.starProjection (z.1 - ξ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hD) (by positivity)
    have e : 1 / 4 * (ζ z.1 ^ 2 * g) + 4 * c₀ ^ 2 / ρ ^ 2 * w ^ 2 -
        2 * ζ z.1 * (c₀ / ρ * (Real.sqrt g * w)) =
        (ζ z.1 * Real.sqrt g / 2 - 2 * c₀ / ρ * w) ^ 2 := by
      linear_combination (-(1 / 4) * ζ z.1 ^ 2) * hsq
    nlinarith [sq_nonneg (ζ z.1 * Real.sqrt g / 2 - 2 * c₀ / ρ * w)]
  have hXH_bd : ∀ᵐ x ∂(V.weight.restrict (closedBall ξ ρ)),
      -inner ℝ (ζ x ^ 2 • T.toSubmoduleᗮ.starProjection (x - ξ)) (H x) ≤ h * ‖H x‖ := by
    filter_upwards [ae_restrict_of_ae (ae_mem_supportInDomain V),
      ae_restrict_mem measurableSet_closedBall] with x hxs hxB
    obtain ⟨hz0, hz1⟩ := hζ01 x
    have hz2 : ζ x ^ 2 ≤ 1 := by nlinarith
    have hwx : ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ ≤ h := by
      rw [hperp]
      exact hheight x ⟨hxs, hxB⟩
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    calc ζ x ^ 2 * ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ * ‖H x‖ ≤ 1 * h * ‖H x‖ := by
          gcongr
      _ = h * ‖H x‖ := by ring
  have hwμ : ∫ z in closedBall ξ ρ ×ˢ (univ : Set (Grassmannian n E)),
      ‖T.toSubmoduleᗮ.starProjection (z.1 - ξ)‖ ^ 2 ∂V.toMeasure =
      ∫ x in closedBall ξ ρ, ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ ^ 2 ∂V.weight :=
    (setIntegral_weight_eq V measurableSet_closedBall hh2.aestronglyMeasurable).symm
  have hh2μ : Integrable
      (fun z : E × Grassmannian n E => ‖T.toSubmoduleᗮ.starProjection (z.1 - ξ)‖ ^ 2)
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
        ((z.2.starProjection - T.starProjection)
          (T.toSubmoduleᗮ.starProjection (z.1 - ξ))) ∂V.toMeasure ≤
      1 / 4 * ∫ z in closedBall ξ ρ ×ˢ (univ : Set (Grassmannian n E)), ζ z.1 ^ 2 *
          (z.2.starProjection - T.starProjection).hilbertSchmidtInner
            (z.2.starProjection - T.starProjection) ∂V.toMeasure +
        4 * c₀ ^ 2 / ρ ^ 2 *
          ∫ x in closedBall ξ ρ, ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ ^ 2 ∂V.weight := by
    have h := integral_mono hbi.neg
      ((hzg.const_mul (1 / 4)).add (hh2μ.const_mul (4 * c₀ ^ 2 / ρ ^ 2))) hb_bd
    simp only [Pi.neg_apply, Pi.add_apply] at h
    rwa [integral_neg, integral_add (hzg.const_mul _) (hh2μ.const_mul _), integral_const_mul,
      integral_const_mul, hwμ] at h
  have e3 : -∫ x in closedBall ξ ρ,
      inner ℝ (ζ x ^ 2 • T.toSubmoduleᗮ.starProjection (x - ξ)) (H x) ∂V.weight ≤
      h * ∫ x in closedBall ξ ρ, ‖H x‖ ∂V.weight := by
    rw [← integral_neg, ← integral_const_mul]
    exact integral_mono_ae hXH.neg (hHint.norm.const_mul h) hXH_bd
  have hid := hFV
  rw [hL, hR, e1] at hid
  have key : ∫ z in closedBall ξ ρ ×ˢ (univ : Set (Grassmannian n E)), ζ z.1 ^ 2 *
      (z.2.starProjection - T.starProjection).hilbertSchmidtInner
        (z.2.starProjection - T.starProjection) ∂V.toMeasure ≤
      16 * c₀ ^ 2 / ρ ^ 2 *
          ∫ x in closedBall ξ ρ, ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ ^ 2 ∂V.weight +
        4 * h * ∫ x in closedBall ξ ρ, ‖H x‖ ∂V.weight := by
    have r1 : 16 * c₀ ^ 2 / ρ ^ 2 *
        ∫ x in closedBall ξ ρ, ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ ^ 2 ∂V.weight =
        4 * (4 * c₀ ^ 2 / ρ ^ 2 *
          ∫ x in closedBall ξ ρ, ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ ^ 2 ∂V.weight) := by
      ring
    have r2 : 4 * h * ∫ x in closedBall ξ ρ, ‖H x‖ ∂V.weight =
        4 * (h * ∫ x in closedBall ξ ρ, ‖H x‖ ∂V.weight) := by ring
    linarith
  have hB2 : ∫ z in closedBall ξ (ρ / 2) ×ˢ (univ : Set (Grassmannian n E)),
      (z.2.starProjection - T.starProjection).hilbertSchmidtInner
        (z.2.starProjection - T.starProjection) ∂V.toMeasure ≤
      ∫ z in closedBall ξ ρ ×ˢ (univ : Set (Grassmannian n E)), ζ z.1 ^ 2 *
        (z.2.starProjection - T.starProjection).hilbertSchmidtInner
          (z.2.starProjection - T.starProjection) ∂V.toMeasure := by
    calc ∫ z in closedBall ξ (ρ / 2) ×ˢ (univ : Set (Grassmannian n E)),
          (z.2.starProjection - T.starProjection).hilbertSchmidtInner
            (z.2.starProjection - T.starProjection) ∂V.toMeasure
        = ∫ z in closedBall ξ (ρ / 2) ×ˢ (univ : Set (Grassmannian n E)), ζ z.1 ^ 2 *
            (z.2.starProjection - T.starProjection).hilbertSchmidtInner
              (z.2.starProjection - T.starProjection) ∂V.toMeasure :=
          setIntegral_congr_fun (measurableSet_closedBall.prod MeasurableSet.univ)
            fun z hz => by rw [hζ1 z.1 hz.1]; ring
      _ ≤ _ :=
          setIntegral_mono_set hzg (ae_of_all _ fun z => mul_nonneg (sq_nonneg _) (hg0 z.2))
            (prod_mono (closedBall_subset_closedBall (by linarith)) subset_rfl).eventuallyLE
  have hId : ∫ x in closedBall ξ ρ, infDist (x - ξ) (T.toSubmodule : Set E) ^ 2 ∂V.weight =
      ∫ x in closedBall ξ ρ, ‖T.toSubmoduleᗮ.starProjection (x - ξ)‖ ^ 2 ∂V.weight := by
    congr 1
    funext x
    rw [hperp]
  calc _ ≤ _ := hB2
    _ ≤ _ := key
    _ = _ := by rw [hId]; ring

end TiltHeight

private theorem exists_weight_closedBall_le : ∀ (n ℓ : ℕ), 1 ≤ n → ∀ p : ℝ, (n : ℝ) < p → ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U) (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)))
    (δ ρ : ℝ), 0 < δ → δ ≤ 1 / 4 → V.allardHypotheses H p δ ρ → ∀ y : EuclideanSpace ℝ (Fin (n + ℓ)), ‖y‖ ≤ ρ / 4 →
    ∀ s : ℝ, 0 < s → s ≤ ρ / 2 →
      V.weight (closedBall y s) ≤ ENNReal.ofReal (C₀ * (euclideanUnitBallVolume n * s ^ n)) := by
  intro n ℓ hn p hp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp0 : 0 < p := by linarith
  have hpn : 0 < p - n := sub_pos.2 hp
  have hω : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  obtain ⟨Λ₁, hΛ₁_def⟩ : ∃ Λ₁ : ℝ, Λ₁ = p / (p - n) := ⟨_, rfl⟩
  have hΛ₁ : 0 < Λ₁ := by rw [hΛ₁_def]; exact div_pos hp0 hpn
  obtain ⟨C₀, hC₀_def⟩ : ∃ C₀ : ℝ, C₀ = Real.exp (2 * Λ₁) *
      ((3 / 2) ^ n * (5 / 4) + Real.exp (Λ₁ / 2) * Λ₁ / euclideanUnitBallVolume n) := ⟨_, rfl⟩
  have hC₀ : 0 < C₀ := by rw [hC₀_def]; positivity
  refine ⟨C₀, hC₀, ?_⟩
  intro U V H δ ρ hδ hδ4 hA y hy s hs hsρ
  obtain ⟨hρ, hH, ⟨M, θ, hVM, -⟩, -, hBU, hmass, hK⟩ := hA
  obtain ⟨P, hPm, -, hVP⟩ := hVM.exists_aemeasurable_toMeasure_eq_map
  obtain ⟨Λ, hΛ_def⟩ : ∃ Λ : ℝ, Λ = 4 * p * δ / (p - n) := ⟨_, rfl⟩
  have hΛ : 0 < Λ := by rw [hΛ_def]; exact div_pos (by positivity) hpn
  have hΛΛ₁ : Λ ≤ Λ₁ := by
    rw [hΛ_def, hΛ₁_def]
    exact div_le_div_of_nonneg_right (by nlinarith) hpn.le
  have hκΛ : (p - n) / (4 * p) * Λ = δ := by
    rw [hΛ_def]
    field_simp
  obtain ⟨R, hR_def⟩ : ∃ R : ℝ, R = 2 * ρ / 3 := ⟨_, rfl⟩
  obtain ⟨S, hS_def⟩ : ∃ S : ℝ, S = 3 * ρ / 4 := ⟨_, rfl⟩
  have hR : 0 < R := by rw [hR_def]; positivity
  have hRS : R < S := by rw [hR_def, hS_def]; linarith
  have hRρ : R ≤ ρ := by rw [hR_def]; linarith
  have hsR : s ≤ R := by rw [hR_def]; linarith
  have hball : ∀ t : ℝ, t ≤ S → closedBall y t ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) ρ := by
    intro t ht
    refine closedBall_subset_closedBall' ?_
    rw [dist_zero_right]
    rw [hS_def] at ht
    linarith
  have hSU : closedBall y S ⊆ U := (hball S le_rfl).trans hBU
  have hI : ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) ρ, ‖H x‖ₑ ^ p ∂V.weight < ⊤ := by
    have h1 := hK.trans_lt ENNReal.ofReal_lt_top
    rw [Varifold.scaledLpNorm,
      ENNReal.rpow_lt_top_iff_of_pos (by positivity : (0 : ℝ) < 1 / p)] at h1
    rcases ENNReal.mul_lt_top_iff.1 h1 with h | h | h
    · exact h.2
    · exact absurd h (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hρ) ENNReal.ofReal_ne_top).ne'
    · rw [h]
      exact ENNReal.zero_lt_top
  have hIS : ∫⁻ x in closedBall y S, ‖H x‖ₑ ^ p ∂V.weight < ⊤ :=
    (lintegral_mono_set (hball S le_rfl)).trans_lt hI
  have hKR : V.scaledLpNorm H p y R ≤ ENNReal.ofReal ((p - n) / (4 * p) * Λ) := by
    rw [hκΛ]
    refine le_trans ?_ hK
    unfold Varifold.scaledLpNorm
    exact ENNReal.rpow_le_rpow (mul_le_mul'
      (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hRρ) hpn.le)
      (lintegral_mono_set (hball R hRS.le))) (by positivity)
  obtain ⟨F, G, hF, hG⟩ := lp_monotonicity hPm hVP hH hn hp hR hRS hΛ hSU hIS hKR
  obtain ⟨hFs, -, -, -⟩ := hF s hs hsR
  obtain ⟨-, hFR, -, -⟩ := hF R hR le_rfl
  obtain ⟨hGs, -, -, hid⟩ := hG s R hs hsR le_rfl
  have hexp : 0 ≤ 1 - (n : ℝ) / p := by
    rw [sub_nonneg, div_le_one hp0]
    exact hp.le
  have herr : ∀ t : ℝ, 0 < t → t ≤ R → |F t - 1| ≤ Real.exp (Λ / 2) * Λ / 2 := by
    intro t ht htR
    have h1 : (t / R) ^ (1 - (n : ℝ) / p) ≤ 1 :=
      Real.rpow_le_one (div_nonneg ht.le hR.le) ((div_le_one hR).2 htR) hexp
    calc |F t - 1| ≤ Real.exp (Λ / 2) / 2 * Λ * (t / R) ^ (1 - (n : ℝ) / p) :=
          (hF t ht htR).2.2.1
      _ ≤ Real.exp (Λ / 2) / 2 * Λ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Real.exp (Λ / 2) * Λ / 2 := by ring
  obtain ⟨hR1, hR2⟩ := abs_le.1 (herr R hR le_rfl)
  obtain ⟨hs1, hs2⟩ := abs_le.1 (herr s hs hsR)
  have hint : 0 ≤ ∫ z in (closedBall y R \ closedBall y s) ×ˢ
      (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))),
      ‖z.2.normalProjection (z.1 - y)‖ ^ 2 / ‖z.1 - y‖ ^ (n + 2) ∂V.toMeasure :=
    integral_nonneg fun z => by positivity
  have hGI := mul_nonneg ((Real.exp_pos (-Λ)).le.trans hGs) hint
  have hmass_le : ∀ t : ℝ, t ≤ S →
      V.weight (closedBall y t) ≤ ENNReal.ofReal ((1 + δ) * (euclideanUnitBallVolume n * ρ ^ n)) :=
    fun t ht => (measure_mono (hball t ht)).trans hmass
  have h32 : (3 / 2) ^ n * R ^ n = ρ ^ n := by
    rw [← mul_pow, hR_def]
    congr 1
    ring
  have hqR0 : 0 ≤ (V.weight (closedBall y R)).toReal / R ^ n :=
    div_nonneg ENNReal.toReal_nonneg (pow_pos hR n).le
  have hqs0 : 0 ≤ (V.weight (closedBall y s)).toReal / s ^ n :=
    div_nonneg ENNReal.toReal_nonneg (pow_pos hs n).le
  have hqR : (V.weight (closedBall y R)).toReal / R ^ n ≤
      5 / 4 * euclideanUnitBallVolume n * (3 / 2) ^ n := by
    have h1 := ENNReal.toReal_le_of_le_ofReal (by positivity) (hmass_le R hRS.le)
    rw [div_le_iff₀ (pow_pos hR n)]
    calc (V.weight (closedBall y R)).toReal ≤ (1 + δ) * (euclideanUnitBallVolume n * ρ ^ n) := h1
      _ ≤ 5 / 4 * (euclideanUnitBallVolume n * ρ ^ n) := by gcongr; linarith
      _ = 5 / 4 * euclideanUnitBallVolume n * ((3 / 2) ^ n * R ^ n) := by rw [h32]; ring
      _ = 5 / 4 * euclideanUnitBallVolume n * (3 / 2) ^ n * R ^ n := by ring
  have hFq : F s * ((V.weight (closedBall y s)).toReal / s ^ n) ≤
      Real.exp Λ * (5 / 4 * euclideanUnitBallVolume n * (3 / 2) ^ n) + Real.exp (Λ / 2) * Λ := by
    have h1 : F R * ((V.weight (closedBall y R)).toReal / R ^ n) ≤
        Real.exp Λ * (5 / 4 * euclideanUnitBallVolume n * (3 / 2) ^ n) :=
      mul_le_mul hFR hqR hqR0 (Real.exp_pos Λ).le
    linarith
  have hq : (V.weight (closedBall y s)).toReal / s ^ n ≤ Real.exp Λ *
      (Real.exp Λ * (5 / 4 * euclideanUnitBallVolume n * (3 / 2) ^ n) + Real.exp (Λ / 2) * Λ) := by
    calc (V.weight (closedBall y s)).toReal / s ^ n
        = Real.exp Λ * (Real.exp (-Λ) * ((V.weight (closedBall y s)).toReal / s ^ n)) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp Λ * (F s * ((V.weight (closedBall y s)).toReal / s ^ n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFs hqs0) (Real.exp_pos Λ).le
      _ ≤ _ := mul_le_mul_of_nonneg_left hFq (Real.exp_pos Λ).le
  have hC : Real.exp Λ *
      (Real.exp Λ * (5 / 4 * euclideanUnitBallVolume n * (3 / 2) ^ n) + Real.exp (Λ / 2) * Λ) ≤
        C₀ * euclideanUnitBallVolume n := by
    have e1 : Real.exp Λ * Real.exp Λ ≤ Real.exp (2 * Λ₁) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have e2 : Real.exp Λ * Real.exp (Λ / 2) ≤ Real.exp (2 * Λ₁) * Real.exp (Λ₁ / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have hX : 0 ≤ 5 / 4 * euclideanUnitBallVolume n * (3 / 2) ^ n := by positivity
    calc Real.exp Λ *
          (Real.exp Λ * (5 / 4 * euclideanUnitBallVolume n * (3 / 2) ^ n) + Real.exp (Λ / 2) * Λ)
        = Real.exp Λ * Real.exp Λ * (5 / 4 * euclideanUnitBallVolume n * (3 / 2) ^ n) +
            Real.exp Λ * Real.exp (Λ / 2) * Λ := by ring
      _ ≤ Real.exp (2 * Λ₁) * (5 / 4 * euclideanUnitBallVolume n * (3 / 2) ^ n) +
            Real.exp (2 * Λ₁) * Real.exp (Λ₁ / 2) * Λ₁ :=
          add_le_add (mul_le_mul_of_nonneg_right e1 hX)
            (mul_le_mul e2 hΛΛ₁ hΛ.le (by positivity))
      _ = C₀ * euclideanUnitBallVolume n := by
          rw [hC₀_def]
          field_simp
  have hms : (V.weight (closedBall y s)).toReal ≤ C₀ * (euclideanUnitBallVolume n * s ^ n) := by
    have h1 := hq.trans hC
    rw [div_le_iff₀ (pow_pos hs n)] at h1
    calc (V.weight (closedBall y s)).toReal ≤ C₀ * euclideanUnitBallVolume n * s ^ n := h1
      _ = C₀ * (euclideanUnitBallVolume n * s ^ n) := mul_assoc _ _ _
  have hfin : V.weight (closedBall y s) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hmass_le s (by rw [hS_def]; linarith))
  exact (ENNReal.le_ofReal_iff_toReal_le hfin (by positivity)).2 hms

private theorem exists_tilt_le_height_add_scaledLpNorm : ∀ (n ℓ : ℕ), 1 ≤ n → ∀ p : ℝ, (n : ℝ) < p → ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U) (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (δ ρ : ℝ), 0 < δ → δ ≤ 1 / 4 → V.allardHypotheses H p δ ρ → ∀ ξ ∈ V.supportInDomain ∩ closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (δ * ρ), ∀ σ : ℝ, 0 < σ → σ ≤ 2 * δ * ρ → ∀ T : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))), ENNReal.ofReal (C₂⁻¹ * Real.sqrt ((σ ^ n)⁻¹ * ∫ z in closedBall ξ (σ / 2) ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))), (z.2.starProjection - T.starProjection).hilbertSchmidtInner (z.2.starProjection - T.starProjection) ∂V.toMeasure)) ≤ ENNReal.ofReal σ⁻¹ * V.heightSup ξ σ T + V.scaledLpNorm H p ξ σ := by
  intro n ℓ hn p hp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 - 1 / p := by
    have : 1 / p ≤ 1 := by rw [div_le_one hp0]; linarith
    linarith
  obtain ⟨C₀, hC₀, hmass⟩ := exists_weight_closedBall_le n ℓ hn p hp
  have hω : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  obtain ⟨c, hc, hc_def⟩ : ∃ c : ℝ, 0 < c ∧ c = C₀ * euclideanUnitBallVolume n := ⟨_, mul_pos hC₀ hω, rfl⟩
  obtain ⟨c', hc', hc'_def⟩ : ∃ c' : ℝ, 0 < c' ∧ c' = c ^ (1 - 1 / p) :=
    ⟨_, Real.rpow_pos_of_pos hc _, rfl⟩
  set K₀ : ℝ := 16 * (Analysis.CutoffProfile.derivBound * (8 / 3)) ^ 2 with hK₀
  obtain ⟨D, hD1, hD2⟩ : ∃ D : ℝ, K₀ * c ≤ D ∧ 2 * c' ≤ D :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD2
  refine ⟨Real.sqrt D, Real.sqrt_pos.2 hDpos, ?_⟩
  intro U V H δ ρ hδ hδ4 hA ξ hξ σ hσ hσρ T
  have hA' := hA
  obtain ⟨hρ, hGMC, -, -, hBU, -, hK0⟩ := hA'
  have hξn : ‖ξ‖ ≤ δ * ρ := by
    have := hξ.2
    rwa [mem_closedBall, dist_zero_right] at this
  have hδρ : δ * ρ ≤ ρ / 4 := by nlinarith
  have hσρ2 : σ ≤ ρ / 2 := by nlinarith
  have hBB : closedBall ξ σ ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) ρ := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_closedBall, dist_zero_right]
    calc ‖x‖ = ‖(x - ξ) + ξ‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - ξ‖ + ‖ξ‖ := norm_add_le _ _
      _ ≤ σ + δ * ρ := add_le_add hx hξn
      _ ≤ ρ := by linarith
  have hs_le : V.heightSup ξ σ T ≤ ENNReal.ofReal σ := by
    refine iSup₂_le fun x hx => ENNReal.ofReal_le_ofReal ?_
    have hx2 : ‖x - ξ‖ ≤ σ := by
      have := hx.2
      rwa [mem_closedBall, dist_eq_norm] at this
    calc infDist (x - ξ) (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ dist (x - ξ) 0 :=
          infDist_le_dist_of_mem T.toSubmodule.zero_mem
      _ = ‖x - ξ‖ := by rw [dist_zero_right]
      _ ≤ σ := hx2
  obtain ⟨h, hh0, hs_eq⟩ : ∃ h : ℝ, 0 ≤ h ∧ V.heightSup ξ σ T = ENNReal.ofReal h :=
    ⟨_, ENNReal.toReal_nonneg,
      (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs_le)).symm⟩
  have hpt : ∀ x ∈ V.supportInDomain ∩ closedBall ξ σ, infDist (x - ξ) (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ h := by
    intro x hx
    have hle : ENNReal.ofReal (infDist (x - ξ) (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ))))) ≤ V.heightSup ξ σ T :=
      le_iSup₂ (f := fun x (_ : x ∈ V.supportInDomain ∩ closedBall ξ σ) =>
        ENNReal.ofReal (infDist (x - ξ) (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ)))))) x hx
    rw [hs_eq] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hh0).1 hle
  set A := ∫⁻ x in closedBall ξ σ, ‖H x‖ₑ ^ p ∂V.weight with hA_def
  have hσp : 0 < σ ^ (p - n) := Real.rpow_pos_of_pos hσ _
  have hKmono : V.scaledLpNorm H p ξ σ ≤ V.scaledLpNorm H p 0 ρ := by
    unfold Varifold.scaledLpNorm
    exact ENNReal.rpow_le_rpow (mul_le_mul'
      (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith)) (sub_nonneg.2 hp.le))
      (lintegral_mono_set hBB)) (by positivity)
  have hK_ne : V.scaledLpNorm H p ξ σ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hKmono.trans hK0)
  have hA_ne : A ≠ ⊤ := by
    intro hAtop
    apply hK_ne
    unfold Varifold.scaledLpNorm
    rw [← hA_def, hAtop,
      ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hσ) ENNReal.ofReal_ne_top).ne']
    exact ENNReal.top_rpow_of_pos (by positivity)
  have hKeq : (V.scaledLpNorm H p ξ σ).toReal = σ ^ ((p - n) / p) * A.toReal ^ (1 / p) := by
    unfold Varifold.scaledLpNorm
    rw [ENNReal.ofReal_rpow_of_pos hσ, ← hA_def, ← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hσp.le,
      Real.mul_rpow hσp.le ENNReal.toReal_nonneg, ← Real.rpow_mul hσ.le]
    congr 2
    ring
  obtain ⟨k, hk0, hk_eq⟩ : ∃ k : ℝ, 0 ≤ k ∧ V.scaledLpNorm H p ξ σ = ENNReal.ofReal k :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hK_ne).symm⟩
  have hAk : A.toReal ^ (1 / p) = σ ^ ((n - p) / p) * k := by
    rw [hk_eq, ENNReal.toReal_ofReal hk0] at hKeq
    rw [hKeq, ← mul_assoc, ← Real.rpow_add hσ]
    have : (n - p) / p + (p - n) / p = 0 := by field_simp; ring
    rw [this, Real.rpow_zero, one_mul]
  have hm : V.weight (closedBall ξ σ) ≤ ENNReal.ofReal (c * σ ^ n) := by
    have := hmass U V H δ ρ hδ hδ4 hA ξ (hξn.trans hδρ) σ hσ hσρ2
    rwa [hc_def, mul_assoc]
  have hfin : V.weight (closedBall ξ σ) < ⊤ := lt_of_le_of_lt hm ENNReal.ofReal_lt_top
  have hm_le : (V.weight (closedBall ξ σ)).toReal ≤ c * σ ^ n :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hm
  have hLA := integral_tilt_le_height_add_l1_meanCurvature hGMC hσ (hBB.trans hBU) T hpt
  rw [← hK₀] at hLA
  have hsupp : ∀ᵐ x ∂V.weight, x ∈ V.supportInDomain := ae_mem_supportInDomain V
  have hheight : ∫ x in closedBall ξ σ, infDist (x - ξ) (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ^ 2 ∂V.weight ≤
      h ^ 2 * (c * σ ^ n) := by
    have hae : ∀ᵐ x ∂(V.weight.restrict (closedBall ξ σ)), x ∈ V.supportInDomain ∩ closedBall ξ σ := by
      filter_upwards [ae_restrict_of_ae hsupp, ae_restrict_mem measurableSet_closedBall]
        with x hx1 hx2
      exact ⟨hx1, hx2⟩
    have : IsFiniteMeasure (V.weight.restrict (closedBall ξ σ)) :=
      isFiniteMeasure_restrict.2 hfin.ne
    calc ∫ x in closedBall ξ σ, infDist (x - ξ) (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ^ 2 ∂V.weight
        ≤ ∫ x in closedBall ξ σ, h ^ 2 ∂V.weight := by
          apply integral_mono_of_nonneg
          · exact Eventually.of_forall fun x => sq_nonneg _
          · exact integrable_const _
          · filter_upwards [hae] with x hx
            exact pow_le_pow_left₀ infDist_nonneg (hpt x hx) 2
      _ = h ^ 2 * (V.weight (closedBall ξ σ)).toReal := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
      _ ≤ h ^ 2 * (c * σ ^ n) := mul_le_mul_of_nonneg_left hm_le (by positivity)
  have hHolder : ∫ x in closedBall ξ σ, ‖H x‖ ∂V.weight ≤
      A.toReal ^ (1 / p) * (V.weight (closedBall ξ σ)).toReal ^ (1 - 1 / p) := by
    by_cases hg : AEStronglyMeasurable (fun x => ‖H x‖) (V.weight.restrict (closedBall ξ σ))
    · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => norm_nonneg _) hg]
      have hcongr : ∫⁻ x in closedBall ξ σ, ENNReal.ofReal ‖H x‖ ∂V.weight =
          ∫⁻ x in closedBall ξ σ, ‖H x‖ₑ ∂V.weight := by
        congr 1; ext x; exact ofReal_norm (H x)
      rw [hcongr]
      have key := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ
        (μ := V.weight.restrict (closedBall ξ σ)) (f := fun x => ‖H x‖) one_pos
        (by linarith : (1 : ℝ) ≤ p) hg
      simp only [eLpNorm'_eq_lintegral_enorm, enorm_norm, ENNReal.rpow_one, div_one,
        Measure.restrict_apply_univ] at key
      rw [← hA_def] at key
      have hR : A ^ (1 / p) * V.weight (closedBall ξ σ) ^ (1 - 1 / p) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hA_ne)
          (ENNReal.rpow_ne_top_of_nonneg hq hfin.ne)
      calc (∫⁻ x in closedBall ξ σ, ‖H x‖ₑ ∂V.weight).toReal
          ≤ (A ^ (1 / p) * V.weight (closedBall ξ σ) ^ (1 - 1 / p)).toReal :=
            ENNReal.toReal_mono hR key
        _ = A.toReal ^ (1 / p) * (V.weight (closedBall ξ σ)).toReal ^ (1 - 1 / p) := by
            rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow]
    · rw [integral_undef (fun hi => hg hi.aestronglyMeasurable)]
      positivity
  have hcurv : ∫ x in closedBall ξ σ, ‖H x‖ ∂V.weight ≤ c' * k * σ ^ (n - 1) := by
    calc ∫ x in closedBall ξ σ, ‖H x‖ ∂V.weight
        ≤ A.toReal ^ (1 / p) * (V.weight (closedBall ξ σ)).toReal ^ (1 - 1 / p) := hHolder
      _ ≤ A.toReal ^ (1 / p) * (c * σ ^ n) ^ (1 - 1 / p) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg hm_le hq)
            (by positivity)
      _ = c' * k * σ ^ (n - 1) := by
          rw [hAk, hc'_def, Real.mul_rpow hc.le (by positivity), ← Real.rpow_natCast σ n,
            ← Real.rpow_mul hσ.le]
          have hpow : (σ : ℝ) ^ (n - 1 : ℕ) = σ ^ ((n : ℝ) - 1) := by
            rw [← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]
          rw [hpow]
          have : σ ^ ((n - p) / p) * k * (c ^ (1 - 1 / p) * σ ^ ((n : ℝ) * (1 - 1 / p)))
              = c ^ (1 - 1 / p) * k * (σ ^ ((n - p) / p) * σ ^ ((n : ℝ) * (1 - 1 / p))) := by
            ring
          rw [this, ← Real.rpow_add hσ]
          congr 2
          field_simp
          ring
  set X := ∫ z in closedBall ξ (σ / 2) ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))),
    (z.2.starProjection - T.starProjection).hilbertSchmidtInner
      (z.2.starProjection - T.starProjection) ∂V.toMeasure with hX_def
  have hX : X ≤ K₀ * (σ ^ 2)⁻¹ * (h ^ 2 * (c * σ ^ n)) + 4 * h * (c' * k * σ ^ (n - 1)) := by
    have h1 : K₀ * (σ ^ 2)⁻¹ * ∫ x in closedBall ξ σ, infDist (x - ξ) (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ^ 2
        ∂V.weight ≤ K₀ * (σ ^ 2)⁻¹ * (h ^ 2 * (c * σ ^ n)) :=
      mul_le_mul_of_nonneg_left hheight (by positivity)
    have h2 : 4 * h * ∫ x in closedBall ξ σ, ‖H x‖ ∂V.weight ≤ 4 * h * (c' * k * σ ^ (n - 1)) :=
      mul_le_mul_of_nonneg_left hcurv (by positivity)
    linarith
  obtain ⟨a, ha0, ha_def⟩ : ∃ a : ℝ, 0 ≤ a ∧ a = σ⁻¹ * h := ⟨_, by positivity, rfl⟩
  have hE : (σ ^ n)⁻¹ * (K₀ * (σ ^ 2)⁻¹ * (h ^ 2 * (c * σ ^ n)) + 4 * h * (c' * k * σ ^ (n - 1)))
      = K₀ * c * a ^ 2 + 4 * c' * a * k := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [ha_def, Nat.add_sub_cancel]
    field_simp
    ring
  have hcomb : (σ ^ n)⁻¹ * X ≤ D * (a + k) ^ 2 := by
    calc (σ ^ n)⁻¹ * X
        ≤ (σ ^ n)⁻¹ * (K₀ * (σ ^ 2)⁻¹ * (h ^ 2 * (c * σ ^ n)) + 4 * h * (c' * k * σ ^ (n - 1))) :=
          mul_le_mul_of_nonneg_left hX (by positivity)
      _ = K₀ * c * a ^ 2 + 4 * c' * a * k := hE
      _ ≤ D * (a + k) ^ 2 := by
          linarith [mul_nonneg (sub_nonneg.2 hD1) (sq_nonneg a),
            mul_nonneg (mul_nonneg (sub_nonneg.2 hD2) ha0) hk0, mul_nonneg hDpos.le (sq_nonneg k)]
  have hfinal : (Real.sqrt D)⁻¹ * Real.sqrt ((σ ^ n)⁻¹ * X) ≤ σ⁻¹ * h + k := by
    rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 hDpos), ← ha_def]
    calc Real.sqrt ((σ ^ n)⁻¹ * X) ≤ Real.sqrt (D * (a + k) ^ 2) := Real.sqrt_le_sqrt hcomb
      _ = Real.sqrt D * (a + k) := by
          rw [Real.sqrt_mul hDpos.le, Real.sqrt_sq (by positivity)]
  calc ENNReal.ofReal ((Real.sqrt D)⁻¹ * Real.sqrt ((σ ^ n)⁻¹ * X))
      ≤ ENNReal.ofReal (σ⁻¹ * h + k) := ENNReal.ofReal_le_ofReal hfinal
    _ = ENNReal.ofReal σ⁻¹ * V.heightSup ξ σ T + V.scaledLpNorm H p ξ σ := by
        rw [ENNReal.ofReal_add (by positivity) hk0, ENNReal.ofReal_mul (by positivity), hs_eq,
          hk_eq]

private theorem exists_plane_height_le : ∀ (n ℓ : ℕ), 1 ≤ n → ∀ p : ℝ, (n : ℝ) < p →
    ∃ δ₁ C₁ : ℝ, 0 < δ₁ ∧ 0 < C₁ ∧ ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
    (V : Varifold n U) (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (δ ρ : ℝ), 0 < δ → δ ≤ δ₁ →
    V.allardHypotheses H p δ ρ → ∀ ξ ∈ V.supportInDomain ∩ closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (δ * ρ),
    ∀ σ : ℝ, 0 < σ → σ ≤ 2 * δ * ρ → ∃ T : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))),
    ∀ x ∈ V.supportInDomain ∩ closedBall ξ σ,
      infDist (x - ξ) (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ C₁ * δ ^ (1 / (2 * (n : ℝ) + 2)) * σ := by
  intro n ℓ hn p hp
  obtain ⟨δp, Cp, hδp, hδp8, hCp, hCpδp, hpinch⟩ :=
    exists_density_bounds_of_allardHypotheses hn hp
  set ω : ℝ := euclideanUnitBallVolume n
  have hω : 0 < ω := euclideanUnitBallVolume_pos n
  set C₅ : ℝ := 4 ^ (n + 1) * 2 ^ (n + 2) * Cp * ω with hC₅_def
  have hC₅ : 0 < C₅ := by positivity
  set C₆ : ℝ := Real.sqrt (4 * C₅ / ω)
  have hC₆ : 0 < C₆ := Real.sqrt_pos.2 (by positivity)
  have hC₆sq : C₆ ^ 2 = 4 * C₅ / ω := Real.sq_sqrt (by positivity)
  refine ⟨δp, C₆ + 2, hδp, by positivity, ?_⟩
  intro U V H δ ρ hδ hδδp hyp ξ hξ σ hσ hσδ
  have hyp' := hyp
  obtain ⟨-, -, ⟨M, θ, hVM, -⟩, -⟩ := hyp'
  obtain ⟨P, hPm, -, hVP⟩ := hVM.exists_aemeasurable_toMeasure_eq_map
  set tp : EuclideanSpace ℝ (Fin (n + ℓ)) →
      EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)) :=
    fun x => (P x).starProjection with htp
  have hnormal : ∀ x y : EuclideanSpace ℝ (Fin (n + ℓ)),
      (P x).normalProjection (x - y) = (x - y) - tp x (x - y) :=
    fun x y => Submodule.starProjection_orthogonal_val _
  have hρ : 0 < ρ := hyp.1
  obtain ⟨hξS, hξB⟩ := hξ
  have hξn : ‖ξ‖ ≤ δ * ρ := mem_closedBall_zero_iff.1 hξB
  have hδ8 : δ ≤ 1 / 8 := hδδp.trans hδp8
  have hCpδ : Cp * δ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hδδp hCp.le).trans hCpδp
  have h2σ : 2 * σ ≤ ρ / 2 := by nlinarith [mul_le_mul_of_nonneg_right hδ8 hρ.le]
  set α : ℝ := 1 / (2 * (n : ℝ) + 2) with hα_def
  set A : ℝ := δ ^ α with hA_def
  have hA : 0 < A := Real.rpow_pos_of_pos hδ α
  have hA1 : A ≤ 1 := Real.rpow_le_one hδ.le (by linarith) (by positivity)
  have hAσ : A * σ ≤ σ := mul_le_of_le_one_left hσ.le hA1
  have hAδ : A ^ (2 * n + 2) = δ := by
    rw [hA_def, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    have : α * ((2 * n + 2 : ℕ) : ℝ) = 1 := by
      rw [hα_def]; push_cast; field_simp
    rw [this, Real.rpow_one]
  set S := V.supportInDomain ∩ closedBall ξ σ
  have hball : ∀ y ∈ closedBall ξ σ, ‖y‖ ≤ 3 * δ * ρ := by
    intro y hy
    have hyξ : ‖y - ξ‖ ≤ σ := by rw [← dist_eq_norm]; exact mem_closedBall.1 hy
    linarith [norm_sub_norm_le y ξ]
  have hlow : ∀ y ∈ S, ∀ t : ℝ, 0 < t → t ≤ 2 * σ →
      ENNReal.ofReal (1 / 2 * (ω * t ^ n)) ≤ V.weight (closedBall y t) := by
    intro y hy t ht ht2
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      ((hpinch ℓ U V H δ ρ hδ hδδp hyp y (hball y hy.2) t ht (by linarith)).2 hy.1).1
    have : 0 ≤ ω * t ^ n := by positivity
    nlinarith
  have hup : V.weight (closedBall ξ (2 * σ)) ≤ ENNReal.ofReal (2 * (ω * (2 * σ) ^ n)) := by
    refine (hpinch ℓ U V H δ ρ hδ hδδp hyp ξ (hball ξ (mem_closedBall_self hσ.le)) (2 * σ)
      (by linarith) h2σ).1.trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ ω * (2 * σ) ^ n := by positivity
    nlinarith
  set K : ℝ := (2 * σ) ^ (n + 2) * (Cp * ω * δ) with hK_def
  have hK : ∀ y ∈ S, ∫⁻ x in closedBall ξ σ,
      ENNReal.ofReal (‖(x - y) - tp x (x - y)‖ ^ 2) ∂V.weight ≤ ENNReal.ofReal K := by
    intro y hy
    have hsub : closedBall ξ σ ⊆ closedBall y (2 * σ) :=
      closedBall_subset_closedBall' (by rw [dist_comm]; linarith [mem_closedBall.1 hy.2])
    calc ∫⁻ x in closedBall ξ σ, ENNReal.ofReal (‖(x - y) - tp x (x - y)‖ ^ 2)
          ∂V.weight
        ≤ ∫⁻ x in closedBall y (2 * σ),
            ENNReal.ofReal (‖(x - y) - tp x (x - y)‖ ^ 2) ∂V.weight :=
          lintegral_mono_set hsub
      _ ≤ ENNReal.ofReal ((2 * σ) ^ (n + 2)) * ∫⁻ x in closedBall y (2 * σ),
            ENNReal.ofReal (‖(x - y) - tp x (x - y)‖ ^ 2 / ‖x - y‖ ^ (n + 2))
              ∂V.weight :=
          lintegral_normal_sq_le_conical n ℓ V.weight tp y (2 * σ)
            (by linarith)
      _ ≤ ENNReal.ofReal ((2 * σ) ^ (n + 2)) * ENNReal.ofReal (Cp * ω * δ) := by
          gcongr
          have h := ((hpinch ℓ U V H δ ρ hδ hδδp hyp y (hball y hy.2) (2 * σ) (by linarith)
            h2σ).2 hy.1).2
          rw [setLIntegral_toMeasure_eq_of_eq_map hPm hVP _ _] at h
          simpa only [hnormal] using h
      _ = ENNReal.ofReal K := (ENNReal.ofReal_mul (by positivity)).symm
  obtain ⟨F, hFS, hcard, hnet⟩ := exists_finset_net_of_measure_closedBall_ge (EuclideanSpace ℝ (Fin (n + ℓ))) V.weight S
    (closedBall ξ (2 * σ)) (A * σ / 2) (1 / 2 * (ω * (A * σ / 2) ^ n)) (2 * (ω * (2 * σ) ^ n))
    (by positivity) (by positivity) (by positivity) hup fun y hy =>
      ⟨closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hy.2]),
        hlow y hy _ (by positivity) (by linarith)⟩
  have hcardA : (F.card : ℝ) * A ^ n ≤ 4 ^ (n + 1) := by
    have hc : 0 < ω * σ ^ n / (2 * 2 ^ n) := by positivity
    refine le_of_mul_le_mul_right ?_ hc
    calc (F.card : ℝ) * A ^ n * (ω * σ ^ n / (2 * 2 ^ n))
        = (F.card : ℝ) * (1 / 2 * (ω * (A * σ / 2) ^ n)) := by rw [div_pow, mul_pow]; ring
      _ ≤ 2 * (ω * (2 * σ) ^ n) := hcard
      _ = 4 ^ (n + 1) * (ω * σ ^ n / (2 * 2 ^ n)) := by
        rw [show (4 : ℝ) ^ (n + 1) = 2 * 2 ^ n * (2 * 2 ^ n) by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, pow_succ]; ring]
        field_simp
        ring
  have hmeas : AEStronglyMeasurable tp V.weight :=
    Grassmannian.continuous_starProjection.comp_aestronglyMeasurable hPm.aestronglyMeasurable
  have hae : ∀ᵐ x ∂V.weight, ∃ T : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))),
      Module.finrank ℝ T = n ∧ tp x = T.starProjection :=
    ae_of_all _ fun x => ⟨(P x).toSubmodule, (P x).finrank_eq, rfl⟩
  set lam : ℝ := (C₆ * A * σ) ^ 2 with hlam_def
  have hlam : 0 < lam := by positivity
  have hcheb : ENNReal.ofReal ((F.card : ℝ) * K) <
      ENNReal.ofReal lam * V.weight (closedBall ξ (A * σ)) := by
    have hlt : (F.card : ℝ) * K < lam * (1 / 2 * (ω * (A * σ) ^ n)) := by
      have hY : 0 < 2 ^ (n + 2) * σ ^ (n + 2) * Cp * ω * A ^ (n + 2) := by positivity
      calc (F.card : ℝ) * K
          = (F.card : ℝ) * A ^ n * (2 ^ (n + 2) * σ ^ (n + 2) * Cp * ω * A ^ (n + 2)) := by
            rw [hK_def, ← hAδ]; ring
        _ ≤ 4 ^ (n + 1) * (2 ^ (n + 2) * σ ^ (n + 2) * Cp * ω * A ^ (n + 2)) :=
            mul_le_mul_of_nonneg_right hcardA hY.le
        _ = C₅ * (A ^ (n + 2) * σ ^ (n + 2)) := by rw [hC₅_def]; ring
        _ < 2 * C₅ * (A ^ (n + 2) * σ ^ (n + 2)) := by
            have : 0 < C₅ * (A ^ (n + 2) * σ ^ (n + 2)) := by positivity
            linarith
        _ = lam * (1 / 2 * (ω * (A * σ) ^ n)) := by
            rw [hlam_def, mul_pow, mul_pow, hC₆sq]
            field_simp
            ring
    calc ENNReal.ofReal ((F.card : ℝ) * K)
        < ENNReal.ofReal (lam * (1 / 2 * (ω * (A * σ) ^ n))) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hlt
      _ = ENNReal.ofReal lam * ENNReal.ofReal (1 / 2 * (ω * (A * σ) ^ n)) :=
          ENNReal.ofReal_mul hlam.le
      _ ≤ ENNReal.ofReal lam * V.weight (closedBall ξ (A * σ)) := by
          gcongr
          exact hlow ξ ⟨hξS, mem_closedBall_self hσ.le⟩ (A * σ) (by positivity) (by linarith)
  obtain ⟨x₀, hx₀, T, hT, -, hsmall⟩ := exists_good_tangent_point n ℓ V.weight
    tp hmeas hae ξ (A * σ) σ K lam F hlam hAσ (fun y hy => hK y (hFS hy)) hcheb
  refine ⟨⟨T, hT⟩, ?_⟩
  have hb : ∀ y ∈ F, ‖(x₀ - y) - T.starProjection (x₀ - y)‖ ≤ C₆ * A * σ := fun y hy =>
    ((pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (hsmall y hy)).le
  have hx₀ξ : ‖x₀ - ξ‖ ≤ A * σ := by rw [← dist_eq_norm]; exact mem_closedBall.1 hx₀
  have hnet' : ∀ x ∈ S, ∃ y ∈ F, dist x y ≤ A * σ := fun x hx => by
    obtain ⟨z, hz, hd⟩ := hnet x hx
    exact ⟨z, hz, by linarith⟩
  intro x hx
  exact (infDist_le_of_net_plane n ℓ T ξ x₀ S F (A * σ) (C₆ * A * σ) hx₀ξ hb hnet' x hx).trans_eq
    (by ring)

theorem affine_approximation {n ℓ : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : (n : ℝ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U)
      (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (δ ρ : ℝ),
      0 < δ → δ ≤ 1 / 4 → V.allardHypotheses H p δ ρ →
      ∀ ξ ∈ V.supportInDomain ∩ closedBall 0 (δ * ρ), ∀ σ : ℝ, 0 < σ → σ ≤ 2 * δ * ρ →
      ∃ T : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))),
        ENNReal.ofReal (C⁻¹ * Real.sqrt ((σ ^ n)⁻¹ *
            ∫ z in closedBall ξ (σ / 2) ×ˢ
                (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))),
              (z.2.starProjection - T.starProjection).hilbertSchmidtInner
                (z.2.starProjection - T.starProjection) ∂V.toMeasure)) ≤
          ENNReal.ofReal σ⁻¹ * V.heightSup ξ σ T + V.scaledLpNorm H p ξ σ ∧
        ENNReal.ofReal σ⁻¹ * V.heightSup ξ σ T ≤
          ENNReal.ofReal (C * δ ^ (1 / (2 * (n : ℝ) + 2))) := by
  obtain ⟨C₂, hC₂, htilt⟩ := exists_tilt_le_height_add_scaledLpNorm n ℓ hn p hp
  obtain ⟨δ₁, C₁, hδ₁, -, hheight⟩ := exists_plane_height_le n ℓ hn p hp
  set a : ℝ := 1 / (2 * (n : ℝ) + 2) with ha_def
  have ha : 0 ≤ a := by rw [ha_def]; positivity
  have hδ₁a : 0 < δ₁ ^ a := Real.rpow_pos_of_pos hδ₁ a
  obtain ⟨C, hC₂C, hC₁C, hδ₁C⟩ : ∃ C : ℝ, C₂ ≤ C ∧ C₁ ≤ C ∧ (δ₁ ^ a)⁻¹ ≤ C :=
    ⟨max (max C₂ C₁) (δ₁ ^ a)⁻¹, le_max_of_le_left (le_max_left _ _),
      le_max_of_le_left (le_max_right _ _), le_max_right _ _⟩
  refine ⟨C, hC₂.trans_le hC₂C, ?_⟩
  intro U V H δ ρ hδ hδ4 hA ξ hξ σ hσ hσδ
  have hfirst : ∀ T : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))),
      ENNReal.ofReal (C⁻¹ * Real.sqrt ((σ ^ n)⁻¹ *
          ∫ z in closedBall ξ (σ / 2) ×ˢ
              (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))),
            (z.2.starProjection - T.starProjection).hilbertSchmidtInner
              (z.2.starProjection - T.starProjection) ∂V.toMeasure)) ≤
        ENNReal.ofReal σ⁻¹ * V.heightSup ξ σ T + V.scaledLpNorm H p ξ σ := fun T =>
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (inv_anti₀ hC₂ hC₂C)
      (Real.sqrt_nonneg _))).trans (htilt U V H δ ρ hδ hδ4 hA ξ hξ σ hσ hσδ T)
  have hheight_le : ∀ (T : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))) (b : ℝ),
      (∀ x ∈ V.supportInDomain ∩ closedBall ξ σ,
        infDist (x - ξ) (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ b) →
        ENNReal.ofReal σ⁻¹ * V.heightSup ξ σ T ≤ ENNReal.ofReal (σ⁻¹ * b) := by
    intro T b hb
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hσ.le)]
    gcongr
    exact iSup₂_le fun x hx => ENNReal.ofReal_le_ofReal (hb x hx)
  by_cases hsmall : δ ≤ δ₁
  · obtain ⟨T, hTh⟩ := hheight U V H δ ρ hδ hsmall hA ξ hξ σ hσ hσδ
    refine ⟨T, hfirst T, (hheight_le T _ hTh).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [show σ⁻¹ * (C₁ * δ ^ a * σ) = C₁ * δ ^ a by field_simp]
    exact mul_le_mul_of_nonneg_right hC₁C (Real.rpow_nonneg hδ.le a)
  · have hlarge : δ₁ < δ := not_le.1 hsmall
    have hfin : Module.finrank ℝ (horizontalPlane n ℓ) = n := by
      have hli : LinearIndependent ℝ (fun i : Fin n =>
          EuclideanSpace.single (Fin.castAdd ℓ i) (1 : ℝ) :
            Fin n → EuclideanSpace ℝ (Fin (n + ℓ))) := by
        simpa [Function.comp_def] using
          (EuclideanSpace.basisFun (Fin (n + ℓ)) ℝ).orthonormal.linearIndependent.comp
            (Fin.castAdd ℓ) (Fin.castAdd_injective n ℓ)
      rw [horizontalPlane, finrank_span_eq_card hli, Fintype.card_fin]
    refine ⟨⟨horizontalPlane n ℓ, hfin⟩, hfirst _,
      (hheight_le _ σ fun x hx => ?_).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · calc infDist (x - ξ) (horizontalPlane n ℓ : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
          ≤ dist (x - ξ) 0 := infDist_le_dist_of_mem (horizontalPlane n ℓ).zero_mem
        _ = dist x ξ := by rw [dist_zero_right, dist_eq_norm]
        _ ≤ σ := mem_closedBall.1 hx.2
    · rw [inv_mul_cancel₀ hσ.ne']
      calc (1 : ℝ) = (δ₁ ^ a)⁻¹ * δ₁ ^ a := (inv_mul_cancel₀ hδ₁a.ne').symm
        _ ≤ C * δ ^ a := mul_le_mul hδ₁C (Real.rpow_le_rpow hδ₁.le hlarge.le ha) hδ₁a.le
            (hC₂.le.trans hC₂C)

end DifferentialGeometry.Analysis.GeometricMeasure.Allard
