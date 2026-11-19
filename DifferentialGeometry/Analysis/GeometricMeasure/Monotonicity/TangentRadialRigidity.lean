/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Monotonicity.StationaryMonotonicity

@[expose] public section

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Set Filter MeasureTheory Function Metric
open scoped Topology ENNReal

namespace Varifold

omit [MeasurableSpace E] [BorelSpace E] in
private theorem ratio_nonneg {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : Grassmannian n E) (ξ y : E) :
    0 ≤ ‖S.normalProjection (y - ξ)‖ ^ 2 / ‖y - ξ‖ ^ 2 :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem starProjection_sq_sub {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : Grassmannian n E) (ξ y : E) :
    ‖S.starProjection (y - ξ)‖ ^ 2 = ‖y - ξ‖ ^ 2 - ‖S.normalProjection (y - ξ)‖ ^ 2 := by
  have h := S.toSubmodule.norm_sq_eq_add_norm_sq_starProjection (y - ξ)
  change ‖y - ξ‖ ^ 2 = ‖S.starProjection (y - ξ)‖ ^ 2 +
    ‖S.normalProjection (y - ξ)‖ ^ 2 at h
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
private theorem ratio_le_one {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : Grassmannian n E) (ξ y : E) :
    ‖S.normalProjection (y - ξ)‖ ^ 2 / ‖y - ξ‖ ^ 2 ≤ 1 := by
  by_cases hy : y = ξ
  · simp [hy]
  have h : ‖S.starProjection (y - ξ)‖ ^ 2 =
      ‖y - ξ‖ ^ 2 - ‖S.normalProjection (y - ξ)‖ ^ 2 := starProjection_sq_sub S ξ y
  have hn : 0 < ‖y - ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy))
  rw [div_le_one hn]
  nlinarith [sq_nonneg ‖S.starProjection (y - ξ)‖]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_projection_eq_sq_mul_ratio {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : Grassmannian n E) (ξ y : E) :
    ‖S.normalProjection (y - ξ)‖ ^ 2 =
      ‖y - ξ‖ ^ 2 * (‖S.normalProjection (y - ξ)‖ ^ 2 / ‖y - ξ‖ ^ 2) := by
  by_cases hy : y = ξ
  · simp [hy]
  · field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_project_eq_sq_mul_ratio {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : Grassmannian n E) (ξ y : E) :
    ‖S.starProjection (y - ξ)‖ ^ 2 =
      ‖y - ξ‖ ^ 2 * (1 - ‖S.normalProjection (y - ξ)‖ ^ 2 / ‖y - ξ‖ ^ 2) := by
  rw [starProjection_sq_sub S ξ y, norm_projection_eq_sq_mul_ratio S ξ y]
  by_cases hy : y = ξ
  · simp [hy]
  · have h : ‖y - ξ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)
    field_simp [h]

private theorem measurable_ratio {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ξ : E) : Measurable (fun z : E × Grassmannian n E ↦
      ‖z.2.normalProjection (z.1 - ξ)‖ ^ 2 / ‖z.1 - ξ‖ ^ 2) := by
  have hnp : Measurable (fun z : E × Grassmannian n E ↦ z.2.normalProjection) := by
    have heq : (fun z : E × Grassmannian n E ↦ z.2.normalProjection) =
        fun z ↦ ContinuousLinearMap.id ℝ E - z.2.starProjection := by
      funext z
      simp [Grassmannian.normalProjection, Grassmannian.starProjection,
        Submodule.starProjection_orthogonal]
    rw [heq]
    exact measurable_const.sub (Grassmannian.measurable_starProjection.comp measurable_snd)
  have happ : Measurable (fun p : (E →L[ℝ] E) × E ↦ p.1 p.2) :=
    ContinuousLinearMap.measurable_apply₂
  have hsub : Measurable (fun z : E × Grassmannian n E ↦ z.1 - ξ) :=
    measurable_fst.sub_const ξ
  have hnum : Measurable (fun z : E × Grassmannian n E ↦
      ‖z.2.normalProjection (z.1 - ξ)‖ ^ 2) :=
    ((happ.comp (hnp.prodMk hsub)).norm).pow_const 2
  have hden : Measurable (fun z : E × Grassmannian n E ↦ ‖z.1 - ξ‖ ^ 2) :=
    (hsub.norm).pow_const 2
  exact hnum.div hden

variable {n : ℕ} {C : Varifold n (univ : Set E)}

theorem stationary.annularMonotonicityDefect_eq_zero_of_constant_mass_ratio
    (hC : C.isStationary) {c : ℝ≥0∞}
    (hmass : ∀ (R : ℝ) (hR : 0 < R), C.normalizedBallMass 0 R hR = c)
    {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ) :
    C.annularMonotonicityDefect 0 σ hσ ρ = 0 := by
  have hρ := hσ.trans_le hσρ
  have hcf : c ≠ ⊤ := by
    rw [← hmass ρ hρ]
    exact C.normalizedBallMass_ne_top 0 hρ (subset_univ _)
  have hi := (hC.stationaryOn (ball 0 (ρ + 1))).stationaryMonotonicity
    (subset_univ _) hσ hσρ (by linarith : ρ < ρ + 1)
  rw [hmass σ hσ, hmass ρ hρ] at hi
  apply (ENNReal.add_left_inj hcf).mp
  calc
    C.annularMonotonicityDefect 0 σ hσ ρ + c = c + C.annularMonotonicityDefect 0 σ hσ ρ := add_comm _ _
    _ = c := hi
    _ = 0 + c := (zero_add c).symm

theorem stationary.ae_radialNormalDefect_eq_zero_on_annulus_of_constant_mass_ratio
    (hC : C.isStationary) {c : ℝ≥0∞}
    (hmass : ∀ (R : ℝ) (hR : 0 < R), C.normalizedBallMass 0 R hR = c)
    {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ) :
    ∀ᵐ z ∂C.toMeasure, z.1 ∈ closedBall 0 ρ \ closedBall 0 σ →
      (‖z.2.normalProjection (z.1 - 0)‖ ^ 2 / ‖z.1 - 0‖ ^ 2) = 0 := by
  have hz := stationary.annularMonotonicityDefect_eq_zero_of_constant_mass_ratio hC hmass hσ hσρ
  have hm : Measurable (fun z : E × Grassmannian n E ↦
      ENNReal.ofReal ((‖z.2.normalProjection (z.1 - 0)‖ ^ 2 / ‖z.1 - 0‖ ^ 2) / ‖z.1 - 0‖ ^ n)) :=
    ((measurable_ratio 0).div
      ((measurable_fst.sub_const 0).norm.pow_const n)).ennreal_ofReal
  have hAE := (lintegral_eq_zero_iff hm).mp hz
  change ∀ᵐ z ∂C.toMeasure.restrict ((closedBall 0 ρ \ closedBall 0 σ) ×ˢ univ),
    ENNReal.ofReal ((‖z.2.normalProjection (z.1 - 0)‖ ^ 2 / ‖z.1 - 0‖ ^ 2) / ‖z.1 - 0‖ ^ n) = 0 at hAE
  rw [ae_restrict_iff'
    ((measurableSet_closedBall.diff measurableSet_closedBall).prod MeasurableSet.univ)] at hAE
  filter_upwards [hAE] with z hz hzann
  have hpos : 0 < ‖z.1 - 0‖ ^ n := by
    apply pow_pos
    have hs : σ < ‖z.1 - 0‖ := by
      simpa only [mem_closedBall, dist_eq_norm, not_le] using hzann.2
    exact hσ.trans hs
  have hn := ENNReal.ofReal_eq_zero.mp (hz ⟨hzann, mem_univ _⟩)
  have hle : (‖z.2.normalProjection (z.1 - 0)‖ ^ 2 / ‖z.1 - 0‖ ^ 2) ≤ 0 := by
    have := (div_le_iff₀ hpos).mp hn
    simpa only [zero_mul] using this
  exact le_antisymm hle (ratio_nonneg z.2 0 z.1)

theorem stationary.ae_radialNormalDefect_eq_zero_of_constant_mass_ratio
    (hC : C.isStationary) {c : ℝ≥0∞}
    (hmass : ∀ (R : ℝ) (hR : 0 < R), C.normalizedBallMass 0 R hR = c) :
    ∀ᵐ z ∂C.toMeasure, (‖z.2.normalProjection (z.1 - 0)‖ ^ 2 / ‖z.1 - 0‖ ^ 2) = 0 := by
  have hk : ∀ k : ℕ, ∀ᵐ z ∂C.toMeasure,
      z.1 ∈ closedBall 0 ((k : ℝ) + 1) \ closedBall 0 ((k : ℝ) + 1)⁻¹ →
        (‖z.2.normalProjection (z.1 - 0)‖ ^ 2 / ‖z.1 - 0‖ ^ 2) = 0 := by
    intro k
    have hp : 0 < (k : ℝ) + 1 := by positivity
    apply stationary.ae_radialNormalDefect_eq_zero_on_annulus_of_constant_mass_ratio hC hmass
      (inv_pos.mpr hp)
    have hone : 1 ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
    exact (inv_le_one₀ hp).mpr hone |>.trans hone
  have hall := (ae_all_iff.mpr hk)
  filter_upwards [hall] with z hz
  by_cases hz0 : z.1 = 0
  · simp [hz0]
  have hnorm : 0 < ‖z.1‖ := norm_pos_iff.mpr hz0
  obtain ⟨k, hk⟩ := exists_nat_gt (max ‖z.1‖ ‖z.1‖⁻¹)
  have hup : ‖z.1‖ < (k : ℝ) + 1 := by
    have := (le_max_left ‖z.1‖ ‖z.1‖⁻¹).trans_lt hk
    linarith
  have hlow : ((k : ℝ) + 1)⁻¹ < ‖z.1‖ := by
    apply (inv_lt_comm₀ (by positivity : 0 < (k : ℝ) + 1) hnorm).mpr
    have := (le_max_right ‖z.1‖ ‖z.1‖⁻¹).trans_lt hk
    linarith
  apply hz k
  simp only [Set.mem_sdiff, mem_closedBall, dist_zero_right, not_le]
  exact ⟨hup.le, hlow⟩

theorem stationary.ae_normalProjection_eq_zero_of_constant_mass_ratio
    (hC : C.isStationary) {c : ℝ≥0∞}
    (hmass : ∀ (R : ℝ) (hR : 0 < R), C.normalizedBallMass 0 R hR = c) :
    ∀ᵐ z ∂C.toMeasure, z.2.normalProjection z.1 = 0 := by
  filter_upwards [stationary.ae_radialNormalDefect_eq_zero_of_constant_mass_ratio hC hmass] with z hz
  have he := norm_projection_eq_sq_mul_ratio z.2 0 z.1
  rw [show ‖z.2.normalProjection (z.1 - 0)‖ ^ 2 / ‖z.1 - 0‖ ^ 2 = 0 from hz, mul_zero] at he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by simpa only [sub_zero] using he))

theorem stationary.radial_mem_plane_of_mem_support_of_constant_mass_ratio
    (hC : C.isStationary) {c : ℝ≥0∞}
    (hmass : ∀ (R : ℝ) (hR : 0 < R), C.normalizedBallMass 0 R hR = c)
    {z : E × Grassmannian n E} (hz : z ∈ C.toMeasure.support) :
    z.1 ∈ z.2.toSubmodule := by
  have hc0 : Continuous (fun w : E × Grassmannian n E ↦
      (w.2, w.1)) := continuous_snd.prodMk continuous_fst
  have hnp : Continuous (fun w : E × Grassmannian n E ↦ w.2.normalProjection) := by
    have heq : (fun w : E × Grassmannian n E ↦ w.2.normalProjection) =
        fun w ↦ ContinuousLinearMap.id ℝ E - w.2.starProjection := by
      funext w
      rw [Grassmannian.normalProjection, Grassmannian.starProjection,
        Submodule.starProjection_orthogonal]
    rw [heq]
    exact continuous_const.sub (Grassmannian.continuous_starProjection.comp continuous_snd)
  have happ : Continuous (fun p : (E →L[ℝ] E) × E ↦ p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  have hc1' : Continuous ((fun p : (E →L[ℝ] E) × E ↦ p.1 p.2) ∘
      fun w : E × Grassmannian n E ↦ (w.2.normalProjection, w.1)) :=
    happ.comp (hnp.prodMk (continuous_fst :
      Continuous fun w : E × Grassmannian n E ↦ w.1))
  have hc1 : Continuous (fun w : E × Grassmannian n E ↦ w.2.normalProjection w.1) := by
    convert hc1' using 1
    ext w
    rfl
  have hc : IsClosed {w : E × Grassmannian n E | w.2.normalProjection w.1 = 0} :=
    isClosed_eq hc1 (continuous_const (y := (0 : E)))
  have hs : z.2.normalProjection z.1 = 0 :=
    (Measure.support_subset_of_isClosed (μ := C.toMeasure) hc
      (stationary.ae_normalProjection_eq_zero_of_constant_mass_ratio hC hmass)) hz
  have hp : z.2.starProjection z.1 = z.1 := by
    have hs' : z.1 - z.2.toSubmodule.starProjection z.1 = 0 := by
      simpa [Grassmannian.normalProjection, Grassmannian.starProjection,
        Submodule.starProjection_orthogonal] using hs
    simpa [Grassmannian.starProjection] using (sub_eq_zero.mp hs').symm
  rw [← hp]
  exact Submodule.starProjection_apply_mem z.2.toSubmodule z.1

end Varifold

end

end DifferentialGeometry.Analysis.GeometricMeasure
