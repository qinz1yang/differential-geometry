module

public import DifferentialGeometry.Analysis.Calculus.Cutoff.BoundaryBlockProfile

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def boundaryModelHeight (c R : ℝ) (A : E →L[ℝ] ℝ) (z₀ z : E) : ℝ :=
  c + R * A (z - z₀)

def boundaryModel (c R : ℝ) (A : E →L[ℝ] ℝ) (z₀ z : E) : ℝ × ℝ :=
  R⁻¹ • boundaryBlock (boundaryModelHeight c R A z₀ z)

theorem hasFDerivAt_boundaryModelHeight (c R : ℝ) (A : E →L[ℝ] ℝ) (z₀ z : E) :
    HasFDerivAt (boundaryModelHeight c R A z₀) (R • A) z := by
  have he : boundaryModelHeight c R A z₀ = fun z => (R • A) z + (c - (R • A) z₀) := by
    funext z
    simp only [boundaryModelHeight, map_sub, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [he]
  exact (R • A).hasFDerivAt.add_const _

theorem continuous_boundaryModelHeight (c R : ℝ) (A : E →L[ℝ] ℝ) (z₀ : E) :
    Continuous (boundaryModelHeight c R A z₀) :=
  continuous_const.add (continuous_const.mul (A.continuous.comp (continuous_id.sub continuous_const)))

theorem contDiff_boundaryModel (c R : ℝ) (A : E →L[ℝ] ℝ) (z₀ : E) :
    ContDiff ℝ ∞ (boundaryModel c R A z₀) := by
  have hh : ContDiff ℝ ∞ (boundaryModelHeight c R A z₀) :=
    contDiff_const.add (contDiff_const.mul (A.contDiff.comp (contDiff_id.sub contDiff_const)))
  exact (contDiff_boundaryBlock.comp hh).const_smul R⁻¹

theorem differentiable_boundaryBlock : Differentiable ℝ boundaryBlock :=
  contDiff_boundaryBlock.differentiable (by simp)

theorem differentiable_fderiv_boundaryBlock : Differentiable ℝ (fderiv ℝ boundaryBlock) :=
  (contDiff_boundaryBlock.fderiv_right (m := 1) (by simp)).differentiable (by simp)

theorem hasFDerivAt_boundaryModel (c : ℝ) {R : ℝ} (hR : R ≠ 0) (A : E →L[ℝ] ℝ) (z₀ z : E) :
    HasFDerivAt (boundaryModel c R A z₀)
      ((fderiv ℝ boundaryBlock (boundaryModelHeight c R A z₀ z)).comp A) z := by
  have hB : HasFDerivAt boundaryBlock
      (fderiv ℝ boundaryBlock (boundaryModelHeight c R A z₀ z))
      (boundaryModelHeight c R A z₀ z) :=
    (differentiable_boundaryBlock _).hasFDerivAt
  have h := (hB.comp z (hasFDerivAt_boundaryModelHeight c R A z₀ z)).const_smul R⁻¹
  have hEq : (fderiv ℝ boundaryBlock (boundaryModelHeight c R A z₀ z)).comp A =
      R⁻¹ • (fderiv ℝ boundaryBlock (boundaryModelHeight c R A z₀ z)).comp (R • A) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [smul_smul, inv_mul_cancel₀ hR]
  rw [hEq]
  exact h

theorem fderiv_boundaryModel (c : ℝ) {R : ℝ} (hR : R ≠ 0) (A : E →L[ℝ] ℝ) (z₀ z : E) :
    fderiv ℝ (boundaryModel c R A z₀) z =
      (fderiv ℝ boundaryBlock (boundaryModelHeight c R A z₀ z)).comp A :=
  (hasFDerivAt_boundaryModel c hR A z₀ z).fderiv

theorem nonneg_of_boundaryBlock_bound {P : ℝ}
    (hP : ∀ t, ‖fderiv ℝ boundaryBlock t‖ ≤ P) : 0 ≤ P :=
  (norm_nonneg _).trans (hP 0)

theorem norm_fderiv_boundaryModel_le {P : ℝ} (hP : ∀ t, ‖fderiv ℝ boundaryBlock t‖ ≤ P)
    (c : ℝ) {R : ℝ} (hR : R ≠ 0) {A : E →L[ℝ] ℝ} (hA : ‖A‖ ≤ 1) (z₀ z : E) :
    ‖fderiv ℝ (boundaryModel c R A z₀) z‖ ≤ P := by
  rw [fderiv_boundaryModel c hR A z₀ z]
  calc ‖(fderiv ℝ boundaryBlock (boundaryModelHeight c R A z₀ z)).comp A‖
      ≤ ‖fderiv ℝ boundaryBlock (boundaryModelHeight c R A z₀ z)‖ * ‖A‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ P * 1 := mul_le_mul (hP _) hA (norm_nonneg _) (nonneg_of_boundaryBlock_bound hP)
    _ = P := mul_one P

theorem norm_precompRow_le (A : E →L[ℝ] ℝ) :
    ‖(ContinuousLinearMap.compL ℝ E ℝ (ℝ × ℝ)).flip A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun L => ?_
  calc ‖(ContinuousLinearMap.compL ℝ E ℝ (ℝ × ℝ)).flip A L‖ = ‖L.comp A‖ := rfl
    _ ≤ ‖L‖ * ‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖A‖ * ‖L‖ := mul_comm _ _

theorem fderiv_fderiv_boundaryModel (c : ℝ) {R : ℝ} (hR : R ≠ 0) (A : E →L[ℝ] ℝ)
    (z₀ z : E) :
    fderiv ℝ (fderiv ℝ (boundaryModel c R A z₀)) z =
      ((ContinuousLinearMap.compL ℝ E ℝ (ℝ × ℝ)).flip A).comp
        ((fderiv ℝ (fderiv ℝ boundaryBlock) (boundaryModelHeight c R A z₀ z)).comp
          (R • A)) := by
  have he : fderiv ℝ (boundaryModel c R A z₀) = fun z =>
      (ContinuousLinearMap.compL ℝ E ℝ (ℝ × ℝ)).flip A
        (fderiv ℝ boundaryBlock (boundaryModelHeight c R A z₀ z)) := by
    funext z
    rw [fderiv_boundaryModel c hR A z₀ z]
    rfl
  rw [he]
  have hB2 : HasFDerivAt (fderiv ℝ boundaryBlock)
      (fderiv ℝ (fderiv ℝ boundaryBlock) (boundaryModelHeight c R A z₀ z))
      (boundaryModelHeight c R A z₀ z) :=
    (differentiable_fderiv_boundaryBlock _).hasFDerivAt
  exact (((ContinuousLinearMap.compL ℝ E ℝ (ℝ × ℝ)).flip A).hasFDerivAt.comp z
    (hB2.comp z (hasFDerivAt_boundaryModelHeight c R A z₀ z))).fderiv

theorem norm_fderiv_fderiv_boundaryModel_le {P : ℝ}
    (hP2 : ∀ t, ‖fderiv ℝ (fderiv ℝ boundaryBlock) t‖ ≤ P) (c : ℝ) {R : ℝ} (hR : 0 < R)
    {A : E →L[ℝ] ℝ} (hA : ‖A‖ ≤ 1) (z₀ z : E) :
    ‖fderiv ℝ (fderiv ℝ (boundaryModel c R A z₀)) z‖ ≤ R * P := by
  rw [fderiv_fderiv_boundaryModel c hR.ne' A z₀ z]
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP2 0)
  have hRA : ‖R • A‖ ≤ R := by
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    calc R * ‖A‖ ≤ R * 1 := mul_le_mul_of_nonneg_left hA hR.le
      _ = R := mul_one R
  calc ‖((ContinuousLinearMap.compL ℝ E ℝ (ℝ × ℝ)).flip A).comp
        ((fderiv ℝ (fderiv ℝ boundaryBlock) (boundaryModelHeight c R A z₀ z)).comp
          (R • A))‖
      ≤ ‖(ContinuousLinearMap.compL ℝ E ℝ (ℝ × ℝ)).flip A‖ *
        ‖(fderiv ℝ (fderiv ℝ boundaryBlock) (boundaryModelHeight c R A z₀ z)).comp
          (R • A)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (P * R) := by
        refine mul_le_mul ((norm_precompRow_le A).trans hA) ?_ (norm_nonneg _) zero_le_one
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hP2 _) hRA (norm_nonneg _) hP0)
    _ = R * P := by ring

theorem norm_smul_boundaryBlock_sub_model_le {P : ℝ}
    (hP : ∀ t, ‖fderiv ℝ boundaryBlock t‖ ≤ P) (c : ℝ) {R : ℝ} (hR : 0 < R) (A : E →L[ℝ] ℝ)
    (z₀ z : E) (t : ℝ) :
    ‖R⁻¹ • boundaryBlock t - boundaryModel c R A z₀ z‖ ≤
      P * |(t - c) / R - A (z - z₀)| := by
  rw [boundaryModel, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  have h := norm_boundaryBlock_sub_le hP t (boundaryModelHeight c R A z₀ z)
  have he : t - boundaryModelHeight c R A z₀ z = R * ((t - c) / R - A (z - z₀)) := by
    rw [boundaryModelHeight]
    field_simp
    ring
  rw [he, abs_mul, abs_of_pos hR] at h
  calc R⁻¹ * ‖boundaryBlock t - boundaryBlock (boundaryModelHeight c R A z₀ z)‖
      ≤ R⁻¹ * (P * (R * |(t - c) / R - A (z - z₀)|)) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hR.le)
    _ = P * |(t - c) / R - A (z - z₀)| := by field_simp

theorem boundaryModel_value_error {P : ℝ} (hP : ∀ t, ‖fderiv ℝ boundaryBlock t‖ ≤ P)
    (c : ℝ) {R : ℝ} (hR : 0 < R) (A : E →L[ℝ] ℝ) (z₀ z : E) {t ϑ : ℝ}
    (hval : |(t - c) / R - A (z - z₀)| < ϑ) :
    ‖R⁻¹ • boundaryBlock t - boundaryModel c R A z₀ z‖ ≤ P * ϑ :=
  (norm_smul_boundaryBlock_sub_model_le hP c hR A z₀ z t).trans
    (mul_le_mul_of_nonneg_left hval.le (nonneg_of_boundaryBlock_bound hP))

theorem norm_inv_smul_boundaryBlock_sub_lt {R P θ : ℝ} (hR : 0 < R) (hP0 : 0 < P)
    (hP : ∀ t, ‖fderiv ℝ boundaryBlock t‖ ≤ P) {s s' : ℝ} (hss : |s - s'| < R * θ) :
    ‖R⁻¹ • boundaryBlock s - R⁻¹ • boundaryBlock s'‖ < P * θ := by
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  have h := norm_boundaryBlock_sub_le hP s s'
  have h2 : P * |s - s'| < P * (R * θ) := mul_lt_mul_of_pos_left hss hP0
  calc R⁻¹ * ‖boundaryBlock s - boundaryBlock s'‖ ≤ R⁻¹ * (P * |s - s'|) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hR.le)
    _ < R⁻¹ * (P * (R * θ)) := mul_lt_mul_of_pos_left h2 (inv_pos.mpr hR)
    _ = P * θ := by field_simp

theorem boundaryModel_snd_eventuallyEq (c R : ℝ) (A : E →L[ℝ] ℝ) (z₀ z : E)
    (hz : boundaryModelHeight c R A z₀ z ∈ Ioo (30 : ℝ) 80) :
    (fun y => (boundaryModel c R A z₀ y).2) =ᶠ[𝓝 z] fun _ => R⁻¹ := by
  have hev := (continuous_boundaryModelHeight c R A z₀).continuousAt.preimage_mem_nhds
    (Ioo_mem_nhds hz.1 hz.2)
  filter_upwards [hev] with y hy
  simp only [boundaryModel, Prod.smul_snd, boundaryBlock_snd, smul_eq_mul,
    boundaryProfile_eq_one (Ioo_subset_Icc_self hy), mul_one]

theorem hasFDerivAt_boundaryModel_snd_zero (c R : ℝ) (A : E →L[ℝ] ℝ) (z₀ z : E)
    (hz : boundaryModelHeight c R A z₀ z ∈ Ioo (30 : ℝ) 80) :
    HasFDerivAt (fun y => (boundaryModel c R A z₀ y).2) (0 : E →L[ℝ] ℝ) z :=
  (hasFDerivAt_const R⁻¹ z).congr_of_eventuallyEq (boundaryModel_snd_eventuallyEq c R A z₀ z hz)

theorem norm_fderiv_boundaryBlock_sub_le {P : ℝ}
    (hP2 : ∀ t, ‖fderiv ℝ (fderiv ℝ boundaryBlock) t‖ ≤ P) (s t : ℝ) :
    ‖fderiv ℝ boundaryBlock s - fderiv ℝ boundaryBlock t‖ ≤ P * |s - t| := by
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => differentiable_fderiv_boundaryBlock x) (fun x _ => hP2 x) (mem_univ t)
    (mem_univ s)
  rwa [Real.norm_eq_abs] at h

theorem boundaryModel_differential_error {P : ℝ}
    (hP : ∀ t, ‖fderiv ℝ boundaryBlock t‖ ≤ P)
    (hP2 : ∀ t, ‖fderiv ℝ (fderiv ℝ boundaryBlock) t‖ ≤ P) (c : ℝ) {R : ℝ} (hR : 0 < R)
    (hR1 : R ≤ 1) {A : E →L[ℝ] ℝ} (hA : ‖A‖ ≤ 1) (z₀ : E) {z v : E} {t f N ϑ θ' : ℝ}
    (hval : |(t - c) / R - A (z - z₀)| < ϑ) (hdiff : |f - A v| ≤ θ' * N) (hθ' : θ' ≤ ϑ)
    (hv : ‖v‖ ≤ 2 * N) :
    ‖fderiv ℝ boundaryBlock t f - fderiv ℝ (boundaryModel c R A z₀) z v‖ ≤
      3 * P * ϑ * N := by
  have hP0 := nonneg_of_boundaryBlock_bound hP
  have hN : 0 ≤ N := by linarith only [norm_nonneg v, hv]
  have hϑ : 0 ≤ ϑ := (abs_nonneg _).trans hval.le
  set s := boundaryModelHeight c R A z₀ z with hs
  rw [fderiv_boundaryModel c hR.ne' A z₀ z, ContinuousLinearMap.comp_apply, ← hs]
  have hsplit : fderiv ℝ boundaryBlock t f - fderiv ℝ boundaryBlock s (A v) =
      fderiv ℝ boundaryBlock t (f - A v) + (fderiv ℝ boundaryBlock t - fderiv ℝ boundaryBlock s)
        (A v) := by
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]
    abel
  have hts : |t - s| ≤ R * ϑ := by
    have he : t - s = R * ((t - c) / R - A (z - z₀)) := by
      rw [hs, boundaryModelHeight]
      field_simp
      ring
    rw [he, abs_mul, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left hval.le hR.le
  have hAv : |A v| ≤ 2 * N := by
    have h1 : ‖A v‖ ≤ ‖A‖ * ‖v‖ := A.le_opNorm v
    rw [Real.norm_eq_abs] at h1
    nlinarith only [h1, hA, hv, norm_nonneg A, norm_nonneg v]
  have h1 : ‖fderiv ℝ boundaryBlock t (f - A v)‖ ≤ P * (θ' * N) := by
    refine ((fderiv ℝ boundaryBlock t).le_opNorm _).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_mul (hP t) hdiff (abs_nonneg _) hP0
  have h2 : ‖(fderiv ℝ boundaryBlock t - fderiv ℝ boundaryBlock s) (A v)‖ ≤
      P * (R * ϑ) * (2 * N) := by
    refine ((fderiv ℝ boundaryBlock t - fderiv ℝ boundaryBlock s).le_opNorm _).trans ?_
    rw [Real.norm_eq_abs]
    refine mul_le_mul ?_ hAv (abs_nonneg _) (by positivity)
    exact (norm_fderiv_boundaryBlock_sub_le hP2 t s).trans
      (mul_le_mul_of_nonneg_left hts hP0)
  rw [hsplit]
  calc ‖fderiv ℝ boundaryBlock t (f - A v) +
        (fderiv ℝ boundaryBlock t - fderiv ℝ boundaryBlock s) (A v)‖
      ≤ P * (θ' * N) + P * (R * ϑ) * (2 * N) := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ 3 * P * ϑ * N := by
        have h3 : P * (θ' * N) ≤ P * (ϑ * N) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hθ' hN) hP0
        have h4 : P * (R * ϑ) * (2 * N) ≤ P * (1 * ϑ) * (2 * N) := by
          have : R * ϑ ≤ 1 * ϑ := mul_le_mul_of_nonneg_right hR1 hϑ
          have h5 : 0 ≤ 2 * N := by linarith only [hN]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hP0) h5
        nlinarith only [h3, h4]

theorem exists_boundaryModel_derivative_bounds :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ (c R : ℝ), 0 < R → R < 1 → ∀ (A : E →L[ℝ] ℝ), ‖A‖ ≤ 1 → ∀ z₀ z : E,
      ‖fderiv ℝ (boundaryModel c R A z₀) z‖ ≤ P ∧
      ‖fderiv ℝ (fderiv ℝ (boundaryModel c R A z₀)) z‖ ≤ R * P ∧ R * P < P := by
  obtain ⟨P, hP1, hP, hP2⟩ := exists_boundaryBlock_derivative_bounds
  refine ⟨P, hP1, fun c R hR hR1 A hA z₀ z => ⟨norm_fderiv_boundaryModel_le hP c hR.ne' hA
    z₀ z, norm_fderiv_fderiv_boundaryModel_le hP2 c hR hA z₀ z, ?_⟩⟩
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  calc R * P < 1 * P := mul_lt_mul_of_pos_right hR1 hP0
    _ = P := one_mul P

theorem exists_modelBlock_derivative_bounds (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ (s₀ R : ℝ) (A : E →L[ℝ] ℝ) (z₀ z : E), 0 < R → ‖A‖ ≤ 1 →
      ‖fderiv ℝ (boundaryModel s₀ R A z₀) z‖ ≤ P ∧
        ‖fderiv ℝ (fderiv ℝ (boundaryModel s₀ R A z₀)) z‖ ≤ R * P := by
  obtain ⟨P, hP1, hP, hP'⟩ := exists_boundaryBlock_derivative_bounds
  exact ⟨P, hP1, fun s₀ R A z₀ z hR hA =>
    ⟨norm_fderiv_boundaryModel_le hP s₀ hR.ne' hA z₀ z,
      norm_fderiv_fderiv_boundaryModel_le hP' s₀ hR hA z₀ z⟩⟩

end DifferentialGeometry.Analysis
