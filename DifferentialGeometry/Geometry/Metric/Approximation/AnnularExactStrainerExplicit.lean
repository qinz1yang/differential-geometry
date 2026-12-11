module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import DifferentialGeometry.Geometry.Metric.Approximation.AnnularExactStrainer

@[expose] public section

set_option autoImplicit false

open Set Metric Real

namespace DifferentialGeometry.Geometry.Metric.Approximation

noncomputable def annularStrainerSide (σ : ℝ) : ℝ :=
  2 / sqrt σ * arsinh (sinh (sqrt σ * σ⁻¹) * cos (σ / 2))

theorem cos_half_mem_Ioo {σ : ℝ} (hσ : 0 < σ) (hσone : σ < 1) :
    0 < cos (σ / 2) ∧ cos (σ / 2) < 1 := by
  refine ⟨cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [two_le_pi]⟩, ?_⟩
  have h := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [two_le_pi])
    (show (0 : ℝ) < σ / 2 by linarith)
  rwa [cos_zero] at h

theorem annularStrainerSide_nonneg {σ : ℝ} (hσ : 0 < σ) (hσone : σ < 1) :
    0 ≤ annularStrainerSide σ := by
  have hA : 0 < sqrt σ * σ⁻¹ := mul_pos (sqrt_pos.mpr hσ) (inv_pos.mpr hσ)
  have hS : 0 < sinh (sqrt σ * σ⁻¹) := sinh_pos_iff.mpr hA
  have hc := cos_half_mem_Ioo hσ hσone
  unfold annularStrainerSide
  have : 0 ≤ arsinh (sinh (sqrt σ * σ⁻¹) * cos (σ / 2)) :=
    arsinh_nonneg_iff.mpr (mul_pos hS hc.1).le
  have h2 : 0 ≤ 2 / sqrt σ := div_nonneg (by norm_num) (sqrt_nonneg σ)
  positivity

theorem annularStrainerSide_lt_two_mul {σ : ℝ} (hσ : 0 < σ) (hσone : σ < 1) :
    annularStrainerSide σ < 2 * σ⁻¹ := by
  have hs : 0 < sqrt σ := sqrt_pos.mpr hσ
  have hA : 0 < sqrt σ * σ⁻¹ := mul_pos hs (inv_pos.mpr hσ)
  have hS : 0 < sinh (sqrt σ * σ⁻¹) := sinh_pos_iff.mpr hA
  have hc := cos_half_mem_Ioo hσ hσone
  have hlt : arsinh (sinh (sqrt σ * σ⁻¹) * cos (σ / 2)) < sqrt σ * σ⁻¹ := by
    have h := arsinh_lt_arsinh.mpr (show sinh (sqrt σ * σ⁻¹) * cos (σ / 2) < sinh (sqrt σ * σ⁻¹) by
      nlinarith [hc.2])
    rwa [arsinh_sinh] at h
  unfold annularStrainerSide
  calc 2 / sqrt σ * arsinh (sinh (sqrt σ * σ⁻¹) * cos (σ / 2))
      < 2 / sqrt σ * (sqrt σ * σ⁻¹) := mul_lt_mul_of_pos_left hlt (by positivity)
    _ = 2 * σ⁻¹ := by field_simp

theorem exists_annularStrainer_blueprint_angle {σ : ℝ} (hσ : 0 < σ) (hσone : σ < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < π / 2 ∧ annularStrainerSide σ < 2 * σ⁻¹ * cos (θ / 2) := by
  have hcont : Continuous fun θ : ℝ => 2 * σ⁻¹ * cos (θ / 2) := by fun_prop
  have hev : ∀ᶠ θ in nhds (0 : ℝ), annularStrainerSide σ < 2 * σ⁻¹ * cos (θ / 2) := by
    apply continuousAt_const.eventually_lt hcont.continuousAt
    simpa using annularStrainerSide_lt_two_mul hσ hσone
  obtain ⟨θ, hθ, hθ'⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 2))).exists
  exact ⟨θ, hθ'.1, hθ'.2, hθ⟩

theorem pi_sub_lt_comparisonAngleNegCurvature_of_annularStrainerSide_lt {σ c : ℝ} (hσ : 0 < σ)
    (hσone : σ < 1) (hc : annularStrainerSide σ < c) :
    π - σ < Comparison.comparisonAngleNegCurvature σ σ⁻¹ σ⁻¹ c := by
  have hs : 0 < sqrt σ := sqrt_pos.mpr hσ
  set A : ℝ := sqrt σ * σ⁻¹ with hAdef
  have hA : 0 < A := mul_pos hs (inv_pos.mpr hσ)
  set S : ℝ := sinh A with hSdef
  have hS : 0 < S := sinh_pos_iff.mpr hA
  have hcos := cos_half_mem_Ioo hσ hσone
  have hcσ := annularStrainerSide_nonneg hσ hσone
  have hside : cosh (sqrt σ * annularStrainerSide σ) = 1 + S ^ 2 * (1 + cos σ) := by
    have h1 : sqrt σ * annularStrainerSide σ = 2 * arsinh (S * cos (σ / 2)) := by
      have he : annularStrainerSide σ = 2 / sqrt σ * arsinh (S * cos (σ / 2)) := rfl
      rw [he]
      field_simp
    rw [h1, cosh_two_mul, cosh_sq, sinh_arsinh]
    have h2 : cos (σ / 2) ^ 2 = 1 / 2 + cos σ / 2 := by
      have h := cos_sq (σ / 2)
      rwa [show 2 * (σ / 2) = σ by ring] at h
    nlinarith [h2]
  have hlt : cosh (sqrt σ * annularStrainerSide σ) < cosh (sqrt σ * c) := by
    rw [cosh_lt_cosh, abs_of_nonneg (mul_nonneg hs.le hcσ),
      abs_of_nonneg (mul_nonneg hs.le (hcσ.trans hc.le))]
    exact mul_lt_mul_of_pos_left hc hs
  have hX : (cosh A * cosh A - cosh (sqrt σ * c)) / (S * S) < -cos σ := by
    rw [div_lt_iff₀ (mul_pos hS hS)]
    have hch : cosh A ^ 2 = S ^ 2 + 1 := cosh_sq A
    nlinarith
  unfold Comparison.comparisonAngleNegCurvature
  have hne : ¬ σ = 0 := hσ.ne'
  simp only [hne, ↓reduceIte]
  change π - σ < arccos ((cosh A * cosh A - cosh (sqrt σ * c)) / (sinh A * sinh A))
  have hσpi : σ ≤ π := by linarith [two_le_pi]
  by_cases hm : -1 ≤ (cosh A * cosh A - cosh (sqrt σ * c)) / (S * S)
  · have h := arccos_lt_arccos hm hX (by linarith [neg_one_le_cos σ])
    rwa [arccos_neg, arccos_cos hσ.le hσpi] at h
  · rw [arccos_of_le_neg_one (le_of_not_ge hm)]
    linarith

end DifferentialGeometry.Geometry.Metric.Approximation

namespace DifferentialGeometry.Geometry.Metric.Approximation

theorem annular_exact_scale_strainer_explicit {σ θ : ℝ} (hσ : 0 < σ) (hσone : σ < 1)
    (hθ : 0 < θ) (hθpi : θ < π / 2) (hθside : annularStrainerSide σ < 2 * σ⁻¹ * cos (θ / 2))
    {X C : Type*} [MetricSpace X] [MetricSpace C]
    (hsegments : ∀ x y : X, ∃ f : Icc (0 : ℝ) 1 → X,
      Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = y ∧
        ∀ s t, dist (f s) (f t) = dist x y * dist s t)
    (p : X) (o : C) (H : RadialConeData o) {δ : ℝ} (φ : KleinerLottApproximation.KleinerLottApprox p o δ)
    (hδ : δ < min ((1 / 10) / 60) (min (1 / (4 * 10 + 20)) ((1 / 10) * (1 - cos θ) / 60)))
    (hcomp : Comparison.fourPointComparison ((1 / 60) ^ 2) (ball p 21))
    (q : X) (hq1 : 1 / 10 ≤ dist p q) (hq2 : dist p q ≤ 10) (lam : ℝ)
    (hlam : max (2 * σ⁻¹ / (1 / 10)) (max ((1 / 60) / sqrt σ) 2) ≤ lam) :
    ∃ a b z : X,
      dist q z = dist p q ∧ 2 * dist p q - dist p z < 15 * δ ∧
      π - θ < Comparison.comparisonAngleNegCurvature ((1 / 60) ^ 2) (dist q p) (dist q z) (dist p z) ∧
      dist q a = σ⁻¹ / lam ∧ dist q b = σ⁻¹ / lam ∧
      dist q a + dist a p = dist q p ∧ dist q b + dist b z = dist q z ∧
      π - σ < Comparison.comparisonAngleNegCurvature σ (lam * dist q a) (lam * dist q b)
        (lam * dist a b) := by
  have hδ1 : δ < 1 / 100 := by
    have h := hδ.trans_le (min_le_left _ _)
    linarith
  have hδ2 : δ < (1 - cos θ) / 600 := by
    have h := (hδ.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    linarith
  have hlam20 : 20 * σ⁻¹ ≤ lam := by
    have h := (le_max_left _ _).trans hlam
    have he : 2 * σ⁻¹ / (1 / 10) = 20 * σ⁻¹ := by ring
    rwa [he] at h
  obtain ⟨a, b, z, hqz, hpz, hangle, hqa, hqb, hap, hbz, hc_low, -⟩ :=
    exists_annular_strainer_endpoints_of_angle hσ hθ (by linarith [pi_pos])
      hsegments p o H φ hδ1 hδ2 hcomp q hq1 hq2 lam hlam20
  have hlampos : 0 < lam := lt_of_lt_of_le (by positivity) hlam20
  refine ⟨a, b, z, hqz, hpz, hangle, hqa, hqb, hap, hbz, ?_⟩
  rw [hqa, hqb]
  have harg : lam * (σ⁻¹ / lam) = σ⁻¹ := by
    field_simp [hlampos.ne']
  rw [harg]
  exact pi_sub_lt_comparisonAngleNegCurvature_of_annularStrainerSide_lt hσ hσone
    (hθside.trans hc_low)

theorem exists_annular_exact_scale_strainer_explicit {σ : ℝ} (hσ : 0 < σ)
    (hσone : σ < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < π / 2 ∧
      ∀ {X C : Type*} [MetricSpace X] [MetricSpace C],
      (∀ x y : X, ∃ f : Icc (0 : ℝ) 1 → X,
        Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = y ∧
          ∀ s t, dist (f s) (f t) = dist x y * dist s t) →
      ∀ (p : X) (o : C), RadialConeData o → ∀ {δ : ℝ}, KleinerLottApproximation.KleinerLottApprox p o δ →
      δ < min ((1 / 10) / 60) (min (1 / (4 * 10 + 20)) ((1 / 10) * (1 - cos θ) / 60)) →
      Comparison.fourPointComparison ((1 / 60) ^ 2) (ball p 21) →
      ∀ q : X, 1 / 10 ≤ dist p q → dist p q ≤ 10 → ∀ lam : ℝ,
      max (2 * σ⁻¹ / (1 / 10)) (max ((1 / 60) / sqrt σ) 2) ≤ lam →
      ∃ a b : X, dist q a = σ⁻¹ / lam ∧ dist q b = σ⁻¹ / lam ∧
        dist q a + dist a p = dist q p ∧
        π - σ < Comparison.comparisonAngleNegCurvature σ (lam * dist q a) (lam * dist q b)
          (lam * dist a b) := by
  obtain ⟨θ, hθ, hθpi, hθside⟩ := exists_annularStrainer_blueprint_angle hσ hσone
  refine ⟨θ, hθ, hθpi, ?_⟩
  intro X C _ _ hsegments p o H δ φ hδ hcomp q hq1 hq2 lam hlam
  obtain ⟨a, b, z, -, -, -, hqa, hqb, hap, -, hangle⟩ :=
    annular_exact_scale_strainer_explicit hσ hσone hθ hθpi hθside hsegments p o H φ hδ hcomp
      q hq1 hq2 lam hlam
  exact ⟨a, b, hqa, hqb, hap, hangle⟩

end DifferentialGeometry.Geometry.Metric.Approximation
