module

public import DifferentialGeometry.Analysis.SpecialFunctions.Trigonometric.HyperbolicEstimates
public import DifferentialGeometry.Analysis.SpecialFunctions.Trigonometric.HyperbolicSlope
public import DifferentialGeometry.Geometry.Comparison.AngleShortening
public import DifferentialGeometry.Geometry.Comparison.ModelSide
public import DifferentialGeometry.Geometry.Comparison.RiemannianFourPoint
public import DifferentialGeometry.Geometry.Comparison.RiemannianOutwardPoint
public import DifferentialGeometry.Geometry.Metric.Approximation.AnnularExactStrainer
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianHausdorffVolume
public import DifferentialGeometry.Geometry.Metric.LocalAllOrdersScaled

public section

section

set_option autoImplicit false

open Set Real

namespace DifferentialGeometry.Geometry.Comparison

theorem sinh_mul_sub_le_cosh_sub_cosh {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    sinh u * (v - u) ≤ cosh v - cosh u := by
  have hv : v = u + (v - u) := by ring
  have hcv : cosh v = cosh u * cosh (v - u) + sinh u * sinh (v - u) := by
    conv_lhs => rw [hv]
    rw [cosh_add]
  have h1 : 0 ≤ cosh u * (cosh (v - u) - 1) :=
    mul_nonneg (cosh_pos u).le (by linarith [one_le_cosh (v - u)])
  have h2 : sinh u * (v - u) ≤ sinh u * sinh (v - u) :=
    mul_le_mul_of_nonneg_left (self_le_sinh_iff.mpr (by linarith)) (sinh_nonneg_iff.mpr hu)
  rw [hcv]
  nlinarith

theorem outward_prefix_calibration {X : Type*} [MetricSpace X] {κ θ : ℝ} (hκ : 0 < κ)
    {Ω : Set X} (hcomp : fourPointComparison (κ ^ 2) Ω) {p q z w : X}
    (hp : p ∈ Ω) (hq : q ∈ Ω) (hz : z ∈ Ω) (hw : w ∈ Ω)
    (hqz : dist q z = dist q p) (hκD : κ * dist q p ≤ 1)
    (hθ : 0 < θ) (hθpi : θ ≤ π / 2)
    (hangle : π - θ < comparisonAngleNegCurvature (κ ^ 2) (dist q p) (dist q z) (dist p z))
    (ht : 0 < dist q w) (hwz : dist q w + dist w z = dist q z) :
    0 ≤ dist q p + dist q w - dist p w ∧
      dist q p + dist q w - dist p w < 2 * dist q w * (1 - cos θ) := by
  set D := dist q p with hD
  set t := dist q w with ht'
  set c := dist p w with hc
  have htD : t ≤ D := by
    have := dist_nonneg (x := w) (y := z)
    linarith
  have hDpos : 0 < D := ht.trans_le htD
  have hpq : p ≠ q := by
    intro h
    rw [h, dist_self] at hD
    linarith
  have htri1 : c ≤ D + t := by
    have h := dist_triangle p q w
    rw [dist_comm p q] at h
    linarith
  have htri2 : |D - t| ≤ c := by
    apply abs_le.mpr
    constructor
    · have h := dist_triangle q p w
      linarith
    · have h := dist_triangle q w p
      rw [dist_comm w p] at h
      linarith
  refine ⟨by linarith, ?_⟩
  have hsh := comparisonAngleNegCurvature_le_of_shortening_right (sq_nonneg κ) hcomp hq hw hz hp
    ht hpq (by rw [← hwz])
  have hA : π - θ < comparisonAngleNegCurvature (κ ^ 2) D t c := hangle.trans_le hsh
  have hcos := cos_comparisonAngleNegCurvature_of_pos (pow_pos hκ 2) hDpos ht htri2 htri1
  rw [sqrt_sq hκ.le] at hcos
  have hlt : cos (comparisonAngleNegCurvature (κ ^ 2) D t c) < cos (π - θ) :=
    cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos])
      (comparisonAngleNegCurvature_mem_Icc _ _ _ _).2 hA
  rw [cos_pi_sub, hcos] at hlt
  have hsD : 0 < sinh (κ * D) := sinh_pos_iff.mpr (mul_pos hκ hDpos)
  have hst : 0 < sinh (κ * t) := sinh_pos_iff.mpr (mul_pos hκ ht)
  have hS : 0 < sinh (κ * D) * sinh (κ * t) := mul_pos hsD hst
  rw [div_lt_iff₀ hS] at hlt
  have hcosθ : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hθpi⟩
  have hadd : cosh (κ * (D + t)) = cosh (κ * D) * cosh (κ * t) +
      sinh (κ * D) * sinh (κ * t) := by rw [mul_add, cosh_add]
  have hkey : cosh (κ * (D + t)) - cosh (κ * c) <
      (1 - cos θ) * (sinh (κ * D) * sinh (κ * t)) := by nlinarith
  have hcD : D < c := by
    have h1 : cosh (κ * D) * cosh (κ * t) ≤ cosh (κ * c) := by nlinarith
    have h2 : cosh (κ * D) ≤ cosh (κ * D) * cosh (κ * t) :=
      le_mul_of_one_le_right (cosh_pos _).le (one_le_cosh _)
    have h3 : cosh (κ * D) < cosh (κ * c) ∨ cosh (κ * D) = cosh (κ * c) := lt_or_eq_of_le
      (h2.trans h1)
    by_contra hle
    push Not at hle
    have hc0 : 0 ≤ c := dist_nonneg
    have hcc : cosh (κ * c) ≤ cosh (κ * D) := cosh_le_cosh.mpr (by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hle hκ.le)
    have hct : 1 < cosh (κ * t) := by
      have := cosh_lt_cosh.mpr (show |(0 : ℝ)| < |κ * t| by
        rw [abs_zero, abs_of_pos (mul_pos hκ ht)]; exact mul_pos hκ ht)
      rwa [cosh_zero] at this
    have hstrict : cosh (κ * D) < cosh (κ * D) * cosh (κ * t) :=
      lt_mul_of_one_lt_right (cosh_pos _) hct
    rcases h3 with h3 | h3 <;> linarith
  have htan := sinh_mul_sub_le_cosh_sub_cosh (by positivity : 0 ≤ κ * c)
    (mul_le_mul_of_nonneg_left htri1 hκ.le)
  have hsinh_cD : sinh (κ * D) ≤ sinh (κ * c) :=
    sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hcD.le hκ.le)
  have hex : 0 ≤ D + t - c := by linarith
  have hlow : sinh (κ * D) * (κ * (D + t - c)) ≤ cosh (κ * (D + t)) - cosh (κ * c) := by
    have : κ * (D + t) - κ * c = κ * (D + t - c) := by ring
    rw [this] at htan
    exact (mul_le_mul_of_nonneg_right hsinh_cD (by positivity)).trans htan
  have hmain : κ * (D + t - c) < (1 - cos θ) * sinh (κ * t) := by
    have h := hlow.trans_lt hkey
    have e : (1 - cos θ) * (sinh (κ * D) * sinh (κ * t)) =
        sinh (κ * D) * ((1 - cos θ) * sinh (κ * t)) := by ring
    have h' : sinh (κ * D) * (κ * (D + t - c)) < sinh (κ * D) * ((1 - cos θ) * sinh (κ * t)) := by
      linarith
    exact lt_of_mul_lt_mul_left h' hsD.le
  have hκt1 : κ * t ≤ 1 := (mul_le_mul_of_nonneg_left htD hκ.le).trans hκD
  have hcosh2 : cosh (κ * t) ≤ 2 := by
    have h := cosh_sub_one_le_sq (mul_pos hκ ht).le hκt1
    have hsq : (κ * t) ^ 2 ≤ 1 := by
      have h0 := (mul_pos hκ ht).le
      nlinarith
    linarith
  have hsinh := sinh_le_self_mul_cosh (mul_pos hκ ht).le (le_refl (κ * t))
  have hsinh2 : sinh (κ * t) ≤ κ * (2 * t) := by
    have h := mul_le_mul_of_nonneg_left hcosh2 (mul_pos hκ ht).le
    linarith
  have hfin : κ * (D + t - c) < κ * (2 * t * (1 - cos θ)) := by
    have hcθ1 : 0 ≤ 1 - cos θ := by linarith [cos_le_one θ]
    have := mul_le_mul_of_nonneg_left hsinh2 hcθ1
    nlinarith
  exact lt_of_mul_lt_mul_left hfin hκ.le

theorem outward_prefix_calibration_scaled {X : Type*} [MetricSpace X] {κ θ : ℝ} (hκ : 0 < κ)
    {Ω : Set X} (hcomp : fourPointComparison (κ ^ 2) Ω) {p q z w : X}
    (hp : p ∈ Ω) (hq : q ∈ Ω) (hz : z ∈ Ω) (hw : w ∈ Ω)
    (hqz : dist q z = dist q p) (hκD : κ * dist q p ≤ 1)
    (hθ : 0 < θ) (hθpi : θ ≤ π / 2)
    (hangle : π - θ < comparisonAngleNegCurvature (κ ^ 2) (dist q p) (dist q z) (dist p z))
    (ht : 0 < dist q w) (hwz : dist q w + dist w z = dist q z) {lam : ℝ} (hlam : 0 < lam) :
    lam * dist q w - 2 * (lam * dist q w) * (1 - cos θ) <
        lam * dist p w - lam * dist p q ∧
      lam * dist p w - lam * dist p q ≤ lam * dist q w := by
  obtain ⟨h1, h2⟩ := outward_prefix_calibration hκ hcomp hp hq hz hw hqz hκD hθ hθpi hangle ht
    hwz
  rw [dist_comm q p] at h1 h2
  constructor <;> nlinarith

theorem inward_prefix_radial_eq {X : Type*} [MetricSpace X] {p q w : X}
    (hw : dist q w + dist w p = dist q p) (lam : ℝ) :
    lam * dist p w - lam * dist p q = -(lam * dist q w) := by
  rw [dist_comm p w, dist_comm p q, ← hw]
  ring

end DifferentialGeometry.Geometry.Comparison

end

set_option autoImplicit false

noncomputable section

open Set Metric Real Bundle
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Comparison

universe u v

private theorem original_annular_chord {σ θ : ℝ} (hσ : 0 < σ) (hσone : σ < 1)
    (hθ : 0 < θ) (hθone : θ ≤ 1)
    (hbudget : 4 * cosh (sqrt σ * (σ⁻¹ + σ⁻¹)) * (1 - cos (θ / 2)) < 1 - cos σ) :
    modelSideNegCurvature σ σ⁻¹ σ⁻¹ (Real.pi - σ) < 2 * σ⁻¹ * cos (θ / 2) := by
  let L := σ⁻¹
  let c := 2 * L * cos (θ / 2)
  have hL : 0 < L := inv_pos.mpr hσ
  have hc : 0 ≤ c := by
    apply mul_nonneg (by positivity)
    exact cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [two_le_pi]⟩
  have hcmax : c ≤ L + L := by
    have := mul_le_mul_of_nonneg_left (cos_le_one (θ / 2)) (show 0 ≤ 2 * L by positivity)
    dsimp [c]
    linarith
  have hangle : Real.pi - σ < comparisonAngleNegCurvature σ L L c := by
    have he : cosh (sqrt σ * (L + L)) * (L + L - c) * (L + L) / (L * L) =
        4 * cosh (sqrt σ * (L + L)) * (1 - cos (θ / 2)) := by
      dsimp [c]
      field_simp [hL.ne']
      ring
    have hb : cosh (sqrt σ * (L + L)) * (L + L - c) * (L + L) / (L * L) <
        1 - cos σ := by
      rw [he]
      exact hbudget
    simpa only [sq_sqrt hσ.le] using DifferentialGeometry.Geometry.Metric.Approximation.pi_sub_lt_comparisonAngleNegCurvature_of_excess
      (sqrt_nonneg σ) hL hL (by simpa only [sub_self, abs_zero] using hc) hcmax hσ.le hb
  have hφ : Real.pi - σ ∈ Icc (0 : ℝ) Real.pi :=
    ⟨by linarith [two_le_pi], by linarith⟩
  have hle : modelSideNegCurvature σ L L (Real.pi - σ) ≤ c := by
    calc
      modelSideNegCurvature σ L L (Real.pi - σ) ≤
          modelSideNegCurvature σ L L (comparisonAngleNegCurvature σ L L c) :=
        modelSideNegCurvature_mono_angle hσ.le hL.le hL.le hφ.1
          (comparisonAngleNegCurvature_mem_Icc σ L L c).2 hangle.le
      _ = c := modelSideNegCurvature_comparisonAngle hσ.le hL hL
        (by simpa only [sub_self, abs_zero] using hc) hcmax
  apply lt_of_le_of_ne hle
  intro heq
  have h := comparisonAngleNegCurvature_modelSide hσ.le hL hL hφ
  rw [heq] at h
  linarith

theorem exists_annular_strainer_constants {σ : ℝ} (hσ : 0 < σ) (hσone : σ < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      modelSideNegCurvature σ σ⁻¹ σ⁻¹ (Real.pi - σ) < 2 * σ⁻¹ * cos (θ / 2) ∧
      let δσ := min (1 / 600 : ℝ) (min (1 / 60) ((1 - cos θ) / 600))
      let Λσ := max (20 * σ⁻¹) (max ((1 / 60) / sqrt σ) 2)
      ∀ (X : Type u) (C : Type v) [MetricSpace X] [MetricSpace C],
      (∀ x y : X, ∃ f : Icc (0 : ℝ) 1 → X, Continuous f ∧
        f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = y ∧
          ∀ s t, dist (f s) (f t) = dist x y * dist s t) →
      ∀ (p : X) (o : C), DifferentialGeometry.Geometry.Metric.RadialConeData o → ∀ {δ : ℝ}, DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox p o δ →
      δ < δσ → fourPointComparison ((1 / 60) ^ 2) (ball p 21) →
      ∀ q : X, 1 / 10 ≤ dist p q → dist p q ≤ 10 →
      ∃ z : X, dist q z = dist p q ∧ 2 * dist p q - dist p z < 15 * δ ∧
        Real.pi - θ < comparisonAngleNegCurvature ((1 / 60) ^ 2)
          (dist q p) (dist q z) (dist p z) ∧
        (∀ x : X, 0 < dist q x → dist q x + dist x z = dist q z →
          0 ≤ dist q p + dist q x - dist p x ∧
          dist q p + dist q x - dist p x < 2 * dist q x * (1 - cos θ) ∧
          ∀ μ : ℝ, 0 < μ → μ * dist q x - 2 * (μ * dist q x) * (1 - cos θ) <
            μ * dist p x - μ * dist p q ∧
            μ * dist p x - μ * dist p q ≤ μ * dist q x) ∧
        ∀ lam : ℝ, Λσ ≤ lam → ∃ a b : X,
          dist q a = σ⁻¹ / lam ∧ dist q b = σ⁻¹ / lam ∧
          dist q a + dist a p = dist q p ∧ dist q b + dist b z = dist q z ∧
          Real.pi - σ < comparisonAngleNegCurvature σ (lam * dist q a) (lam * dist q b)
            (lam * dist a b) := by
  obtain ⟨θ, hθ, hθone, hθbudget⟩ := DifferentialGeometry.Geometry.Metric.Approximation.exists_annular_strainer_angle hσ hσone
  have hcosθ : 0 < 1 - cos θ := by
    have h := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [two_le_pi]) hθ
    rw [cos_zero] at h
    linarith
  set L : ℝ := σ⁻¹ with hL
  have hLpos : 0 < L := inv_pos.mpr hσ
  refine ⟨θ, hθ, hθone, original_annular_chord hσ hσone hθ hθone hθbudget, ?_⟩
  dsimp only
  intro X C mX mC hsegments p o H δ φ hδ hcomp q hq1 hq2
  have hseg' : ∀ x y : X, ∃ c : Icc (0 : ℝ) 1 → X,
      c ⟨0, by norm_num⟩ = x ∧ c ⟨1, by norm_num⟩ = y ∧
        ∀ s t, dist (c s) (c t) = dist x y * dist s t := by
    intro x y
    obtain ⟨f, _, h0, h1, hd⟩ := hsegments x y
    exact ⟨f, h0, h1, hd⟩
  have hδpos := φ.error_pos
  have hδ1 : δ < 1 / 100 :=
    (hδ.trans_le (min_le_left _ _)).trans (by norm_num)
  have hδ2 : δ < (1 - cos θ) / 600 :=
    hδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set D : ℝ := dist p q with hD
  have hDpos : 0 < D := by linarith
  obtain ⟨q', hpq', hlow, hhigh⟩ := φ.exists_outward_point_on_annulus H hsegments
    (a := 1 / 10) (b := 10) (by norm_num) (by norm_num) (by linarith) (by linarith) ⟨hq1, hq2⟩
  obtain ⟨z, -, hqz, -, hzq', -, -, -⟩ :=
    exists_equal_radius_endpoints_with_excess_le hseg' q q' q' dist_nonneg hlow hlow
  have hpz_low : 2 * D - 15 * δ < dist p z := by
    have h := dist_triangle p z q'
    linarith
  have hpz_up : dist p z ≤ 2 * D := by
    have h := dist_triangle p q z
    linarith
  have hpz_nonneg : 0 ≤ dist p z := dist_nonneg
  have hqp : dist q p = D := dist_comm q p
  have hangle0 : π - θ < comparisonAngleNegCurvature ((1 / 60) ^ 2) D D (dist p z) := by
    apply pi_sub_lt_comparisonAngle_equal (by norm_num) hDpos hpz_nonneg hpz_up
      (by nlinarith only [hq2]) hθ.le
    rw [div_lt_iff₀ hDpos]
    have : 4 * (2 * D - dist p z) < 60 * δ := by linarith only [hpz_low]
    nlinarith only [this, hδ2, hq1, hcosθ]
  refine ⟨z, hqz, by linarith, by rw [hqp, hqz]; exact hangle0, ?_, ?_⟩
  · intro x hx hxz
    have hpB : p ∈ ball p 21 := mem_ball_self (by norm_num)
    have hqB : q ∈ ball p 21 := by change dist q p < 21; rw [hqp]; linarith
    have hzB : z ∈ ball p 21 := by change dist z p < 21; rw [dist_comm]; linarith
    have hxB : x ∈ ball p 21 := by
      change dist x p < 21
      have h1 := dist_triangle x q p
      have h2 := dist_nonneg (x := x) (y := z)
      rw [dist_comm x q] at h1
      linarith
    have hκD : (1 / 60 : ℝ) * dist q p ≤ 1 := by rw [hqp]; linarith
    have hθpi : θ ≤ Real.pi / 2 := by linarith [two_le_pi]
    have hangle : Real.pi - θ < comparisonAngleNegCurvature ((1 / 60) ^ 2)
        (dist q p) (dist q z) (dist p z) := by rw [hqp, hqz]; exact hangle0
    obtain ⟨hnonneg, herror⟩ := outward_prefix_calibration (by norm_num : (0 : ℝ) < 1 / 60)
      hcomp hpB hqB hzB hxB (by rw [hqz, hqp]) hκD hθ hθpi hangle hx hxz
    exact ⟨hnonneg, herror, fun μ hμ => outward_prefix_calibration_scaled
      (by norm_num : (0 : ℝ) < 1 / 60) hcomp hpB hqB hzB hxB
      (by rw [hqz, hqp]) hκD hθ hθpi hangle hx hxz hμ⟩
  · intro lam hΛ
    have hlam : 20 * L ≤ lam := (le_max_left _ _).trans hΛ
    set s : ℝ := L / lam with hs
    have hlampos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
    have hspos : 0 < s := div_pos hLpos hlampos
    have hs20 : s ≤ 1 / 20 := by
      rw [hs, div_le_iff₀ hlampos]
      linarith
    have hsD : s ≤ D := by linarith
    obtain ⟨a, b, hqa, hqb, hap, hbz, -, -⟩ :=
      exists_equal_radius_endpoints_with_excess_le hseg' q p z hspos.le
        (by rw [hqp]; exact hsD) (by rw [hqz]; exact hsD)
    have hmem (x : X) (hx : dist x p < 21) : x ∈ ball p 21 := hx
    have hpB : p ∈ ball p 21 := mem_ball_self (by norm_num)
    have hqB : q ∈ ball p 21 := hmem q (by rw [hqp]; linarith)
    have hzB : z ∈ ball p 21 := hmem z (by rw [dist_comm]; linarith)
    have haB : a ∈ ball p 21 := hmem a (by rw [hap, hqp]; linarith)
    have hbB : b ∈ ball p 21 := hmem b (by
      have h := dist_triangle b q p
      rw [dist_comm b q, hqb, hqp] at h
      linarith)
    have hzq : z ≠ q := by
      intro h
      rw [h, dist_self] at hqz
      linarith
    have haq : a ≠ q := by
      intro h
      rw [h, dist_self] at hqa
      linarith
    have hκ : (0 : ℝ) ≤ (1 / 60) ^ 2 := by positivity
    have hsh1 := comparisonAngleNegCurvature_le_of_shortening_left hκ hcomp hqB haB hpB hzB
      (by rw [hqa]; exact hspos) hzq (by rw [hqa, hap]; ring)
    have hsh2 := comparisonAngleNegCurvature_le_of_shortening_right hκ hcomp hqB hbB hzB haB
      (by rw [hqb]; exact hspos) haq (by rw [hqb, hbz]; ring)
    have hangle_s : π - θ < comparisonAngleNegCurvature ((1 / 60) ^ 2) s s (dist a b) := by
      have h0 : π - θ < comparisonAngleNegCurvature ((1 / 60) ^ 2) (dist q p) (dist q z)
          (dist p z) := by rw [hqp, hqz]; exact hangle0
      have h := (h0.trans_le hsh1).trans_le hsh2
      rwa [hqa, hqb] at h
    have hab_up : dist a b ≤ 2 * s := by
      have h := dist_triangle a q b
      rw [dist_comm a q, hqa, hqb] at h
      linarith
    have hchord := DifferentialGeometry.Geometry.Metric.Approximation.two_mul_cos_half_lt_of_pi_sub_lt_comparisonAngleNegCurvature hκ hspos
      dist_nonneg hab_up hθ.le (by linarith [two_le_pi]) hangle_s
    have hlams : lam * s = L := by
      rw [hs]
      field_simp
    have hc_up : lam * dist a b ≤ L + L := by
      calc
        lam * dist a b ≤ lam * (2 * s) := mul_le_mul_of_nonneg_left hab_up hlampos.le
        _ = L + L := by rw [mul_left_comm, hlams]; ring
    have hc_low : 2 * L * cos (θ / 2) < lam * dist a b := by
      calc
        2 * L * cos (θ / 2) = lam * (2 * s * cos (θ / 2)) := by rw [← hlams]; ring
        _ < lam * dist a b := mul_lt_mul_of_pos_left hchord hlampos
    have hfinal : π - σ < comparisonAngleNegCurvature (sqrt σ ^ 2) L L (lam * dist a b) := by
      apply DifferentialGeometry.Geometry.Metric.Approximation.pi_sub_lt_comparisonAngleNegCurvature_of_excess (sqrt_nonneg σ) hLpos hLpos
        (by rw [sub_self, abs_zero]; positivity) hc_up hσ.le
      have hK : 0 < cosh (sqrt σ * (L + L)) := cosh_pos _
      rw [div_lt_iff₀ (by positivity)]
      have hexcess : L + L - lam * dist a b < 2 * L * (1 - cos (θ / 2)) := by
        linarith only [hc_low]
      have h1 : cosh (sqrt σ * (L + L)) * (L + L - lam * dist a b) * (L + L) <
          cosh (sqrt σ * (L + L)) * (2 * L * (1 - cos (θ / 2))) * (L + L) := by
        apply mul_lt_mul_of_pos_right _ (by positivity)
        exact mul_lt_mul_of_pos_left hexcess hK
      have h2 : cosh (sqrt σ * (L + L)) * (2 * L * (1 - cos (θ / 2))) * (L + L) =
          (4 * cosh (sqrt σ * (σ⁻¹ + σ⁻¹)) * (1 - cos (θ / 2))) * (L * L) := by
        rw [hL]
        ring
      have h3 : (4 * cosh (sqrt σ * (σ⁻¹ + σ⁻¹)) * (1 - cos (θ / 2))) * (L * L) <
          (1 - cos σ) * (L * L) := mul_lt_mul_of_pos_right hθbudget (by positivity)
      exact (h1.trans_eq h2).trans h3
    rw [sq_sqrt hσ.le] at hfinal
    refine ⟨a, b, hqa, hqb, by rw [hqa, hap]; ring, by rw [hqb, hbz]; ring, ?_⟩
    rw [hqa, hqb, hlams]
    exact hfinal

section Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem exists_simultaneous_original_annular_strainers {σ : ℝ} (hσ : 0 < σ) (hσone : σ < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      modelSideNegCurvature σ σ⁻¹ σ⁻¹ (Real.pi - σ) < 2 * σ⁻¹ * cos (θ / 2) ∧
      let δσ := min (1 / 600 : ℝ) (min (1 / 60) ((1 - cos θ) / 600))
      let Λσ := max (20 * σ⁻¹) (max ((1 / 60) / sqrt σ) 2)
      ∀ (M : Type u) [MetricSpace M] [ChartedSpace H M]
        [IsManifold I ∞ M] [SigmaCompactSpace M] [CompleteSpace M]
        [RiemannianBundle (fun x : M => TangentSpace I x)]
        [IsRiemannianManifold I M]
        [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
        (g : SmoothRiemannianMetric I M), IsMetricNorm g → ∀ p : M,
      (∀ y ∈ ball p 400, SectionalBoundedBelowAt g y (-((1 / 60) ^ 2))) →
      ∀ (C : Type v) [MetricSpace C] (o : C), DifferentialGeometry.Geometry.Metric.RadialConeData o →
      ∀ {δ : ℝ}, DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox p o δ → δ < δσ →
      ∀ q : M, 1 / 10 ≤ dist p q → dist p q ≤ 10 →
      ∃ z : M, dist q z = dist p q ∧ 2 * dist p q - dist p z < 15 * δ ∧
        Real.pi - θ < comparisonAngleNegCurvature ((1 / 60) ^ 2)
          (dist q p) (dist q z) (dist p z) ∧
        (∀ x : M, 0 < dist q x → dist q x + dist x z = dist q z →
          0 ≤ dist q p + dist q x - dist p x ∧
          dist q p + dist q x - dist p x < 2 * dist q x * (1 - cos θ) ∧
          ∀ μ : ℝ, 0 < μ → μ * dist q x - 2 * (μ * dist q x) * (1 - cos θ) <
            μ * dist p x - μ * dist p q ∧
            μ * dist p x - μ * dist p q ≤ μ * dist q x) ∧
        ∀ lam : ℝ, Λσ ≤ lam → ∃ hlam : 0 < lam,
          (∀ y ∈ riemannianBallOf (scaleMetric (lam ^ 2) (pow_pos hlam 2) g) q σ⁻¹,
            SectionalBoundedBelowAt (scaleMetric (lam ^ 2) (pow_pos hlam 2) g) y (-σ)) ∧
          ∃ a b : M,
          dist q a = σ⁻¹ / lam ∧ dist q b = σ⁻¹ / lam ∧
          dist q a + dist a p = dist q p ∧ dist q b + dist b z = dist q z ∧
          Real.pi - σ < comparisonAngleNegCurvature σ (lam * dist q a) (lam * dist q b)
            (lam * dist a b) := by
  obtain ⟨θ, hθ, hθone, hside, hkernel⟩ :=
    exists_annular_strainer_constants.{u, v} hσ hσone
  refine ⟨θ, hθ, hθone, hside, ?_⟩
  dsimp only at hkernel ⊢
  intro M mM cM sM scM cmM rM rmM crM g hEnorm p hsec C mC o H δ φ hδ q hq1 hq2
  have hmetric : ∀ a b : M, riemannianEDistOf g a b = ENNReal.ofReal (dist a b) := by
    intro a b
    rw [riemannianEDistOf_eq_riemannianEDist g hEnorm,
      ← IsRiemannianManifold.out (I := I), edist_dist]
  have hcomp : fourPointComparison ((1 / 60) ^ 2) (ball p 21) := by
    apply fourPointComparison_of_sectional_lower_bound_on_eight_ball g hmetric p (by positivity)
    intro y hy
    exact hsec y (_root_.Metric.ball_subset_ball (by norm_num) hy)
  obtain ⟨z, hz, he, ha, hpref, hanchors⟩ :=
    hkernel M C (DifferentialGeometry.Geometry.Comparison.exists_riemannian_metric_segment g hEnorm)
      p o H φ hδ hcomp q hq1 hq2
  refine ⟨z, hz, he, ha, hpref, ?_⟩
  intro lam hΛ
  have hL : σ⁻¹ ≤ lam := by
    have h := (le_max_left _ _).trans hΛ
    have hi : 0 < σ⁻¹ := inv_pos.mpr hσ
    linarith
  have hlam : 0 < lam := (inv_pos.mpr hσ).trans_le hL
  refine ⟨hlam, ?_, hanchors lam hΛ⟩
  intro y hy
  have hσlam : 1 ≤ σ * lam := by
    have h := mul_le_mul_of_nonneg_left hL hσ.le
    rwa [mul_inv_cancel₀ hσ.ne'] at h
  have hy' : y ∈ riemannianBallOf g q (σ⁻¹ / lam) := by
    have h := riemannianBallOf_scaleMetric (lam ^ 2) (pow_pos hlam 2) g q (σ⁻¹ / lam)
    rw [Real.sqrt_sq hlam.le, show lam * (σ⁻¹ / lam) = σ⁻¹ by field_simp] at h
    rwa [h] at hy
  have hs1 : σ⁻¹ / lam ≤ 1 := by
    rw [div_le_one hlam]
    exact hL
  have hyp : y ∈ ball p 400 := by
    rw [DifferentialGeometry.Geometry.Metric.riemannianBallOf_eq_ball_of_isMetricNorm
      g hEnorm] at hy'
    have h1 : dist y q < σ⁻¹ / lam := hy'
    change dist y p < 400
    linarith [dist_triangle y q p, dist_comm q p]
  have h := DifferentialGeometry.Geometry.Metric.sectionalBoundedBelowAt_scaleMetric
    ((hsec y hyp).mono (show -(σ * lam ^ 2) ≤ -((1 / 60) ^ 2) by nlinarith))
    (lam ^ 2) (pow_pos hlam 2)
  rwa [show -(σ * lam ^ 2) / lam ^ 2 = -σ by field_simp] at h

end Riemannian

end DifferentialGeometry.Geometry.Comparison
