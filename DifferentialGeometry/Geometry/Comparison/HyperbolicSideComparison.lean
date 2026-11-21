module

public import DifferentialGeometry.Geometry.Comparison.FourPoint
public import DifferentialGeometry.Analysis.SpecialFunctions.Trigonometric.RadialModel

@[expose] public section

set_option autoImplicit false

open Set Real

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

private theorem sinh_weighted_cosh_le_of_cosine_sum {a b l S C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hl : 0 < l)
    (hsum : 0 ≤ (cosh a * cosh l - cosh S) / (sinh a * sinh l) +
      (cosh l * cosh b - cosh C) / (sinh l * sinh b)) :
    sinh b * cosh S + sinh a * cosh C ≤ sinh (a + b) * cosh l := by
  have hsa := sinh_pos_iff.mpr ha
  have hsb := sinh_pos_iff.mpr hb
  have hsl := sinh_pos_iff.mpr hl
  have h := mul_nonneg hsum (show 0 ≤ sinh a * sinh b * sinh l by positivity)
  have heq : ((cosh a * cosh l - cosh S) / (sinh a * sinh l) +
      (cosh l * cosh b - cosh C) / (sinh l * sinh b)) * (sinh a * sinh b * sinh l) =
      sinh b * (cosh a * cosh l - cosh S) + sinh a * (cosh l * cosh b - cosh C) := by
    field_simp
  rw [heq] at h
  rw [sinh_add]
  nlinarith

theorem hyperbolic_side_comparison_of_fourPointComparison
    {X : Type*} [MetricSpace X] {Ω : Set X} (hcomp : fourPointComparison 1 Ω)
    {q u x z : X} (hq : q ∈ Ω) (hu : u ∈ Ω) (hx : x ∈ Ω) (hz : z ∈ Ω)
    (ha : 0 < dist q u) (hb : 0 < dist u x)
    (hparts : dist q x = dist q u + dist u x) :
    sinh (dist u x) * cosh (dist q z) + sinh (dist q u) * cosh (dist x z) ≤
      sinh (dist q x) * cosh (dist u z) := by
  by_cases hzu : z = u
  · subst z
    rw [dist_self, cosh_zero, mul_one, hparts, sinh_add, dist_comm x u]
    ring_nf
    exact le_rfl
  have hl : 0 < dist u z := dist_pos.mpr (Ne.symm hzu)
  have hau : 0 < dist u q := by rwa [dist_comm]
  have hang := hcomp u hu q hq x hx z hz (dist_pos.mp hau).symm
    (dist_pos.mp hb).symm hzu
  have hstraight : comparisonAngleNegCurvature 1 (dist u q) (dist u x) (dist q x) = Real.pi := by
    rw [hparts, dist_comm q u]
    exact comparisonAngleNegCurvature_add (by norm_num) hau hb
  rw [hstraight] at hang
  have hcos : 0 ≤ cos (comparisonAngleNegCurvature 1 (dist u x) (dist u z) (dist x z)) +
      cos (comparisonAngleNegCurvature 1 (dist u z) (dist u q) (dist z q)) := by
    apply cos_add_cos_nonneg_of_sum_le_pi (comparisonAngleNegCurvature_mem_Icc _ _ _ _)
      (comparisonAngleNegCurvature_mem_Icc _ _ _ _)
    linarith
  have hcos1 := cos_comparisonAngleNegCurvature_of_pos (by norm_num : (0 : ℝ) < 1) hb hl
    (by simpa only [dist_comm u x, dist_comm u z] using abs_dist_sub_le x z u) (dist_triangle_left x z u)
  have hcos2 := cos_comparisonAngleNegCurvature_of_pos (by norm_num : (0 : ℝ) < 1) hl hau
    (by simpa only [dist_comm u z, dist_comm u q] using abs_dist_sub_le z q u) (dist_triangle_left z q u)
  simp only [sqrt_one, one_mul] at hcos1 hcos2
  rw [hcos1, hcos2] at hcos
  have h := sinh_weighted_cosh_le_of_cosine_sum hb hau hl hcos
  simpa only [dist_comm u q, dist_comm z q, dist_comm x z, add_comm (dist u x), ← hparts,
    add_comm] using h

theorem comparisonAngleNegCurvature_one_le_of_shortening_left
    {X : Type*} [MetricSpace X] {Ω : Set X} (hcomp : fourPointComparison 1 Ω)
    {q u x z : X} (hq : q ∈ Ω) (hu : u ∈ Ω) (hx : x ∈ Ω) (hz : z ∈ Ω)
    (ha : 0 < dist q u) (hb : 0 < dist u x) (hzq : z ≠ q)
    (hparts : dist q x = dist q u + dist u x) :
    comparisonAngleNegCurvature 1 (dist q x) (dist q z) (dist x z) ≤
      comparisonAngleNegCurvature 1 (dist q u) (dist q z) (dist u z) := by
  have hw := hyperbolic_side_comparison_of_fourPointComparison hcomp hq hu hx hz ha hb hparts
  have hS : 0 < dist q z := dist_pos.mpr hzq.symm
  have hL : 0 < dist q x := by rw [hparts]; positivity
  have hsa : 0 < sinh (dist q u) := sinh_pos_iff.mpr ha
  have hsS : 0 < sinh (dist q z) := sinh_pos_iff.mpr hS
  have hsL : 0 < sinh (dist q x) := sinh_pos_iff.mpr hL
  have hid : sinh (dist q x) * cosh (dist q u) - sinh (dist q u) * cosh (dist q x) =
      sinh (dist u x) := by
    have heq : dist q x - dist q u = dist u x := by linarith
    rw [mul_comm (sinh (dist q u)) (cosh (dist q x)), ← sinh_sub, heq]
  simp only [comparisonAngleNegCurvature, one_ne_zero, ite_false, sqrt_one, one_mul]
  apply arccos_le_arccos
  apply (div_le_div_iff₀ (mul_pos hsa hsS) (mul_pos hsL hsS)).mpr
  have h := mul_nonneg (sub_nonneg.mpr hw) hsS.le
  nlinarith [congrArg (fun w => w * cosh (dist q z) * sinh (dist q z)) hid]

end DifferentialGeometry.Geometry.Comparison.Toponogov

section

set_option autoImplicit false

open Set Real

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X : Type*} [MetricSpace X]

theorem dist_radial_points_lower_of_fourPointComparison
    {Ω : Set X} (hcomp : fourPointComparison 1 Ω)
    {q x y u v : X} (hq : q ∈ Ω) (hx : x ∈ Ω) (hy : y ∈ Ω) (hu : u ∈ Ω) (hv : v ∈ Ω)
    {D t : ℝ} (hr : 0 < dist q x) (hs : 0 < dist q y)
    (hrD : dist q x ≤ D) (hsD : dist q y ≤ D) (ht : t ∈ Ioo 0 1)
    (hqu : dist q u = t * dist q x) (hux : dist u x = (1 - t) * dist q x)
    (hqv : dist q v = t * dist q y) (hvy : dist v y = (1 - t) * dist q y) :
    (t * D / sinh D) * dist x y ≤ dist u v := by
  have hqu0 : 0 < dist q u := by rw [hqu]; exact mul_pos ht.1 hr
  have hux0 : 0 < dist u x := by rw [hux]; exact mul_pos (sub_pos.mpr ht.2) hr
  have hqv0 : 0 < dist q v := by rw [hqv]; exact mul_pos ht.1 hs
  have hvy0 : 0 < dist v y := by rw [hvy]; exact mul_pos (sub_pos.mpr ht.2) hs
  have h1 := comparisonAngleNegCurvature_one_le_of_shortening_left hcomp hq hu hx hy
    hqu0 hux0 (dist_pos.mp hs).symm (by rw [hqu, hux]; ring)
  have h2 := comparisonAngleNegCurvature_one_le_of_shortening_left hcomp hq hv hy hu
    hqv0 hvy0 (dist_pos.mp hqu0).symm (by rw [hqv, hvy]; ring)
  have h2' : comparisonAngleNegCurvature 1 (dist q u) (dist q y) (dist u y) ≤
      comparisonAngleNegCurvature 1 (dist q u) (dist q v) (dist u v) := by
    simpa only [comparisonAngleNegCurvature_comm 1 (dist q u), dist_comm u y, dist_comm u v] using h2
  let C := cos (comparisonAngleNegCurvature 1 (dist q x) (dist q y) (dist x y))
  have hcos : cos (comparisonAngleNegCurvature 1 (dist q u) (dist q v) (dist u v)) ≤ C :=
    cos_le_cos_of_nonneg_of_le_pi (comparisonAngleNegCurvature_mem_Icc _ _ _ _).1
      (comparisonAngleNegCurvature_mem_Icc _ _ _ _).2 (h1.trans h2')
  have hbig := cos_comparisonAngleNegCurvature_of_pos (by norm_num : (0 : ℝ) < 1) hr hs
    (by simpa only [dist_comm q x, dist_comm q y] using abs_dist_sub_le x y q)
    (dist_triangle_left x y q)
  have hsmall := cos_comparisonAngleNegCurvature_of_pos (by norm_num : (0 : ℝ) < 1) hqu0 hqv0
    (by simpa only [dist_comm q u, dist_comm q v] using abs_dist_sub_le u v q)
    (dist_triangle_left u v q)
  simp only [sqrt_one, one_mul] at hbig hsmall
  have hden : 0 < sinh (dist q x) * sinh (dist q y) :=
    mul_pos (sinh_pos_iff.mpr hr) (sinh_pos_iff.mpr hs)
  have hcLaw : cosh (dist x y) = cosh (dist q x) * cosh (dist q y) -
      sinh (dist q x) * sinh (dist q y) * C := by
    have hh := (eq_div_iff hden.ne').mp hbig
    dsimp [C]
    nlinarith
  have hsmallDen : 0 < sinh (dist q u) * sinh (dist q v) :=
    mul_pos (sinh_pos_iff.mpr hqu0) (sinh_pos_iff.mpr hqv0)
  rw [hsmall] at hcos
  have hdLaw : cosh (t * dist q x) * cosh (t * dist q y) -
      sinh (t * dist q x) * sinh (t * dist q y) * C ≤ cosh (dist u v) := by
    have hh := (div_le_iff₀ hsmallDen).mp hcos
    rw [hqu, hqv] at hh
    nlinarith
  exact radial_side_lower_of_cosine_laws hr.le hs.le hrD hsD dist_nonneg dist_nonneg
    (hr.trans_le hrD) ⟨ht.1.le, ht.2.le⟩ (cos_le_one _) hcLaw hdLaw

end DifferentialGeometry.Geometry.Comparison.Toponogov
end

section

set_option autoImplicit false

open Set Real

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem dist_radial_points_lower_including_zero_arms
    {X : Type*} [MetricSpace X] {Ω : Set X} (hcomp : fourPointComparison 1 Ω)
    {q x y u v : X} (hq : q ∈ Ω) (hx : x ∈ Ω) (hy : y ∈ Ω) (hu : u ∈ Ω) (hv : v ∈ Ω)
    {D t : ℝ} (hD : 0 < D) (hrD : dist q x ≤ D) (hsD : dist q y ≤ D)
    (ht : t ∈ Ioo 0 1)
    (hqu : dist q u = t * dist q x) (hux : dist u x = (1 - t) * dist q x)
    (hqv : dist q v = t * dist q y) (hvy : dist v y = (1 - t) * dist q y) :
    (t * D / sinh D) * dist x y ≤ dist u v := by
  have hcoef : t * D / sinh D ≤ t := by
    apply (div_le_iff₀ (sinh_pos_iff.mpr hD)).mpr
    exact mul_le_mul_of_nonneg_left (self_le_sinh_iff.mpr hD.le) ht.1.le
  by_cases hqx : q = x
  · subst x
    have huq : u = q := by
      have hz : dist q u = 0 := by simpa only [dist_self, mul_zero] using hqu
      exact (dist_eq_zero.mp hz).symm
    subst u
    rw [hqv]
    exact mul_le_mul_of_nonneg_right hcoef dist_nonneg
  by_cases hqy : q = y
  · subst y
    have hvq : v = q := by
      have hz : dist q v = 0 := by simpa only [dist_self, mul_zero] using hqv
      exact (dist_eq_zero.mp hz).symm
    subst v
    rw [dist_comm x q, dist_comm u q, hqu]
    exact mul_le_mul_of_nonneg_right hcoef dist_nonneg
  exact dist_radial_points_lower_of_fourPointComparison hcomp hq hx hy hu hv
    (dist_pos.mpr hqx) (dist_pos.mpr hqy) hrD hsD ht hqu hux hqv hvy

end DifferentialGeometry.Geometry.Comparison.Toponogov
end
