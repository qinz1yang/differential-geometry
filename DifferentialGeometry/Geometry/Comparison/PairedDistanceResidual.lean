module

public import DifferentialGeometry.Analysis.SpecialFunctions.Trigonometric.AngleEstimates
public import DifferentialGeometry.Analysis.SpecialFunctions.Trigonometric.HyperbolicSlope
public import DifferentialGeometry.Geometry.Comparison.FourPoint
public import DifferentialGeometry.Geometry.Comparison.ModelAngle
public import DifferentialGeometry.Geometry.Comparison.ModelAngleFiniteDifference
public import DifferentialGeometry.Geometry.Comparison.PairedAngleComparison
public import DifferentialGeometry.Topology.MetricSpace.AlmostRadialPoint
public import DifferentialGeometry.Topology.MetricSpace.CoordinateResidual
public import DifferentialGeometry.Topology.MetricSpace.DistanceCoordinates
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

set_option autoImplicit false

open Set Metric Real

section

open Set Real

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem comparisonAngles_of_small_triangle_excess
    {a A r t s η δ : ℝ} (ha : 0 < a) (har : a ≤ r) (hrA : r ≤ A)
    (ht : 0 < t) (ht1 : t ≤ 1) (hta : t ≤ a / 2)
    (hηt : η ≤ t) (hs : r - t ≤ s) (hsη : s ≤ r - t + η)
    (hδ : 0 ≤ δ)
    (hbudget : sinh (A + 1) * η ≤ (1 - cos δ) * (sinh (a / 2) * t)) :
    Real.pi - δ ≤ comparisonAngleNegCurvature 1 s t r ∧
      comparisonAngleNegCurvature 1 r t s ≤ δ := by
  have hr : 0 < r := ha.trans_le har
  have hsbound : a / 2 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hsr : s ≤ r := by linarith
  have hst : t ≤ s := by linarith
  have hrt : t ≤ r := by linarith
  have hR : 0 < A + 1 := by linarith
  have hsinht : 0 < sinh t := sinh_pos_iff.mpr ht
  have hsinhs : 0 < sinh s := sinh_pos_iff.mpr hs0
  have hsinhr : 0 < sinh r := sinh_pos_iff.mpr hr
  have hsinhtlo : t ≤ sinh t := self_le_sinh_iff.mpr ht.le
  have hδcos : 0 ≤ 1 - cos δ := sub_nonneg.mpr (cos_le_one δ)
  have hds : sinh (a / 2) * t ≤ sinh s * sinh t :=
    mul_le_mul (sinh_le_sinh.mpr hsbound) hsinhtlo ht.le hsinhs.le
  have hdr : sinh (a / 2) * t ≤ sinh r * sinh t :=
    mul_le_mul (sinh_le_sinh.mpr (by linarith)) hsinhtlo ht.le hsinhr.le
  have hcos1 : cos (comparisonAngleNegCurvature 1 s t r) =
      (cosh s * cosh t - cosh r) / (sinh s * sinh t) := by
    simpa using cos_comparisonAngleNegCurvature_of_pos (by norm_num : (0 : ℝ) < 1)
      hs0 ht (by rw [abs_of_nonneg (sub_nonneg.mpr hst)]; linarith) (by linarith)
  have hcos2 : cos (comparisonAngleNegCurvature 1 r t s) =
      (cosh r * cosh t - cosh s) / (sinh r * sinh t) := by
    simpa using cos_comparisonAngleNegCurvature_of_pos (by norm_num : (0 : ℝ) < 1)
      hr ht (by rw [abs_of_nonneg (sub_nonneg.mpr hrt)]; exact hs) (by linarith)
  have hid1 := (eq_div_iff (mul_pos hsinhs hsinht).ne').mp hcos1
  have hid2 := (eq_div_iff (mul_pos hsinhr hsinht).ne').mp hcos2
  have hnum1 : cosh (s + t) - cosh r ≤ sinh (A + 1) * η := by
    have h := cosh_sub_le_sinh_mul_sub hr.le (by linarith : r ≤ s + t)
      (show s + t ≤ A + 1 by linarith)
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (sinh_pos_iff.mpr hR).le)
  have hnum2 : cosh s - cosh (r - t) ≤ sinh (A + 1) * η := by
    have h := cosh_sub_le_sinh_mul_sub (sub_nonneg.mpr hrt) hs (show s ≤ A + 1 by linarith)
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (sinh_pos_iff.mpr hR).le)
  rw [cosh_add] at hnum1
  rw [cosh_sub] at hnum2
  have hang1 : cos (comparisonAngleNegCurvature 1 s t r) ≤ cos (Real.pi - δ) := by
    rw [cos_pi_sub]
    have hb := hbudget.trans (mul_le_mul_of_nonneg_left hds hδcos)
    apply (mul_le_mul_iff_right₀ (mul_pos hsinhs hsinht)).mp
    nlinarith only [hid1, hnum1, hb]
  have hang2 : cos δ ≤ cos (comparisonAngleNegCurvature 1 r t s) := by
    have hb := hbudget.trans (mul_le_mul_of_nonneg_left hdr hδcos)
    apply (mul_le_mul_iff_right₀ (mul_pos hsinhr hsinht)).mp
    nlinarith only [hid2, hnum2, hb]
  constructor
  · by_contra h
    have hlt := cos_lt_cos_of_nonneg_of_le_pi
      (comparisonAngleNegCurvature_mem_Icc 1 s t r).1
      (show Real.pi - δ ≤ Real.pi by linarith) (lt_of_not_ge h)
    exact (not_lt_of_ge hang1) hlt
  · by_contra h
    have hlt := cos_lt_cos_of_nonneg_of_le_pi hδ
      (comparisonAngleNegCurvature_mem_Icc 1 r t s).2 (lt_of_not_ge h)
    exact (not_lt_of_ge hang2) hlt

end DifferentialGeometry.Geometry.Comparison.Toponogov

end

section

open Set Real

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem almost_radial_constants_pos {a A δ : ℝ} (ha : 0 < a) (haA : a ≤ A)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) :
    let C := sinh (A + 1) / sinh (a / 2)
    let ν := min (δ ^ 2) (min ((1 - cos δ) / C) 1)
    0 < ν ∧ ν ≤ δ ^ 2 ∧ ν ≤ 1 ∧
      sinh (A + 1) * ν ≤ (1 - cos δ) * sinh (a / 2) := by
  dsimp only
  let C := sinh (A + 1) / sinh (a / 2)
  let ν := min (δ ^ 2) (min ((1 - cos δ) / C) 1)
  change 0 < ν ∧ ν ≤ δ ^ 2 ∧ ν ≤ 1 ∧ _
  have hsa : 0 < sinh (a / 2) := sinh_pos_iff.mpr (by linarith)
  have hS : 0 < sinh (A + 1) := sinh_pos_iff.mpr (by linarith)
  have hC : 0 < C := div_pos hS hsa
  have hcos : 0 < 1 - cos δ := by
    have h := cos_lt_cos_of_nonneg_of_le_pi (show (0 : ℝ) ≤ 0 by rfl)
      (show δ ≤ Real.pi by linarith [Real.two_le_pi]) hδ
    rw [cos_zero] at h
    linarith
  have hν : 0 < ν := lt_min (sq_pos_of_pos hδ) (lt_min (div_pos hcos hC) zero_lt_one)
  have hνC : ν ≤ (1 - cos δ) / C := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨hν, min_le_left _ _, (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  have hb := (le_div_iff₀ hC).mp hνC
  have hCeq : C * sinh (a / 2) = sinh (A + 1) := div_mul_cancel₀ _ hsa.ne'
  change sinh (A + 1) * ν ≤ _
  calc
    sinh (A + 1) * ν = (ν * C) * sinh (a / 2) := by rw [mul_assoc, hCeq, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right hb hsa.le

variable {X : Type*} [MetricSpace X]

theorem exists_almost_radial_point_with_comparison_angles
    (hcurves : ∀ p u : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = p ∧ c 1 = u ∧
        eVariationOn c univ < ENNReal.ofReal (dist p u + η))
    (p u : X) {a A t δ : ℝ} (ha : 0 < a) (har : a ≤ dist p u) (hrA : dist p u ≤ A)
    (ht : 0 < t) (ht1 : t ≤ 1) (hta : t ≤ a / 2)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) :
    let C := sinh (A + 1) / sinh (a / 2)
    let ν := min (δ ^ 2) (min ((1 - cos δ) / C) 1)
    ∃ y : X, dist p y = t ∧
      dist p u - t ≤ dist y u ∧ dist y u < dist p u - t + ν * t ∧
      Real.pi - δ ≤ comparisonAngleNegCurvature 1 (dist y u) (dist y p) (dist u p) ∧
      comparisonAngleNegCurvature 1 (dist p u) (dist p y) (dist u y) ≤ δ ∧
      (1 - δ ^ 2) * t ≤ dist p u - dist y u ∧ dist p u - dist y u ≤ t ∧
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = p ∧ c 1 = u ∧
        eVariationOn c univ < ENNReal.ofReal (dist p u + ν * t) ∧
        ∃ s : unitInterval, c s = y ∧ ∀ v ≤ s, c v ∈ Metric.closedBall p t := by
  dsimp only
  let C := sinh (A + 1) / sinh (a / 2)
  let ν := min (δ ^ 2) (min ((1 - cos δ) / C) 1)
  obtain ⟨hν, hνδ, hν1, hνbudget⟩ := almost_radial_constants_pos ha (har.trans hrA) hδ hδ1
  change 0 < ν at hν
  change ν ≤ δ ^ 2 at hνδ
  change ν ≤ 1 at hν1
  change sinh (A + 1) * ν ≤ (1 - cos δ) * sinh (a / 2) at hνbudget
  obtain ⟨c, hc, hc0, hc1, hlen, s, hs, hslo, hshi, hbefore⟩ :=
    Metric.exists_almost_radial_point_of_arbitrarily_short_curves hcurves p u ht.le
      (by linarith : t ≤ dist p u) (mul_pos hν ht)
  have hbudget : sinh (A + 1) * (ν * t) ≤ (1 - cos δ) * (sinh (a / 2) * t) := by
    nlinarith [mul_le_mul_of_nonneg_right hνbudget ht.le]
  have hηt : ν * t ≤ t := by nlinarith
  obtain ⟨hang1, hang2⟩ := comparisonAngles_of_small_triangle_excess ha har hrA ht ht1 hta
    hηt hslo hshi.le hδ.le hbudget
  refine ⟨c s, hs, hslo, hshi, ?_, ?_, ?_, ?_, c, hc, hc0, hc1, hlen, s, rfl, hbefore⟩
  · simpa only [dist_comm (c s) p, dist_comm u p, hs] using hang1
  · simpa only [dist_comm u (c s), hs] using hang2
  · nlinarith [mul_le_mul_of_nonneg_right hνδ ht.le]
  · linarith

end DifferentialGeometry.Geometry.Comparison.Toponogov

end

section

open Set Real

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

private theorem opposite_change_and_angle {δ t E D θx θy : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 100) (ht : 0 < t)
    (hE : E ≤ δ ^ 2 * t) (hθx : 0 ≤ θx) (hθy : 0 ≤ θy) (hθyδ : θy ≤ 2 * δ)
    (hforward : |D + t * cos θx| ≤ E) (hback : |-D + t * cos θy| ≤ E) :
    (1 - 3 * δ ^ 2) * t ≤ D ∧ Real.pi - 4 * δ ≤ θx := by
  have hcos := cos_le_cos_of_nonneg_of_le_pi hθy
    (show 2 * δ ≤ Real.pi by linarith [two_le_pi]) hθyδ
  have hlower : 1 - 2 * δ ^ 2 ≤ cos θy := by
    nlinarith [one_sub_sq_div_two_le_cos (x := 2 * δ)]
  have hD : (1 - 3 * δ ^ 2) * t ≤ D := by
    have := mul_le_mul_of_nonneg_right hlower ht.le
    have := (abs_le.mp hback).2
    nlinarith
  refine ⟨hD, pi_sub_four_mul_le_of_one_add_cos_le hδ hδ1 hθx ?_⟩
  apply (mul_le_mul_iff_right₀ ht).mp
  have := (abs_le.mp hforward).2
  nlinarith

private theorem cross_change_le {δ t E D θx θy : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 100) (ht : 0 ≤ t)
    (hE : E ≤ δ ^ 2 * t) (hθx : 0 ≤ θx) (hθy : 0 ≤ θy)
    (hθxδ : θx ≤ Real.pi / 2 + 5 * δ) (hθyδ : θy ≤ Real.pi / 2 + 2 * δ)
    (hforward : |D + t * cos θx| ≤ E) (hback : |-D + t * cos θy| ≤ E) :
    |D| ≤ 6 * δ * t := by
  have hcosx := cos_le_cos_of_nonneg_of_le_pi hθx
    (show Real.pi / 2 + 5 * δ ≤ Real.pi by linarith [two_le_pi]) hθxδ
  have hcosy := cos_le_cos_of_nonneg_of_le_pi hθy
    (show Real.pi / 2 + 2 * δ ≤ Real.pi by linarith [two_le_pi]) hθyδ
  simp only [cos_add, cos_pi_div_two, sin_pi_div_two, zero_mul, one_mul, zero_sub] at hcosx hcosy
  have hx : -5 * δ ≤ cos θx := by linarith [sin_le (show 0 ≤ 5 * δ by positivity)]
  have hy : -2 * δ ≤ cos θy := by linarith [sin_le (show 0 ≤ 2 * δ by positivity)]
  have hsq : δ ^ 2 ≤ δ := by nlinarith
  have hEt : E ≤ δ * t := hE.trans (mul_le_mul_of_nonneg_right hsq ht)
  apply abs_le.mpr
  constructor
  · have := mul_le_mul_of_nonneg_right hy ht
    have := (abs_le.mp hback).2
    nlinarith [mul_nonneg hδ ht]
  · have := mul_le_mul_of_nonneg_right hx ht
    have := (abs_le.mp hforward).2
    nlinarith

theorem exists_paired_geometric_correction
    {X : Type*} [MetricSpace X]
    (hcurves : ∀ p u : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = p ∧ c 1 = u ∧
        eVariationOn c univ < ENNReal.ofReal (dist p u + η))
    {Ω V W : Set X} {x u v : X} {a A δ t : ℝ}
    (hcomp : fourPointComparison 1 Ω) (hV : V ⊆ Ω)
    (hanchors : insert u (insert v W) ⊆ Ω)
    (ha : 0 < a) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100)
    (ht : 0 < t) (ht1 : t ≤ 1) (hta : t ≤ a / 2)
    (hscale : t ≤ δ ^ 2 / (4 * cosh (A + 1) / sinh a))
    (hball : Metric.closedBall x t ⊆ V)
    (hbounds : ∀ z ∈ V, ∀ c ∈ insert u (insert v W), dist z c ∈ Icc a A)
    (hpair : ∀ z ∈ V, Real.pi - δ <
      comparisonAngleNegCurvature 1 (dist z u) (dist z v) (dist u v))
    (hcross : ∀ z ∈ V, ∀ c ∈ W,
      Real.pi / 2 - δ < comparisonAngleNegCurvature 1 (dist z u) (dist z c) (dist u c) ∧
      Real.pi / 2 - δ < comparisonAngleNegCurvature 1 (dist z v) (dist z c) (dist v c)) :
    ∃ y ∈ V, dist x y = t ∧
      (1 - δ ^ 2) * t ≤ dist x u - dist y u ∧ dist x u - dist y u ≤ t ∧
      (1 - 3 * δ ^ 2) * t ≤ dist y v - dist x v ∧ dist y v - dist x v ≤ t ∧
      ∀ c ∈ W, |dist y c - dist x c| ≤ 6 * δ * t := by
  have hx : x ∈ V := hball (Metric.mem_closedBall_self ht.le)
  have hu : u ∈ insert u (insert v W) := mem_insert _ _
  have hv : v ∈ insert u (insert v W) := mem_insert_of_mem _ (mem_insert _ _)
  have hxub := hbounds x hx u hu
  obtain ⟨y, hxy, _, _, hang, _, hdrop, hdropupper, _⟩ :=
    exists_almost_radial_point_with_comparison_angles hcurves x u ha hxub.1 hxub.2
      ht ht1 hta hδ hδ1
  have hy : y ∈ V := hball (by rw [Metric.mem_closedBall, dist_comm y x, hxy])
  let θ (z b c : X) := comparisonAngleNegCurvature 1 (dist z b) (dist z c) (dist b c)
  have hsym (z b c : X) : θ z b c = θ z c b := by
    dsimp [θ]
    rw [comparisonAngleNegCurvature_comm, dist_comm b c]
  have hθ0 (z b c : X) : 0 ≤ θ z b c := (comparisonAngleNegCurvature_mem_Icc _ _ _ _).1
  change Real.pi - δ ≤ θ y u x at hang
  have hnear : Real.pi - δ < θ y u v := hpair y hy
  have hne (z : X) (hz : z ∈ V) (c : X) (hc : c ∈ insert u (insert v W)) : c ≠ z := by
    exact Ne.symm (dist_pos.mp (ha.trans_le (hbounds z hz c hc).1))
  have hxyne : x ≠ y := dist_pos.mp (hxy ▸ ht)
  have hfour : θ y u x + θ y x v + θ y v u ≤ 2 * Real.pi :=
    hcomp y (hV hy) u (hanchors hu) x (hV hx) v (hanchors hv)
      (hne y hy u hu) hxyne (hne y hy v hv)
  have hyangle : θ y v x ≤ 2 * δ := by
    rw [hsym y v u] at hfour
    rw [hsym y v x]
    linarith
  let K := 4 * cosh (A + 1) / sinh a
  have hK : 0 < K := div_pos (mul_pos (by norm_num) (cosh_pos _)) (sinh_pos_iff.mpr ha)
  have hKt : K * t ≤ δ ^ 2 := by
    have := (le_div_iff₀ hK).mp hscale
    nlinarith
  have hE : K * t ^ 2 ≤ δ ^ 2 * t := by nlinarith [mul_le_mul_of_nonneg_right hKt ht.le]
  have herror (z z' c : X) (hz : z ∈ V) (hzz' : dist z z' = t)
      (hc : c ∈ insert u (insert v W)) :
      |dist z' c - dist z c + t * cos (θ z c z')| ≤ K * t ^ 2 := by
    have hb := hbounds z hz c hc
    have he := abs_dist_sub_add_cos_comparisonAngleNegCurvature_one_le z z' c ha hb.1 hb.2
      (by rwa [hzz']) (by rwa [hzz']) (by rwa [hzz'])
    simpa only [θ, K, hzz', dist_comm z' c] using he
  have hyx : dist y x = t := by rw [dist_comm, hxy]
  have hforward := herror x y v hx hxy hv
  have hback := herror y x v hy hyx hv
  have hback' : |-(dist y v - dist x v) + t * cos (θ y v x)| ≤ K * t ^ 2 := by
    simpa only [neg_sub] using hback
  obtain ⟨hopp, hxangle⟩ := opposite_change_and_angle hδ.le hδ1 ht hE
    (hθ0 x v y) (hθ0 y v x) hyangle hforward hback'
  refine ⟨y, hy, hxy, hdrop, hdropupper, hopp, ?_, ?_⟩
  · have := dist_triangle y x v
    rw [hyx] at this
    linarith
  · intro c hcW
    have hc : c ∈ insert u (insert v W) := mem_insert_of_mem _ (mem_insert_of_mem _ hcW)
    have hfourx : θ x v c + θ x c y + θ x y v ≤ 2 * Real.pi :=
      hcomp x (hV hx) v (hanchors hv) c (hanchors hc) y (hV hy)
        (hne x hx v hv) (hne x hx c hc) hxyne.symm
    rw [hsym x y v] at hfourx
    have hcrossx : Real.pi / 2 - δ < θ x v c := (hcross x hx c hcW).2
    have hcx : θ x c y ≤ Real.pi / 2 + 5 * δ := by linarith
    have hfoury : θ y u c + θ y c x + θ y x u ≤ 2 * Real.pi :=
      hcomp y (hV hy) u (hanchors hu) c (hanchors hc) x (hV hx)
        (hne y hy u hu) (hne y hy c hc) hxyne
    rw [hsym y x u] at hfoury
    have hcrossy : Real.pi / 2 - δ < θ y u c := (hcross y hy c hcW).1
    have hcy : θ y c x ≤ Real.pi / 2 + 2 * δ := by linarith
    apply cross_change_le hδ.le hδ1 ht.le hE (hθ0 x c y) (hθ0 y c x) hcx hcy
      (herror x y c hx hxy hc)
    simpa only [neg_sub] using herror y x c hy hyx hc

end DifferentialGeometry.Geometry.Comparison.Toponogov

end

section

open Set Metric Real

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X ι : Type*} [MetricSpace X]

theorem PairedAngleComparison.exists_distance_coordinate_move
    (hcurves : ∀ p u : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = p ∧ c 1 = u ∧
        eVariationOn c univ < ENNReal.ofReal (dist p u + η))
    {Ω V : Set X} {a b : ι → X} {x : X} {a₀ A δ t : ℝ}
    (hpacket : PairedAngleComparison δ V a b)
    (hcomp : fourPointComparison 1 Ω) (hV : V ⊆ Ω)
    (hanchors : range a ∪ range b ⊆ Ω)
    (ha₀ : 0 < a₀) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100)
    (ht : 0 < t) (ht1 : t ≤ 1) (hta : t ≤ a₀ / 2)
    (hscale : t ≤ δ ^ 2 / (4 * cosh (A + 1) / sinh a₀))
    (hball : closedBall x t ⊆ V)
    (hbounds : ∀ z ∈ V, ∀ c ∈ range a ∪ range b, dist z c ∈ Icc a₀ A)
    (i : ι) (w : ℝ) :
    ∃ y ∈ V, dist x y = t ∧
      (if w ≤ dist x (a i) then
        (1 - 3 * δ ^ 2) * t ≤ dist x (a i) - dist y (a i) ∧ dist x (a i) - dist y (a i) ≤ t
       else (1 - 3 * δ ^ 2) * t ≤ dist y (a i) - dist x (a i) ∧ dist y (a i) - dist x (a i) ≤ t) ∧
      ∀ j ≠ i, dist (dist y (a j)) (dist x (a j)) ≤ (6 * δ) * t := by
  let W : Set X := {c | ∃ j, j ≠ i ∧ c = a j}
  have hordered (u v : X) (huv : (u = a i ∧ v = b i) ∨ (u = b i ∧ v = a i)) :
      ∃ y ∈ V, dist x y = t ∧
        (1 - δ ^ 2) * t ≤ dist x u - dist y u ∧ dist x u - dist y u ≤ t ∧
        (1 - 3 * δ ^ 2) * t ≤ dist y v - dist x v ∧ dist y v - dist x v ≤ t ∧
        ∀ j ≠ i, dist (dist y (a j)) (dist x (a j)) ≤ (6 * δ) * t := by
    have hsub : insert u (insert v W) ⊆ range a ∪ range b := by
      intro c hc
      rcases mem_insert_iff.mp hc with rfl | hc
      · rcases huv with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨i, rfl⟩
      · rcases mem_insert_iff.mp hc with rfl | hc
        · rcases huv with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inr ⟨i, rfl⟩
          · exact Or.inl ⟨i, rfl⟩
        · obtain ⟨j, _, rfl⟩ := hc
          exact Or.inl ⟨j, rfl⟩
    obtain ⟨y, hy, hxy, hd, hdu, hv, hvu, hrest⟩ := exists_paired_geometric_correction
      hcurves hcomp hV (hsub.trans hanchors) ha₀ hδ hδ1 ht ht1 hta hscale hball
      (fun z hz c hc => hbounds z hz c (hsub hc))
      (fun z hz => by
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hpacket.opposite z hz i
        · exact hpacket.swap.opposite z hz i)
      (fun z hz c hc => by
        obtain ⟨j, hji, rfl⟩ := hc
        have hu : u ∈ ({a i, b i} : Set X) := by rcases huv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
        have hv : v ∈ ({a i, b i} : Set X) := by rcases huv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
        exact ⟨hpacket.cross z hz i j hji.symm u hu (a j) (by simp),
          hpacket.cross z hz i j hji.symm v hv (a j) (by simp)⟩)
    refine ⟨y, hy, hxy, hd, hdu, hv, hvu, ?_⟩
    intro j hji
    simpa only [Real.dist_eq] using hrest (a j) ⟨j, hji, rfl⟩
  by_cases hw : w ≤ dist x (a i)
  · obtain ⟨y, hy, hxy, hd, hdu, _, _, hrest⟩ := hordered (a i) (b i) (Or.inl ⟨rfl, rfl⟩)
    refine ⟨y, hy, hxy, ?_, hrest⟩
    rw [ite_eq_left hw]
    exact ⟨by nlinarith [mul_nonneg (sq_nonneg δ) ht.le], hdu⟩
  · obtain ⟨y, hy, hxy, _, _, hd, hdu, hrest⟩ := hordered (b i) (a i) (Or.inr ⟨rfl, rfl⟩)
    exact ⟨y, hy, hxy, by rw [ite_eq_right hw]; exact ⟨hd, hdu⟩, hrest⟩

end DifferentialGeometry.Geometry.Comparison.Toponogov

end

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X ι : Type*} [MetricSpace X] [Fintype ι] [Nonempty ι]

private theorem delta_le_hundredth {δ : ℝ}
    (hδ : 0 < δ) (hδm : δ ≤ 1 / (100 * Fintype.card ι)) : δ ≤ 1 / 100 := by
  have hm1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hm0 : (0 : ℝ) < Fintype.card ι := by linarith
  have h := (le_div_iff₀ (show 0 < 100 * (Fintype.card ι : ℝ) by positivity)).mp hδm
  nlinarith

theorem PairedAngleComparison.exists_distance_residual_correction
    (hcurves : ∀ p u : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = p ∧ c 1 = u ∧
        eVariationOn c univ < ENNReal.ofReal (dist p u + η))
    {Ω V : Set X} {a b : ι → X} {x : X} {a₀ A δ T : ℝ}
    (hpacket : PairedAngleComparison δ V a b)
    (hcomp : fourPointComparison 1 Ω) (hV : V ⊆ Ω)
    (hanchors : range a ∪ range b ⊆ Ω)
    (ha₀ : 0 < a₀) (hδ : 0 < δ) (hδm : δ ≤ 1 / (100 * Fintype.card ι))
    (hT1 : T ≤ 1) (hTa : T ≤ a₀ / 2)
    (hTK : T ≤ δ ^ 2 / (4 * cosh (A + 1) / sinh a₀))
    (hball : closedBall x T ⊆ V)
    (hbounds : ∀ z ∈ V, ∀ c ∈ range a ∪ range b, dist z c ∈ Icc a₀ A)
    {w : PiLp 1 (fun _ : ι => ℝ)} (he : 0 < dist (distanceCoordinates 1 a x) w)
    (hscale : ∀ i, dist (dist x (a i)) (w i) ≤ T) :
    let μ := 1 - 3 * δ ^ 2 - 6 * (Fintype.card ι - 1 : ℝ) * δ
    ∃ y ∈ V, dist (distanceCoordinates 1 a x) w / Fintype.card ι ≤ dist x y ∧
      dist x y ≤ dist (distanceCoordinates 1 a x) w ∧
      dist (distanceCoordinates 1 a y) w ≤ (1 - μ / Fintype.card ι) * dist (distanceCoordinates 1 a x) w ∧
      μ * dist x y ≤ dist (distanceCoordinates 1 a x) w - dist (distanceCoordinates 1 a y) w := by
  have hδ1 := delta_le_hundredth hδ hδm
  have hconstants := paired_correction_constants Fintype.card_pos hδ hδm
  have hμ : 0 ≤ (1 - 3 * δ ^ 2) - (Fintype.card ι - 1 : ℝ) * (6 * δ) := by
    nlinarith [hconstants.1]
  have h := exists_residual_correction_of_coordinate_moves
    (f := distanceCoordinates 1 a) (w := w) (V := V) (t₀ := T)
    (α := 1 - 3 * δ ^ 2) (β := 6 * δ) hμ he hscale
    (fun i t ht htT => by
      obtain ⟨y, hy, hxy, hdir, hrest⟩ := hpacket.exists_distance_coordinate_move
        hcurves hcomp hV hanchors ha₀ hδ hδ1 ht (htT.trans hT1) (htT.trans hTa)
        (htT.trans hTK) ((closedBall_subset_closedBall htT).trans hball) hbounds i (w i)
      exact ⟨y, hy, hxy, hdir, hrest⟩)
  have hμeq : (1 - 3 * δ ^ 2) - (Fintype.card ι - 1 : ℝ) * (6 * δ) =
      1 - 3 * δ ^ 2 - 6 * (Fintype.card ι - 1 : ℝ) * δ := by ring
  simpa only [hμeq] using h

theorem PairedAngleComparison.exists_preimage_in_complete_buffer
    (hcurves : ∀ p u : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = p ∧ c 1 = u ∧
        eVariationOn c univ < ENNReal.ofReal (dist p u + η))
    {Ω V : Set X} {a b : ι → X} {q : X} {a₀ A δ r : ℝ}
    (hpacket : PairedAngleComparison δ V a b)
    (hcomp : fourPointComparison 1 Ω) (hV : V ⊆ Ω)
    (hanchors : range a ∪ range b ⊆ Ω)
    (ha₀ : 0 < a₀) (hδ : 0 < δ) (hδm : δ ≤ 1 / (100 * Fintype.card ι))
    (hr : 0 < r) (hcomplete : IsComplete (closedBall q r)) (hbuffer : ball q (2 * r) ⊆ V)
    (hbounds : ∀ z ∈ V, ∀ c ∈ range a ∪ range b, dist z c ∈ Icc a₀ A)
    {w : PiLp 1 (fun _ : ι => ℝ)}
    (he1 : dist (distanceCoordinates 1 a q) w ≤ 1)
    (hea : dist (distanceCoordinates 1 a q) w ≤ a₀ / 2)
    (heK : dist (distanceCoordinates 1 a q) w ≤ δ ^ 2 / (4 * cosh (A + 1) / sinh a₀))
    (hebuffer : dist (distanceCoordinates 1 a q) w ≤
      (1 - 3 * δ ^ 2 - 6 * (Fintype.card ι - 1 : ℝ) * δ) * r / 2) :
    ∃ z ∈ closedBall q (r / 2), distanceCoordinates 1 a z = w ∧
      dist q z ≤ dist (distanceCoordinates 1 a q) w /
        (1 - 3 * δ ^ 2 - 6 * (Fintype.card ι - 1 : ℝ) * δ) := by
  let μ := 1 - 3 * δ ^ 2 - 6 * (Fintype.card ι - 1 : ℝ) * δ
  have hconstants := paired_correction_constants Fintype.card_pos hδ hδm
  change 9 / 10 ≤ μ ∧ μ < 1 ∧ 0 ≤ 1 - μ / Fintype.card ι ∧ 1 - μ / Fintype.card ι < 1 at hconstants
  have hμ : 0 < μ := by linarith [hconstants.1]
  change dist (distanceCoordinates 1 a q) w ≤ μ * r / 2 at hebuffer
  have her : dist (distanceCoordinates 1 a q) w ≤ r / 2 := by nlinarith [hconstants.2.1]
  obtain ⟨z, _, hfz, hd⟩ := exists_preimage_of_local_residual_correction
    hμ hconstants.2.2.1 hconstants.2.2.2 hcomplete
    (lipschitzWith_distanceCoordinates_one a).continuous.continuousOn
    (show dist (distanceCoordinates 1 a q) w ≤ μ * r by nlinarith)
    (fun x hx he heq => by
      have hballx : closedBall x (dist (distanceCoordinates 1 a q) w) ⊆ V := by
        intro y hy
        apply hbuffer
        rw [mem_ball]
        have hx' := mem_closedBall.mp hx
        have hy' := mem_closedBall.mp hy
        linarith [dist_triangle y x q]
      obtain ⟨y, _, _, _, hy, hb⟩ := hpacket.exists_distance_residual_correction
        hcurves hcomp hV hanchors ha₀ hδ hδm he1 hea heK hballx hbounds he
        (fun i => (PiLp.dist_apply_le (distanceCoordinates 1 a x) w i).trans heq)
      exact ⟨y, hy, hb⟩)
  refine ⟨z, ?_, hfz, hd⟩
  rw [mem_closedBall, dist_comm]
  apply hd.trans
  exact (div_le_iff₀ hμ).mpr (by nlinarith)

theorem PairedAngleComparison.ball_subset_distanceCoordinates_image
    (hcurves : ∀ p u : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = p ∧ c 1 = u ∧
        eVariationOn c univ < ENNReal.ofReal (dist p u + η))
    {Ω V : Set X} {a b : ι → X} {q : X} {a₀ A δ r : ℝ}
    (hpacket : PairedAngleComparison δ V a b)
    (hcomp : fourPointComparison 1 Ω) (hV : V ⊆ Ω)
    (hanchors : range a ∪ range b ⊆ Ω)
    (ha₀ : 0 < a₀) (hδ : 0 < δ) (hδm : δ ≤ 1 / (100 * Fintype.card ι))
    (hr : 0 < r) (hcomplete : IsComplete (closedBall q r)) (hbuffer : ball q (2 * r) ⊆ V)
    (hbounds : ∀ z ∈ V, ∀ c ∈ range a ∪ range b, dist z c ∈ Icc a₀ A) :
    let μ := 1 - 3 * δ ^ 2 - 6 * (Fintype.card ι - 1 : ℝ) * δ
    let ε := min 1 (min (a₀ / 2) (min (δ ^ 2 / (4 * cosh (A + 1) / sinh a₀)) (μ * r / 2)))
    0 < ε ∧ ball (distanceCoordinates 1 a q) ε ⊆ distanceCoordinates 1 a '' ball q r := by
  let μ := 1 - 3 * δ ^ 2 - 6 * (Fintype.card ι - 1 : ℝ) * δ
  let K := 4 * cosh (A + 1) / sinh a₀
  let ε := min 1 (min (a₀ / 2) (min (δ ^ 2 / K) (μ * r / 2)))
  change 0 < ε ∧ _
  have hconstants := paired_correction_constants Fintype.card_pos hδ hδm
  have hμ : 0 < μ := by dsimp [μ]; linarith [hconstants.1]
  have hK : 0 < K := div_pos (mul_pos (by norm_num) (cosh_pos _)) (sinh_pos_iff.mpr ha₀)
  have hε : 0 < ε := lt_min zero_lt_one
    (lt_min (half_pos ha₀) (lt_min (div_pos (sq_pos_of_pos hδ) hK) (half_pos (mul_pos hμ hr))))
  refine ⟨hε, ?_⟩
  intro w hw
  have he : dist (distanceCoordinates 1 a q) w ≤ ε := by
    simpa only [mem_ball, dist_comm] using hw.le
  have he1 := he.trans (min_le_left _ _)
  have herest := he.trans (min_le_right _ _)
  have hea := herest.trans (min_le_left _ _)
  have heK := herest.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hebuf := herest.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨z, hz, hfz, _⟩ := hpacket.exists_preimage_in_complete_buffer hcurves hcomp hV hanchors
    ha₀ hδ hδm hr hcomplete hbuffer hbounds he1 hea heK hebuf
  refine ⟨z, ?_, hfz⟩
  exact (closedBall_subset_ball (show r / 2 < r by linarith)) hz

end DifferentialGeometry.Geometry.Comparison.Toponogov
