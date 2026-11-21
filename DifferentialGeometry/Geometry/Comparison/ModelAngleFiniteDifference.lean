module

public import DifferentialGeometry.Analysis.SpecialFunctions.Trigonometric.CosineInverseEstimate
public import DifferentialGeometry.Analysis.SpecialFunctions.Trigonometric.HyperbolicEstimates
public import DifferentialGeometry.Geometry.Comparison.FourPoint
public import DifferentialGeometry.Geometry.Comparison.ModelAngle

@[expose] public section

set_option autoImplicit false

open Real

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem abs_sub_add_cos_comparisonAngleNegCurvature_one_le
    {a A r t c : ℝ} (ha : 0 < a) (har : a ≤ r) (hrA : r ≤ A)
    (ht : 0 < t) (ht1 : t ≤ 1) (hta : t ≤ a / 2)
    (hlower : |r - t| ≤ c) (hupper : c ≤ r + t) :
    |c - r + t * cos (comparisonAngleNegCurvature 1 r t c)| ≤
      (4 * cosh (A + 1) / sinh a) * t ^ 2 := by
  have hr : 0 < r := ha.trans_le har
  have hA : 0 < A := hr.trans_le hrA
  have hsar : sinh a ≤ sinh r := sinh_le_sinh.mpr har
  have hsa : 0 < sinh a := sinh_pos_iff.mpr ha
  have hsr : 0 < sinh r := sinh_pos_iff.mpr hr
  have hst : 0 < sinh t := sinh_pos_iff.mpr ht
  have hct : |c - r| ≤ t := by
    apply abs_le.mpr
    have := (le_abs_self (r - t)).trans hlower
    constructor <;> linarith
  have hrem := abs_cosh_sub_linear_le (by linarith : 0 ≤ r - t)
    (show r + t ≤ A + 1 by linarith) hct
  have hcr : cosh r ≤ cosh (A + 1) := cosh_le_cosh.mpr
    (by rw [abs_of_pos hr, abs_of_pos (by linarith : 0 < A + 1)]; linarith)
  have hsrl : sinh r ≤ cosh (A + 1) := (sinh_lt_cosh r).le.trans hcr
  let θ := comparisonAngleNegCurvature 1 r t c
  have hcos : cos θ = (cosh r * cosh t - cosh c) / (sinh r * sinh t) := by
    simpa [θ] using cos_comparisonAngleNegCurvature_of_pos (by norm_num : (0 : ℝ) < 1)
      hr ht hlower hupper
  have hlaw : cosh c = cosh r * cosh t - sinh r * sinh t * cos θ := by
    have := (eq_div_iff (mul_pos hsr hst).ne').mp hcos
    nlinarith
  have hterm1 : |cosh r * (cosh t - 1)| ≤ cosh (A + 1) * t ^ 2 := by
    rw [abs_mul, abs_of_pos (cosh_pos r), abs_of_nonneg (sub_nonneg.mpr (one_le_cosh t))]
    exact (mul_le_mul_of_nonneg_left (cosh_sub_one_le_sq ht.le ht1) (cosh_pos r).le).trans
      (mul_le_mul_of_nonneg_right hcr (sq_nonneg t))
  have hterm2 : |sinh r * (sinh t - t) * cos θ| ≤ cosh (A + 1) * t ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hsr]
    have h := mul_le_mul_of_nonneg_left (sinh_sub_self_le_sq ht.le ht1) hsr.le
    calc
      sinh r * |sinh t - t| * |cos θ| ≤ sinh r * |sinh t - t| :=
        mul_le_of_le_one_right (mul_nonneg hsr.le (abs_nonneg _)) (abs_cos_le_one θ)
      _ ≤ sinh r * t ^ 2 := h
      _ ≤ cosh (A + 1) * t ^ 2 := mul_le_mul_of_nonneg_right hsrl (sq_nonneg t)
  have hid : sinh r * (c - r + t * cos θ) =
      -(cosh c - cosh r - (c - r) * sinh r) + cosh r * (cosh t - 1) -
        sinh r * (sinh t - t) * cos θ := by rw [hlaw]; ring
  have hbudget : sinh r * |c - r + t * cos θ| ≤ 3 * cosh (A + 1) * t ^ 2 := by
    rw [← abs_of_pos hsr, ← abs_mul, hid]
    have h := abs_sub (-(cosh c - cosh r - (c - r) * sinh r) + cosh r * (cosh t - 1))
      (sinh r * (sinh t - t) * cos θ)
    have h' := abs_add_le (-(cosh c - cosh r - (c - r) * sinh r)) (cosh r * (cosh t - 1))
    rw [abs_neg] at h'
    linarith
  change |c - r + t * cos θ| ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ hsa]
  have hmono := mul_le_mul_of_nonneg_right hsar (abs_nonneg (c - r + t * cos θ))
  nlinarith [mul_nonneg (cosh_pos (A + 1)).le (sq_nonneg t)]

theorem abs_dist_sub_add_cos_comparisonAngleNegCurvature_one_le
    {X : Type*} [MetricSpace X] (x y z : X) {a A : ℝ}
    (ha : 0 < a) (har : a ≤ dist x z) (hrA : dist x z ≤ A)
    (ht : 0 < dist x y) (ht1 : dist x y ≤ 1) (hta : dist x y ≤ a / 2) :
    |dist y z - dist x z + dist x y *
        cos (comparisonAngleNegCurvature 1 (dist x z) (dist x y) (dist y z))| ≤
      (4 * cosh (A + 1) / sinh a) * (dist x y) ^ 2 := by
  apply abs_sub_add_cos_comparisonAngleNegCurvature_one_le ha har hrA ht ht1 hta
  · apply abs_sub_le_iff.mpr
    constructor
    · linarith [dist_triangle x y z]
    · have := dist_triangle x z y
      rw [dist_comm z y] at this
      linarith
  · have := dist_triangle y x z
    rw [dist_comm y x] at this
    linarith

end DifferentialGeometry.Geometry.Comparison.Toponogov

section

set_option autoImplicit false

open Real Set

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X : Type*} [MetricSpace X]

theorem abs_comparisonAngleNegCurvature_sub_le_of_balanced_coordinates
    {x y z u : X} {a A ε : ℝ} (ha : 0 < a) (hzu : dist z u ∈ Icc a A)
    (hs : 0 < dist z x) (hs1 : dist z x ≤ 1) (hsa : dist z x ≤ a / 2)
    (hbalance : dist z x = dist z y) (hε : 0 ≤ ε)
    (hcoord : |dist x u - dist y u| ≤ ε * dist x y) :
    |comparisonAngleNegCurvature 1 (dist z u) (dist z x) (dist u x) -
      comparisonAngleNegCurvature 1 (dist z u) (dist z y) (dist u y)| ≤
      Real.pi * sqrt (ε + (4 * cosh (A + 1) / sinh a) * dist z x) := by
  let α := comparisonAngleNegCurvature 1 (dist z u) (dist z x) (dist u x)
  let α' := comparisonAngleNegCurvature 1 (dist z u) (dist z y) (dist u y)
  let K := 4 * cosh (A + 1) / sinh a
  have hx := abs_dist_sub_add_cos_comparisonAngleNegCurvature_one_le z x u ha hzu.1 hzu.2 hs hs1 hsa
  have hy := abs_dist_sub_add_cos_comparisonAngleNegCurvature_one_le z y u ha hzu.1 hzu.2
    (by rwa [← hbalance]) (by rwa [← hbalance]) (by rwa [← hbalance])
  have hx' : |dist x u - dist z u + dist z x * cos α| ≤ K * (dist z x) ^ 2 := by
    simpa only [α, K, dist_comm u x] using hx
  have hy' : |dist y u - dist z u + dist z x * cos α'| ≤ K * (dist z x) ^ 2 := by
    simpa only [α', K, dist_comm u y, hbalance] using hy
  have htri : dist x y ≤ 2 * dist z x := by
    have h := dist_triangle x z y
    rw [dist_comm x z, ← hbalance] at h
    linarith
  have he := mul_le_mul_of_nonneg_left htri hε
  have hcos : |cos α - cos α'| ≤ 2 * (ε + K * dist z x) := by
    apply abs_le.mpr
    constructor
    · apply (mul_le_mul_iff_left₀ hs).mp
      nlinarith [(abs_le.mp hx').1, (abs_le.mp hy').2, (abs_le.mp hcoord).2]
    · apply (mul_le_mul_iff_left₀ hs).mp
      nlinarith [(abs_le.mp hx').2, (abs_le.mp hy').1, (abs_le.mp hcoord).1]
  exact abs_sub_le_pi_mul_sqrt_of_abs_cos_sub_le
    (comparisonAngleNegCurvature_mem_Icc _ _ _ _)
    (comparisonAngleNegCurvature_mem_Icc _ _ _ _) hcos

end DifferentialGeometry.Geometry.Comparison.Toponogov
end

section

set_option autoImplicit false

open Set Real

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X : Type*} [MetricSpace X]

theorem abs_comparisonAngleNegCurvature_sum_sub_pi_le
    (x z u : X) {a A : ℝ} (ha : 0 < a)
    (hxu : dist x u ∈ Icc a A) (hzu : dist z u ∈ Icc a A)
    (hs : 0 < dist x z) (hs1 : dist x z ≤ 1) (hsa : dist x z ≤ a / 2) :
    |comparisonAngleNegCurvature 1 (dist z u) (dist z x) (dist u x) +
      comparisonAngleNegCurvature 1 (dist x u) (dist x z) (dist u z) - Real.pi| ≤
      Real.pi * sqrt ((4 * cosh (A + 1) / sinh a) * dist x z) := by
  let θx := comparisonAngleNegCurvature 1 (dist x u) (dist x z) (dist u z)
  let θz := comparisonAngleNegCurvature 1 (dist z u) (dist z x) (dist u x)
  let K := 4 * cosh (A + 1) / sinh a
  have hf := abs_dist_sub_add_cos_comparisonAngleNegCurvature_one_le x z u
    ha hxu.1 hxu.2 hs hs1 hsa
  have hb := abs_dist_sub_add_cos_comparisonAngleNegCurvature_one_le z x u
    ha hzu.1 hzu.2 (by rwa [dist_comm z x]) (by rwa [dist_comm z x]) (by rwa [dist_comm z x])
  rw [dist_comm z u] at hf
  rw [dist_comm x u] at hb
  change |dist u z - dist x u + dist x z * cos θx| ≤ K * (dist x z) ^ 2 at hf
  change |dist u x - dist z u + dist z x * cos θz| ≤ K * (dist z x) ^ 2 at hb
  rw [dist_comm u z] at hf
  rw [dist_comm u x, dist_comm z x] at hb
  have hc : |cos θz + cos θx| ≤ 2 * (K * dist x z) := by
    apply abs_le.mpr
    constructor
    · apply (mul_le_mul_iff_left₀ hs).mp
      nlinarith [(abs_le.mp hf).1, (abs_le.mp hb).1]
    · apply (mul_le_mul_iff_left₀ hs).mp
      nlinarith [(abs_le.mp hf).2, (abs_le.mp hb).2]
  have hx := comparisonAngleNegCurvature_mem_Icc 1 (dist x u) (dist x z) (dist u z)
  have hz := comparisonAngleNegCurvature_mem_Icc 1 (dist z u) (dist z x) (dist u x)
  change θx ∈ Icc 0 Real.pi at hx
  change θz ∈ Icc 0 Real.pi at hz
  have h := abs_sub_le_pi_mul_sqrt_of_abs_cos_sub_le hz
    (show Real.pi - θx ∈ Icc 0 Real.pi by constructor <;> linarith [hx.1, hx.2])
    (by simpa only [cos_pi_sub, sub_neg_eq_add] using hc)
  change |θz + θx - Real.pi| ≤ _
  convert h using 1; congr 1; ring

theorem comparisonAngleNegCurvature_complement_bounds
    {Ω : Set X} (hcomp : fourPointComparison 1 Ω)
    {x z u v : X} (hx : x ∈ Ω) (hz : z ∈ Ω) (hu : u ∈ Ω) (hv : v ∈ Ω)
    {a A δ : ℝ} (ha : 0 < a)
    (hxu : dist x u ∈ Icc a A) (hzu : dist z u ∈ Icc a A)
    (hxv : dist x v ∈ Icc a A) (hzv : dist z v ∈ Icc a A)
    (hs : 0 < dist x z) (hs1 : dist x z ≤ 1) (hsa : dist x z ≤ a / 2)
    (hpairx : Real.pi - δ < comparisonAngleNegCurvature 1 (dist x u) (dist x v) (dist u v))
    (hpairz : Real.pi - δ < comparisonAngleNegCurvature 1 (dist z u) (dist z v) (dist u v)) :
    let ω := Real.pi * sqrt ((4 * cosh (A + 1) / sinh a) * dist x z)
    Real.pi - δ - 2 * ω ≤
      comparisonAngleNegCurvature 1 (dist z u) (dist z x) (dist u x) +
      comparisonAngleNegCurvature 1 (dist z v) (dist z x) (dist v x) ∧
      comparisonAngleNegCurvature 1 (dist z u) (dist z x) (dist u x) +
      comparisonAngleNegCurvature 1 (dist z v) (dist z x) (dist v x) ≤ Real.pi + δ := by
  let θ (p b c : X) := comparisonAngleNegCurvature 1 (dist p b) (dist p c) (dist b c)
  have hsym (p b c : X) : θ p b c = θ p c b := by
    dsimp [θ]
    rw [comparisonAngleNegCurvature_comm, dist_comm b c]
  have hne {p b : X} (h : dist p b ∈ Icc a A) : b ≠ p := (dist_pos.mp (ha.trans_le h.1)).symm
  have hfourx : θ x u z + θ x z v + θ x v u ≤ 2 * Real.pi :=
    hcomp x hx u hu z hz v hv (hne hxu) (dist_pos.mp hs).symm (hne hxv)
  have hfourz : θ z u x + θ z x v + θ z v u ≤ 2 * Real.pi :=
    hcomp z hz u hu x hx v hv (hne hzu) (dist_pos.mp hs) (hne hzv)
  rw [hsym x z v, hsym x v u] at hfourx
  rw [hsym z x v, hsym z v u] at hfourz
  have hru := abs_comparisonAngleNegCurvature_sum_sub_pi_le x z u ha hxu hzu hs hs1 hsa
  have hrv := abs_comparisonAngleNegCurvature_sum_sub_pi_le x z v ha hxv hzv hs hs1 hsa
  change |θ z u x + θ x u z - Real.pi| ≤ _ at hru
  change |θ z v x + θ x v z - Real.pi| ≤ _ at hrv
  change Real.pi - δ < θ x u v at hpairx
  change Real.pi - δ < θ z u v at hpairz
  change Real.pi - δ - 2 * _ ≤ θ z u x + θ z v x ∧ θ z u x + θ z v x ≤ Real.pi + δ
  constructor
  · linarith [(abs_le.mp hru).1, (abs_le.mp hrv).1]
  · linarith

end DifferentialGeometry.Geometry.Comparison.Toponogov
end
