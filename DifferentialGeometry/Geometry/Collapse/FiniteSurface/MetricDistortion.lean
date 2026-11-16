module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import DifferentialGeometry.Geometry.Comparison.Toponogov.ComparisonAngle
public import DifferentialGeometry.Geometry.Comparison.Distortion
public import Mathlib.Algebra.Order.Star.Real
public import DifferentialGeometry.Analysis.InnerProductSpace.OneAddInner

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Comparison.Toponogov

section Metric

variable {Z : Type*} [PseudoMetricSpace Z]

theorem distortion_triangle_bounds {z₀ x x' : Z} {q : Z → ℝ} {δ : ℝ} (hq0 : q z₀ = 0)
    (hqnn : ∀ y ∈ closedBall z₀ 10, 0 ≤ q y)
    (hdist : ∀ y ∈ closedBall z₀ 10, ∀ y' ∈ closedBall z₀ 10,
      |dist (q y) (q y') - dist y y'| ≤ δ)
    (hx' : dist z₀ x' = 19 / 2) (hx₂ : dist z₀ x ≤ 37 / 4) :
    |dist x x' - (19 / 2 - dist z₀ x)| ≤ 3 * δ ∧ 0 ≤ dist z₀ x + dist x x' - 19 / 2 ∧
      dist z₀ x + dist x x' - 19 / 2 ≤ 3 * δ ∧ 6 / 25 < dist x x' := by
  have hz₀ : z₀ ∈ closedBall z₀ 10 := mem_closedBall_self (by norm_num)
  have hxB : x ∈ closedBall z₀ 10 := by
    rw [mem_closedBall, dist_comm]; linarith
  have hx'B : x' ∈ closedBall z₀ 10 := by
    rw [mem_closedBall, dist_comm]; linarith
  have hqx := abs_le.mp (hdist z₀ hz₀ x hxB)
  have hqx' := abs_le.mp (hdist z₀ hz₀ x' hx'B)
  have hqxx' := abs_le.mp (hdist x hxB x' hx'B)
  rw [hq0, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hqnn x hxB)] at hqx
  rw [hq0, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hqnn x' hx'B)] at hqx'
  rw [Real.dist_eq] at hqxx'
  have htri : dist z₀ x' ≤ dist z₀ x + dist x x' := dist_triangle _ _ _
  have hupper : dist x x' ≤ 19 / 2 - dist z₀ x + 3 * δ := by
    have habs : |q x - q x'| ≤ 19 / 2 - dist z₀ x + 2 * δ := by
      rw [abs_le]; constructor <;> linarith
    linarith [hqxx'.2]
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩

theorem one_add_comparisonCosine_lt {a b δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 1000)
    (ha : 1 / 2 ≤ a) (hb : 6 / 25 < b) (hs₀ : 0 ≤ a + b - 19 / 2) (hs₁ : a + b - 19 / 2 ≤ 3 * δ) :
    1 + (a ^ 2 + b ^ 2 - (19 / 2) ^ 2) / (2 * a * b) < 300 * δ := by
  have hab : 0 < 2 * a * b := by positivity
  have hnum : 1 + (a ^ 2 + b ^ 2 - (19 / 2) ^ 2) / (2 * a * b) =
      ((a + b - 19 / 2) * (a + b + 19 / 2)) / (2 * a * b) := by
    field_simp
    ring
  rw [hnum, div_lt_iff₀ hab]
  have hsum : a + b + 19 / 2 ≤ 19 + 3 * δ := by linarith
  have hprod : (a + b - 19 / 2) * (a + b + 19 / 2) ≤ 3 * δ * (19 + 3 * δ) :=
    mul_le_mul hs₁ hsum (by linarith) (by linarith)
  have hab' : 6 / 25 ≤ 2 * a * b := by nlinarith
  nlinarith

theorem one_add_cos_metricComparisonAngle_lt {z₀ x x' : Z} {q : Z → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1 / 1000) (hq0 : q z₀ = 0) (hqnn : ∀ y ∈ closedBall z₀ 10, 0 ≤ q y)
    (hdist : ∀ y ∈ closedBall z₀ 10, ∀ y' ∈ closedBall z₀ 10,
      |dist (q y) (q y') - dist y y'| ≤ δ)
    (hx' : dist z₀ x' = 19 / 2) (hx₁ : 1 / 2 ≤ dist z₀ x) (hx₂ : dist z₀ x ≤ 37 / 4) :
    1 + Real.cos (metricComparisonAngle z₀ x x') < 300 * δ := by
  obtain ⟨-, hs₀, hs₁, hb⟩ := distortion_triangle_bounds hq0 hqnn hdist hx' hx₂
  have ha : 0 < dist x z₀ := by rw [dist_comm]; linarith
  have hb' : 0 < dist x x' := by linarith
  have hlow : |dist x z₀ - dist x x'| ≤ dist z₀ x' := by
    rw [abs_le]; constructor
    · linarith [dist_triangle x z₀ x', dist_comm z₀ x]
    · linarith [dist_triangle z₀ x' x, dist_comm x' x, dist_comm z₀ x]
  have hup : dist z₀ x' ≤ dist x z₀ + dist x x' := by
    linarith [dist_triangle z₀ x x', dist_comm z₀ x]
  rw [metricComparisonAngle, cos_comparisonAngle ha hb' hlow hup, hx', dist_comm x z₀]
  exact one_add_comparisonCosine_lt hδ hδ' hx₁ hb (by linarith) (by linarith)

end Metric

section Directions

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem inner_neg_lt_of_one_add_inner_lt {v v' w : V} {c : ℝ} (hc : c ≤ 1 / 32) (hv : ‖v‖ = 1)
    (hv' : ‖v'‖ = 1) (hw : ‖w‖ = 1) (h : 1 + inner ℝ v w < c) (h' : 1 + inner ℝ v' w < c) :
    inner ℝ (-v) v' < -(7 / 8) := by
  have hlt := DifferentialGeometry.Analysis.norm_sub_lt_of_one_add_inner_lt hv hv' hw h h'
  have hc0 : 0 ≤ 2 * c := by
    have := DifferentialGeometry.Analysis.norm_add_sq_lt_of_one_add_inner_lt hv hw h
    nlinarith [sq_nonneg ‖v + w‖]
  have hsq : ‖v - v'‖ ^ 2 < 8 * c := by
    have h0 : 0 ≤ ‖v - v'‖ := norm_nonneg _
    have hs := Real.sq_sqrt hc0
    nlinarith
  rw [norm_sub_sq_real, hv, hv'] at hsq
  rw [inner_neg_left]
  linarith

end Directions

end DifferentialGeometry.Geometry.Collapse
