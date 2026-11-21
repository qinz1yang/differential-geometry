module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import DifferentialGeometry.Analysis.SpecialFunctions.Trigonometric.HyperbolicLogShift
public import DifferentialGeometry.Analysis.SpecialFunctions.Trigonometric.LogCosineBound
public import DifferentialGeometry.Geometry.Comparison.EqualSideHalfAngle

@[expose] public section

section
namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem equal_side_excess_le_log_cos_of_angle_lower_bound {κ L c σ : ℝ}
    (hκ : 0 < κ) (hL : 0 < L) (hc : 0 ≤ c) (hcL : c ≤ 2 * L)
    (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hangle : Real.pi - σ ≤ comparisonAngleNegCurvature κ L L c) :
    2 * L - c ≤ -(2 / Real.sqrt κ) * Real.log (Real.cos (σ / 2)) := by
  have hcos : 0 < Real.cos (σ / 2) := by
    have ht : (σ / 2) ^ 2 ≤ 1 := by nlinarith
    linarith [Real.one_sub_sq_div_two_le_cos (x := σ / 2)]
  have hhalf := cos_half_mul_sinh_le_of_comparison_angle_lower_bound hκ hL hc hcL
    hσ (by linarith [Real.two_le_pi]) hangle
  have hshift := Real.add_log_le_of_mul_sinh_le hcos (Real.cos_le_one _) hhalf
  have hsqrt : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  apply (le_of_mul_le_mul_left (a := Real.sqrt κ) · hsqrt)
  have hcancel : Real.sqrt κ * (-(2 / Real.sqrt κ) * Real.log (Real.cos (σ / 2))) =
      -2 * Real.log (Real.cos (σ / 2)) := by field_simp [hsqrt.ne']
  rw [hcancel]
  nlinarith

theorem log_cos_excess_modulus_le {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    -(2 / Real.sqrt σ) * Real.log (Real.cos (σ / 2)) ≤ σ ^ (3 / 2 : ℝ) / 2 := by
  have hsqrt : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ
  have hlog := Real.neg_log_cos_le_sq_of_abs_le_one
    (show |σ / 2| ≤ 1 by rw [abs_of_nonneg (by positivity)]; linarith)
  have hrpow : σ ^ (3 / 2 : ℝ) = σ * Real.sqrt σ := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hσ, Real.rpow_one]
  rw [hrpow]
  apply (le_of_mul_le_mul_left (a := Real.sqrt σ) · hsqrt)
  have hcancel : Real.sqrt σ * (-(2 / Real.sqrt σ) * Real.log (Real.cos (σ / 2))) =
      -2 * Real.log (Real.cos (σ / 2)) := by field_simp [hsqrt.ne']
  rw [hcancel]
  nlinarith [Real.sq_sqrt hσ.le]

theorem equal_side_excess_bound_of_angle_lower_bound {σ L c : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hL : 0 < L) (hc : 0 ≤ c) (hcL : c ≤ 2 * L)
    (hangle : Real.pi - σ ≤ comparisonAngleNegCurvature σ L L c) :
    0 ≤ 2 * L - c ∧
      2 * L - c ≤ -(2 / Real.sqrt σ) * Real.log (Real.cos (σ / 2)) ∧
      -(2 / Real.sqrt σ) * Real.log (Real.cos (σ / 2)) ≤ σ ^ (3 / 2 : ℝ) / 2 :=
  ⟨sub_nonneg.mpr hcL,
    equal_side_excess_le_log_cos_of_angle_lower_bound hσ hL hc hcL hσ.le hσ1 hangle,
    log_cos_excess_modulus_le hσ hσ1⟩

end DifferentialGeometry.Geometry.Comparison.Toponogov
end

open Filter
open scoped Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem opposite_endpoint_excess_bound {X : Type*} [MetricSpace X]
    {p aPlus aMinus : X} {σ L : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hL : 0 < L)
    (hp : dist p aPlus = L) (hm : dist p aMinus = L)
    (hangle : Real.pi - σ ≤ comparisonAngleNegCurvature σ
      (dist p aPlus) (dist p aMinus) (dist aPlus aMinus)) :
    0 ≤ 2 * L - dist aPlus aMinus ∧
      2 * L - dist aPlus aMinus ≤ -(2 / Real.sqrt σ) * Real.log (Real.cos (σ / 2)) ∧
      -(2 / Real.sqrt σ) * Real.log (Real.cos (σ / 2)) ≤ σ ^ (3 / 2 : ℝ) / 2 := by
  rw [hp, hm] at hangle
  apply equal_side_excess_bound_of_angle_lower_bound hσ hσ1 hL dist_nonneg _ hangle
  have ht := dist_triangle aPlus p aMinus
  rw [dist_comm aPlus p, hp, hm] at ht
  linarith

theorem tendsto_opposite_endpoint_excess_zero {A : ℕ → Type*} [∀ i, MetricSpace (A i)]
    {σ L : ℕ → ℝ} {p aPlus aMinus : ∀ i, A i}
    (hσpos : ∀ i, 0 < σ i) (hσ : Tendsto σ atTop (𝓝 0))
    (hL : ∀ i, 0 < L i)
    (hp : ∀ i, dist (p i) (aPlus i) = L i)
    (hm : ∀ i, dist (p i) (aMinus i) = L i)
    (hangle : ∀ᶠ i in atTop, Real.pi - σ i ≤ comparisonAngleNegCurvature (σ i)
      (dist (p i) (aPlus i)) (dist (p i) (aMinus i)) (dist (aPlus i) (aMinus i))) :
    Tendsto (fun i => 2 * L i - dist (aPlus i) (aMinus i)) atTop (𝓝 0) := by
  have hbound := hσ.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hlim : Tendsto (fun i => σ i * Real.sqrt (σ i) / 2) atTop (𝓝 0) := by
    simpa using (hσ.mul hσ.sqrt).div_const 2
  apply squeeze_zero' _ _ hlim
  · exact Eventually.of_forall fun i => by
      have ht := dist_triangle (aPlus i) (p i) (aMinus i)
      rw [dist_comm (aPlus i) (p i), hp, hm] at ht
      linarith
  · filter_upwards [hbound, hangle] with i hi hai
    have hb := opposite_endpoint_excess_bound (hσpos i) hi.le (hL i) (hp i) (hm i) hai
    have hrpow : σ i ^ (3 / 2 : ℝ) = σ i * Real.sqrt (σ i) := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add (hσpos i), Real.rpow_one]
    simpa only [hrpow] using hb.2.1.trans hb.2.2

end DifferentialGeometry.Geometry.Comparison.Toponogov
