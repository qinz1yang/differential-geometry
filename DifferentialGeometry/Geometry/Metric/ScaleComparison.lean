module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Metric Set

namespace DifferentialGeometry.Geometry.Metric

theorem scale_ratio_mem_Icc_of_lipschitz
    {X : Type*} [PseudoMetricSpace X] {ρ : X → ℝ} {Λ : NNReal}
    (hρ : LipschitzWith Λ ρ) (hpos : ∀ x, 0 < ρ x)
    {R C : ℝ} (hbudget : (Λ : ℝ) * max R C ≤ 1 / 4)
    {c p : X} {S : Set X}
    (hS : S ⊆ closedBall c (C * ρ c))
    (hmeet : (S ∩ ball p (R * ρ p)).Nonempty) :
    ρ c / ρ p ∈ Icc (1 / 2 : ℝ) 2 := by
  obtain ⟨y, hyS, hyD⟩ := hmeet
  have hyc : dist y c ≤ C * ρ c := mem_closedBall.mp (hS hyS)
  have hyp : dist y p < R * ρ p := mem_ball.mp hyD
  have hd : dist c p ≤ R * ρ p + C * ρ c := by
    have := dist_triangle c y p
    rw [dist_comm c y] at this
    linarith
  have hL : |ρ c - ρ p| ≤ (Λ : ℝ) * dist c p := by
    have := hρ.dist_le_mul c p
    rwa [Real.dist_eq] at this
  have hΛ0 : (0 : ℝ) ≤ Λ := NNReal.coe_nonneg Λ
  have hΛR : (Λ : ℝ) * R ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (le_max_left R C) hΛ0).trans hbudget
  have hΛC : (Λ : ℝ) * C ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (le_max_right R C) hΛ0).trans hbudget
  have hpc := hpos c
  have hpp := hpos p
  have hb : (Λ : ℝ) * dist c p ≤ (Λ * R) * ρ p + (Λ * C) * ρ c := by
    have := mul_le_mul_of_nonneg_left hd hΛ0
    linarith
  have h1 : (Λ * R) * ρ p ≤ 1 / 4 * ρ p := mul_le_mul_of_nonneg_right hΛR hpp.le
  have h2 : (Λ * C) * ρ c ≤ 1 / 4 * ρ c := mul_le_mul_of_nonneg_right hΛC hpc.le
  have habs := abs_le.mp (hL.trans hb)
  constructor
  · rw [le_div_iff₀ hpp]
    linarith [habs.1]
  · rw [div_le_iff₀ hpp]
    linarith [habs.2]

theorem dist_le_ten_mul_of_lipschitz_scale_of_ball_inter
    {X : Type*} [MetricSpace X] {ρ : X → ℝ} {Λ T r : ℝ} {c p : X}
    (hρ : ∀ x, 0 < ρ x) (hlip : LipschitzWith (Real.toNNReal Λ) ρ)
    (hΛ : Λ ≤ 1 / 20) (hT : 20 ≤ T) (hr : T * ρ c ≤ r)
    (hmeet : (ball c r ∩ ball p (10 * ρ p)).Nonempty) :
    dist c p ≤ 10 * r := by
  obtain ⟨x, hxc, hxp⟩ := hmeet
  have hTpos : 0 < T := by linarith
  have hrpos : 0 < r := lt_of_lt_of_le (mul_pos hTpos (hρ c)) hr
  have hρc20 : ρ c ≤ r / 20 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 20)]
    nlinarith [mul_le_mul_of_nonneg_right hT (hρ c).le, hr]
  have hxcr : dist x c < r := mem_ball.mp hxc
  have hxpr : dist x p < 10 * ρ p := mem_ball.mp hxp
  have hdist : dist c p < r + 10 * ρ p := by
    have h := dist_triangle c x p
    rw [dist_comm c x] at h
    linarith
  have hlip' : |ρ p - ρ c| ≤ (Real.toNNReal Λ : ℝ) * dist c p := by
    have h := hlip.dist_le_mul p c
    rwa [Real.dist_eq, dist_comm p c] at h
  have hΛ0 : (0 : ℝ) ≤ (Real.toNNReal Λ : ℝ) := NNReal.coe_nonneg _
  have hΛ20 : (Real.toNNReal Λ : ℝ) ≤ 1 / 20 := by
    have hnn : Real.toNNReal Λ ≤ Real.toNNReal (1 / 20) := Real.toNNReal_le_toNNReal hΛ
    have h' : (Real.toNNReal Λ : ℝ) ≤ (Real.toNNReal (1 / 20) : ℝ) := by exact_mod_cast hnn
    rw [Real.coe_toNNReal (1 / 20) (by norm_num)] at h'
    exact h'
  have hρp_le : ρ p ≤ ρ c + (Real.toNNReal Λ : ℝ) * dist c p := by
    have h := (abs_le.mp hlip').2
    linarith
  have hmul : (Real.toNNReal Λ : ℝ) * dist c p ≤ 1 / 20 * (r + 10 * ρ p) :=
    mul_le_mul hΛ20 hdist.le (by positivity) (by norm_num)
  have hρp5 : ρ p ≤ r / 5 := by
    nlinarith [hρc20, hρp_le, hmul]
  nlinarith [hdist, hρp5, hrpos.le]

theorem ratio_mem_Ioo_of_lipschitz {Y : Type*} [PseudoMetricSpace Y] {ρ : Y → ℝ} {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hρL : LipschitzWith (Real.toNNReal Λ) ρ) {j p : Y} (hp : 0 < ρ p) {c : ℝ}
    (hd : dist j p ≤ c * ρ p) (hc : Λ * c < 1 / 100) :
    ρ j / ρ p ∈ Ioo (99 / 100 : ℝ) (101 / 100) := by
  have hl := hρL.dist_le_mul j p
  rw [Real.coe_toNNReal _ hΛ, Real.dist_eq] at hl
  have h1 : |ρ j - ρ p| ≤ Λ * c * ρ p := by
    calc |ρ j - ρ p| ≤ Λ * dist j p := hl
      _ ≤ Λ * (c * ρ p) := mul_le_mul_of_nonneg_left hd hΛ
      _ = Λ * c * ρ p := by ring
  have h2 : Λ * c * ρ p < 1 / 100 * ρ p := mul_lt_mul_of_pos_right hc hp
  obtain ⟨h3, h4⟩ := abs_le.mp h1
  constructor
  · rw [lt_div_iff₀ hp]
    linarith
  · rw [div_lt_iff₀ hp]
    linarith

end DifferentialGeometry.Geometry.Metric
