module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Metric

namespace DifferentialGeometry.Geometry.Metric

theorem ratio_bounds_of_lipschitz_of_dist_le
    {X : Type*} [PseudoMetricSpace X] {ρ : X → ℝ} {Λ : NNReal} {D : ℝ}
    (hρ : ∀ x, 0 < ρ x) (hlip : LipschitzWith Λ ρ) (hD : 0 ≤ D)
    (hΛD : (Λ : ℝ) * D ≤ 1 / 4) {c x : X}
    (hx : dist x c ≤ D * ρ c) :
    3 / 4 * ρ c ≤ ρ x ∧ ρ x ≤ 5 / 4 * ρ c := by
  have hc : 0 < ρ c := hρ c
  have hΛ : 0 ≤ (Λ : ℝ) := NNReal.coe_nonneg Λ
  have hd0 : 0 ≤ dist x c := dist_nonneg
  have hD0 : 0 ≤ D * ρ c := mul_nonneg hD hc.le
  have hdist : (Λ : ℝ) * dist x c ≤ 1 / 4 * ρ c := by
    calc
      (Λ : ℝ) * dist x c ≤ (Λ : ℝ) * (D * ρ c) :=
        mul_le_mul_of_nonneg_left hx hΛ
      _ = ((Λ : ℝ) * D) * ρ c := by ring
      _ ≤ (1 / 4) * ρ c := mul_le_mul_of_nonneg_right hΛD hc.le
  have hlip' : |ρ x - ρ c| ≤ (Λ : ℝ) * dist x c := by
    have h := hlip.dist_le_mul x c
    rwa [Real.dist_eq] at h
  have h := abs_le.mp (hlip'.trans hdist)
  constructor <;> linarith

theorem scale_ratio_of_dist_le_max
    {X : Type*} [PseudoMetricSpace X] {s : X → ℝ} {Λ L : ℝ}
    (hs : ∀ x, 0 < s x) (hlip : ∀ x y, |s x - s y| ≤ Λ * dist x y)
    (hL : 0 ≤ L) (hΛL : L * Λ ≤ 1 / 5) {x y : X}
    (hd : dist x y ≤ L * max (s x) (s y)) :
    3 / 5 * s x ≤ s y ∧ s y ≤ 5 / 3 * s x := by
  rcases eq_or_ne (dist x y) 0 with hdzero | hdpos
  · have heq : s x = s y := by
      have h : |s x - s y| ≤ 0 := by simpa [hdzero] using hlip x y
      have hz : s x - s y = 0 := abs_nonpos_iff.mp h
      linarith
    rw [heq]
    constructor <;> linarith [hs y]
  · have hdnonneg : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hdpos)
    have hprod_nonneg : 0 ≤ Λ * dist x y :=
      (abs_nonneg (s x - s y)).trans (hlip x y)
    have hΛ : 0 ≤ Λ := nonneg_of_mul_nonneg_left hprod_nonneg hdnonneg
    have hmax : 0 < max (s x) (s y) := lt_max_of_lt_left (hs x)
    have hLmax : 0 ≤ L * max (s x) (s y) := mul_nonneg hL hmax.le
    have hdist : Λ * dist x y ≤ 1 / 5 * max (s x) (s y) := by
      calc
        Λ * dist x y ≤ Λ * (L * max (s x) (s y)) :=
          mul_le_mul_of_nonneg_left hd hΛ
        _ = (L * Λ) * max (s x) (s y) := by ring
        _ ≤ (1 / 5) * max (s x) (s y) :=
          mul_le_mul_of_nonneg_right hΛL hmax.le
    have h := abs_le.mp ((hlip x y).trans hdist)
    rcases le_total (s x) (s y) with hle | hle
    · rw [max_eq_right hle] at h
      constructor <;> linarith
    · rw [max_eq_left hle] at h
      constructor <;> linarith

end DifferentialGeometry.Geometry.Metric
