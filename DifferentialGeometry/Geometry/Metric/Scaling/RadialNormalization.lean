module

public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

open Metric Set

namespace DifferentialGeometry.Geometry.Metric

theorem radial_scaled_chart_clauses {X : Type*} [m : MetricSpace X] {Q : X → WithLp 2 (ℝ × ℝ)}
    {p : X} {A : Set X} {Δ τ R : ℝ} (hR : 0 < R) (hQp : Q p = 0)
    (hdist : ∀ x ∈ ball p (200 * (Δ * R)), ∀ y ∈ ball p (200 * (Δ * R)),
      |dist (Q x) (Q y) - dist x y| ≤ τ * (Δ * R))
    (hheight : ∀ x ∈ ball p (200 * (Δ * R)), 0 ≤ (Q x).snd)
    (hcover : ∀ z : WithLp 2 (ℝ × ℝ), |z.fst| ≤ 100 * (Δ * R) →
      z.snd ∈ Icc 0 (100 * (Δ * R)) →
        ∃ x ∈ ball p (200 * (Δ * R)), dist (Q x) z ≤ τ * (Δ * R))
    (hborder : ∀ a ∈ A ∩ ball p (190 * (Δ * R)), (Q a).snd ≤ τ * (Δ * R))
    (hbordercover : ∀ t : ℝ, |t| ≤ 100 * (Δ * R) →
      ∃ a ∈ A ∩ ball p (190 * (Δ * R)),
        dist (Q a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * (Δ * R)) :
    letI := m.rescale R⁻¹ (inv_pos.mpr hR)
    (fun x => R⁻¹ • Q x) p = 0 ∧
      (∀ y ∈ ball p (200 * Δ), ∀ z ∈ ball p (200 * Δ),
        |dist ((fun x => R⁻¹ • Q x) y) ((fun x => R⁻¹ • Q x) z) - dist y z| ≤ τ * Δ) ∧
      (∀ y ∈ ball p (200 * Δ), 0 ≤ ((fun x => R⁻¹ • Q x) y).snd) ∧
      (∀ z : WithLp 2 (ℝ × ℝ), |z.fst| ≤ 100 * Δ → z.snd ∈ Icc 0 (100 * Δ) →
        ∃ y ∈ ball p (200 * Δ), dist ((fun x => R⁻¹ • Q x) y) z ≤ τ * Δ) ∧
      (∀ a ∈ A ∩ ball p (190 * Δ), ((fun x => R⁻¹ • Q x) a).snd ≤ τ * Δ) ∧
      (∀ t : ℝ, |t| ≤ 100 * Δ → ∃ a ∈ A ∩ ball p (190 * Δ),
        dist ((fun x => R⁻¹ • Q x) a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ) := by
  have hRi : 0 < R⁻¹ := inv_pos.mpr hR
  have hball (r : ℝ) (x : X) :
      x ∈ @ball X (m.rescale R⁻¹ hRi).toPseudoMetricSpace p r ↔ x ∈ ball p (r * R) := by
    change R⁻¹ * dist x p < r ↔ dist x p < r * R
    rw [← div_eq_inv_mul, div_lt_iff₀ hR]
  have hsd (a b : WithLp 2 (ℝ × ℝ)) : dist (R⁻¹ • a) (R⁻¹ • b) = R⁻¹ * dist a b := by
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hRi]
  have hsnd (a : WithLp 2 (ℝ × ℝ)) : (R⁻¹ • a).snd = R⁻¹ * a.snd := rfl
  have hfst (a : WithLp 2 (ℝ × ℝ)) : (R⁻¹ • a).fst = R⁻¹ * a.fst := rfl
  have hin (r : ℝ) (x : X) (hx : x ∈ @ball X (m.rescale R⁻¹ hRi).toPseudoMetricSpace p (r * Δ)) :
      x ∈ ball p (r * (Δ * R)) := by
    have h := (hball _ x).mp hx
    rwa [mul_assoc] at h
  have hout (r : ℝ) (x : X) (hx : x ∈ ball p (r * (Δ * R))) :
      x ∈ @ball X (m.rescale R⁻¹ hRi).toPseudoMetricSpace p (r * Δ) := by
    rw [← mul_assoc] at hx
    exact (hball _ x).mpr hx
  let := m.rescale R⁻¹ hRi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change R⁻¹ • Q p = 0
    rw [hQp, smul_zero]
  · intro y hy z hz
    have h := hdist y (hin _ y hy) z (hin _ z hz)
    change |dist (R⁻¹ • Q y) (R⁻¹ • Q z) - R⁻¹ * @dist X m.toDist y z| ≤ τ * Δ
    rw [hsd, ← mul_sub, abs_mul, abs_of_pos hRi]
    calc R⁻¹ * |dist (Q y) (Q z) - @dist X m.toDist y z| ≤ R⁻¹ * (τ * (Δ * R)) :=
        mul_le_mul_of_nonneg_left h hRi.le
      _ = τ * Δ := by field_simp
  · intro y hy
    change 0 ≤ (R⁻¹ • Q y).snd
    rw [hsnd]
    exact mul_nonneg hRi.le (hheight y (hin _ y hy))
  · intro z hz1 hz2
    obtain ⟨y, hy, hyz⟩ := hcover (R • z) (by
        change |R * z.fst| ≤ 100 * (Δ * R)
        rw [abs_mul, abs_of_pos hR]
        nlinarith [abs_nonneg z.fst])
      (by
        change R * z.snd ∈ Icc 0 (100 * (Δ * R))
        exact ⟨mul_nonneg hR.le hz2.1, by nlinarith [hz2.2]⟩)
    refine ⟨y, hout _ y hy, ?_⟩
    change dist (R⁻¹ • Q y) z ≤ τ * Δ
    have hz : z = R⁻¹ • (R • z) := by rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    rw [hz, hsd]
    calc R⁻¹ * dist (Q y) (R • z) ≤ R⁻¹ * (τ * (Δ * R)) :=
        mul_le_mul_of_nonneg_left hyz hRi.le
      _ = τ * Δ := by field_simp
  · intro a ha
    change (R⁻¹ • Q a).snd ≤ τ * Δ
    rw [hsnd]
    have h := hborder a ⟨ha.1, hin _ a ha.2⟩
    calc R⁻¹ * (Q a).snd ≤ R⁻¹ * (τ * (Δ * R)) := mul_le_mul_of_nonneg_left h hRi.le
      _ = τ * Δ := by field_simp
  · intro t ht
    obtain ⟨a, ⟨haA, hab⟩, hat⟩ := hbordercover (R * t) (by
      rw [abs_mul, abs_of_pos hR]
      nlinarith [abs_nonneg t])
    refine ⟨a, ⟨haA, hout _ a hab⟩, ?_⟩
    change dist (R⁻¹ • Q a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ
    have hz : WithLp.toLp 2 (t, (0 : ℝ)) = R⁻¹ • WithLp.toLp 2 (R * t, (0 : ℝ)) := by
      change WithLp.toLp 2 (t, (0 : ℝ)) = WithLp.toLp 2 (R⁻¹ * (R * t), R⁻¹ * (0 : ℝ))
      rw [← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul, mul_zero]
    rw [hz, hsd]
    calc R⁻¹ * dist (Q a) (WithLp.toLp 2 (R * t, (0 : ℝ))) ≤ R⁻¹ * (τ * (Δ * R)) :=
        mul_le_mul_of_nonneg_left hat hRi.le
      _ = τ * Δ := by field_simp

end DifferentialGeometry.Geometry.Metric
