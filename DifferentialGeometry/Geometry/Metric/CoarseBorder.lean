module

public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric

namespace DifferentialGeometry.Geometry.Metric

structure CoarseBorderClauses {M : Type*} (m : MetricSpace M) (p : M) (R τ : ℝ)
    (A : Set M) (Q : M → WithLp 2 (ℝ × ℝ)) : Prop where
  base : Q p = 0
  distortion : ∀ x ∈ @ball M m.toPseudoMetricSpace p (200 * R),
    ∀ y ∈ @ball M m.toPseudoMetricSpace p (200 * R),
    |dist (Q x) (Q y) - @dist M m.toDist x y| ≤ τ * R
  nonneg : ∀ x ∈ @ball M m.toPseudoMetricSpace p (200 * R), 0 ≤ (Q x).snd
  cover : ∀ z : WithLp 2 (ℝ × ℝ), |z.fst| ≤ 100 * R →
    z.snd ∈ Icc 0 (100 * R) →
    ∃ x ∈ @ball M m.toPseudoMetricSpace p (200 * R),
      dist (Q x) z ≤ τ * R
  low : ∀ a ∈ A ∩ @ball M m.toPseudoMetricSpace p (190 * R),
    (Q a).snd ≤ τ * R
  line : ∀ t : ℝ, |t| ≤ 100 * R →
    ∃ a ∈ A ∩ @ball M m.toPseudoMetricSpace p (190 * R),
    dist (Q a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * R

theorem coarse_border_clauses_rescale {M : Type*} (m : MetricSpace M) {p : M}
    {r Δ τ : ℝ} {A : Set M} {Q : M → WithLp 2 (ℝ × ℝ)} (hr : 0 < r)
    (hQ : CoarseBorderClauses m p (Δ * r) τ A Q) :
    CoarseBorderClauses (m.rescale r⁻¹ (inv_pos.mpr hr)) p Δ τ A
      (fun z => r⁻¹ • Q z) := by
  obtain ⟨h0, hdist, hnn, hcov, hlow, hline⟩ := hQ
  have hri : 0 < r⁻¹ := inv_pos.mpr hr
  have hball : ∀ (k : ℝ) (x : M), (r⁻¹ * @dist M m.toDist x p < k ↔
      @dist M m.toDist x p < k * r) := by
    intro k x
    rw [inv_mul_lt_iff₀ hr, mul_comm]
  have hnorm : ‖r⁻¹‖ = r⁻¹ := Real.norm_of_nonneg hri.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0, smul_zero]
  · intro x hx y hy
    have hx' : @dist M m.toDist x p < 200 * (Δ * r) := by
      have := (hball (200 * Δ) x).mp hx
      linarith
    have hy' : @dist M m.toDist y p < 200 * (Δ * r) := by
      have := (hball (200 * Δ) y).mp hy
      linarith
    have h := hdist x hx' y hy'
    change |dist (r⁻¹ • Q x) (r⁻¹ • Q y) - r⁻¹ * @dist M m.toDist x y| ≤ τ * Δ
    rw [dist_smul₀, hnorm, ← mul_sub, abs_mul, abs_of_pos hri]
    calc r⁻¹ * |dist (Q x) (Q y) - @dist M m.toDist x y| ≤ r⁻¹ * (τ * (Δ * r)) :=
          mul_le_mul_of_nonneg_left h hri.le
      _ = τ * Δ := by field_simp
  · intro x hx
    have hx' : @dist M m.toDist x p < 200 * (Δ * r) := by
      have := (hball (200 * Δ) x).mp hx
      linarith
    change 0 ≤ (r⁻¹ • Q x).snd
    rw [WithLp.smul_snd]
    exact mul_nonneg hri.le (hnn x hx')
  · intro z hz1 hz2
    obtain ⟨x, hx, hxz⟩ := hcov (r • z) (by
        rw [WithLp.smul_fst, smul_eq_mul, abs_mul, abs_of_pos hr]
        nlinarith) (by
        rw [WithLp.smul_snd, smul_eq_mul]
        exact ⟨mul_nonneg hr.le hz2.1, by nlinarith [hz2.2]⟩)
    refine ⟨x, ?_, ?_⟩
    · change r⁻¹ * @dist M m.toDist x p < 200 * Δ
      rw [hball]
      have := mem_ball.mp hx
      linarith
    · have he : r⁻¹ • Q x - z = r⁻¹ • (Q x - r • z) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      rw [dist_eq_norm, he, norm_smul, hnorm, ← dist_eq_norm]
      calc r⁻¹ * dist (Q x) (r • z) ≤ r⁻¹ * (τ * (Δ * r)) :=
            mul_le_mul_of_nonneg_left hxz hri.le
        _ = τ * Δ := by field_simp
  · rintro a ⟨haA, ha⟩
    have ha' : @dist M m.toDist a p < 190 * (Δ * r) := by
      have := (hball (190 * Δ) a).mp ha
      linarith
    change (r⁻¹ • Q a).snd ≤ τ * Δ
    rw [WithLp.smul_snd, smul_eq_mul]
    calc r⁻¹ * (Q a).snd ≤ r⁻¹ * (τ * (Δ * r)) :=
          mul_le_mul_of_nonneg_left (hlow a ⟨haA, ha'⟩) hri.le
      _ = τ * Δ := by field_simp
  · intro t ht
    obtain ⟨a, ⟨haA, ha⟩, hat⟩ := hline (r * t) (by rw [abs_mul, abs_of_pos hr]; nlinarith)
    refine ⟨a, ⟨haA, ?_⟩, ?_⟩
    · change r⁻¹ * @dist M m.toDist a p < 190 * Δ
      rw [hball]
      have := mem_ball.mp ha
      linarith
    · have ht' : WithLp.toLp 2 (t, (0 : ℝ)) = r⁻¹ • WithLp.toLp 2 (r * t, (0 : ℝ)) := by
        rw [← WithLp.toLp_smul, Prod.smul_mk, smul_eq_mul, smul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hr.ne', one_mul, mul_zero]
      have he : r⁻¹ • Q a - WithLp.toLp 2 (t, (0 : ℝ)) =
          r⁻¹ • (Q a - WithLp.toLp 2 (r * t, (0 : ℝ))) := by
        rw [smul_sub, ← ht']
      rw [dist_eq_norm, he, norm_smul, hnorm, ← dist_eq_norm]
      calc r⁻¹ * dist (Q a) (WithLp.toLp 2 (r * t, (0 : ℝ))) ≤ r⁻¹ * (τ * (Δ * r)) :=
            mul_le_mul_of_nonneg_left hat hri.le
        _ = τ * Δ := by field_simp

end DifferentialGeometry.Geometry.Metric
