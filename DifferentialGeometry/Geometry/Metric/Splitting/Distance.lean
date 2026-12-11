module

public import DifferentialGeometry.Geometry.Metric.L2Product

public section

noncomputable section

open Metric Set WithLp
open scoped Topology

namespace DifferentialGeometry.Geometry.Metric.Splitting

theorem dist_splitting_shift {N : Type*} [MetricSpace N] {W : Type*} [MetricSpace W]
    (Φ : N ≃ᵢ WithLp 2 (ℝ × W)) (x : N) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    dist x (Φ.symm (toLp 2 ((Φ x).fst + ℓ, (Φ x).snd))) = ℓ := by
  rw [← Φ.dist_eq, Φ.apply_symm_apply]
  have h := WithLp.prod_dist_sq_eq_add_sq (Φ x) (toLp 2 ((Φ x).fst + ℓ, (Φ x).snd))
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, dist_self, Real.dist_eq] at h
  have h2 : |(Φ x).fst - ((Φ x).fst + ℓ)| = ℓ := by
    rw [show (Φ x).fst - ((Φ x).fst + ℓ) = -ℓ by ring, abs_neg, abs_of_nonneg hℓ]
  rw [h2] at h
  have := dist_nonneg (x := Φ x) (y := toLp 2 ((Φ x).fst + ℓ, (Φ x).snd))
  nlinarith

end DifferentialGeometry.Geometry.Metric.Splitting
