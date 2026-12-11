module

public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

universe u v
variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

structure KleinerLottApprox (p : X) (q : Y) (δ : ℝ) where
  error_pos : 0 < δ
  error_lt_one : δ < 1
  toFun : X → Y
  basepoint : toFun p = q
  distortion : ∀ x ∈ Metric.ball p δ⁻¹, ∀ x' ∈ Metric.ball p δ⁻¹,
    |dist (toFun x) (toFun x') - dist x x'| ≤ δ
  coverage : ∀ y : Y, dist y q < δ⁻¹ - δ →
    Metric.infDist y (toFun '' Metric.ball p δ⁻¹) ≤ δ

namespace KleinerLottApprox

variable {p : X} {q : Y} {δ : ℝ}

theorem image_nonempty (f : KleinerLottApprox p q δ) :
    (f.toFun '' Metric.ball p δ⁻¹).Nonempty := by
  exact ⟨q, ⟨p, Metric.mem_ball_self (inv_pos.mpr f.error_pos), f.basepoint⟩⟩

theorem radial_error (f : KleinerLottApprox p q δ)
    (x : X) (hx : x ∈ Metric.ball p δ⁻¹) :
    |dist (f.toFun x) q - dist x p| ≤ δ := by
  simpa only [f.basepoint] using
    f.distortion x hx p (Metric.mem_ball_self (inv_pos.mpr f.error_pos))

theorem coverage_witness (f : KleinerLottApprox p q δ)
    (y : Y) (hy : dist y q < δ⁻¹ - δ) :
    ∃ x ∈ Metric.ball p δ⁻¹, dist y (f.toFun x) < 2 * δ := by
  have h : Metric.infDist y (f.toFun '' Metric.ball p δ⁻¹) < 2 * δ := by
    linarith [f.coverage y hy, f.error_pos]
  obtain ⟨z, ⟨x, hx, rfl⟩, hz⟩ := (Metric.infDist_lt_iff f.image_nonempty).mp h
  exact ⟨x, hx, hz⟩

end KleinerLottApprox

end DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
