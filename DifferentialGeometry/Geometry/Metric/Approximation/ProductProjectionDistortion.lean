module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
public import DifferentialGeometry.Geometry.Metric.L2Product

public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Metric.Approximation

section Projection

variable {X : Type*} [MetricSpace X] {A Z : Type*} [MetricSpace A] [MetricSpace Z]
  {p : X} {a : A} {z : Z} {δ D : ℝ}

theorem kl_projection_abs (f : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ)
    (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D) :
    ∃ π : X → A, π p = a ∧ ∀ x ∈ Metric.ball p δ⁻¹, ∀ y ∈ Metric.ball p δ⁻¹,
      |dist x y - dist (π x) (π y)| ≤ δ + D := by
  obtain ⟨π, hp, h⟩ := KleinerLottApproximation.KleinerLottApprox.projection_distortion f hZ
  have hD : 0 ≤ D := le_trans dist_nonneg (hZ z z)
  refine ⟨π, hp, fun x hx y hy => ?_⟩
  obtain ⟨h1, h2⟩ := h x hx y hy
  rw [abs_le]
  constructor <;> linarith

theorem kl_distortion {Y : Type*} [MetricSpace Y] {q : Y} (f : KleinerLottApproximation.KleinerLottApprox p q δ) :
    ∃ π : X → Y, π p = q ∧ ∀ x ∈ Metric.ball p δ⁻¹, ∀ y ∈ Metric.ball p δ⁻¹,
      |dist x y - dist (π x) (π y)| ≤ δ :=
  ⟨f.toFun, f.basepoint, fun x hx y hy => by
    rw [abs_sub_comm]
    exact f.distortion x hx y hy⟩

end Projection

section Numbers

theorem add_le_hundredth {δ D : ℝ} (hδ : δ ≤ 1 / 200) (hD : D ≤ 1 / 200) :
    δ + D ≤ 1 / 100 := by
  linarith

theorem six_le_inv_of_add_le {δ D : ℝ} (hδ : 0 < δ) (hD : 0 ≤ D) (h : δ + D ≤ 1 / 100) :
    (6 : ℝ) ≤ δ⁻¹ := by
  rw [← one_div, le_div_iff₀ hδ]
  linarith

end Numbers

section Shapes

variable {X : Type*} [MetricSpace X] {Z : Type*} [MetricSpace Z] {p : X} {z : Z} {δ D : ℝ}

theorem ball_six_subset {Y : Type*} [MetricSpace Y] {q : Y} (f : KleinerLottApproximation.KleinerLottApprox p q δ)
    (hD : 0 ≤ D) (hε : δ + D ≤ 1 / 100) : Metric.ball p 6 ⊆ Metric.ball p δ⁻¹ :=
  Metric.ball_subset_ball (six_le_inv_of_add_le f.error_pos hD hε)

theorem exists_line_projection {a : ℝ}
    (f : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D)
    (hε : δ + D ≤ 1 / 100) :
    ∃ π : X → ℝ, π p = a ∧ ∀ x ∈ Metric.ball p 6, ∀ y ∈ Metric.ball p 6,
      |(dist x y - |π x - π y|)| ≤ δ + D := by
  obtain ⟨π, hp, h⟩ := KleinerLottApproximation.KleinerLottApprox.projection_distortion f hZ
  have hs := ball_six_subset f (le_trans dist_nonneg (hZ z z)) hε
  refine ⟨π, hp, fun x hx y hy => ?_⟩
  obtain ⟨h1, h2⟩ := h x (hs hx) y (hs hy)
  have hD : 0 ≤ D := le_trans dist_nonneg (hZ z z)
  rw [Real.dist_eq] at h1 h2
  rw [abs_le]
  constructor <;> linarith

theorem exists_plane_projection {a : EuclideanSpace ℝ (Fin 2)}
    (f : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D)
    (hε : δ + D ≤ 1 / 100) :
    ∃ π : X → EuclideanSpace ℝ (Fin 2), π p = a ∧ ∀ x ∈ Metric.ball p 6,
      ∀ y ∈ Metric.ball p 6, |(dist x y - ‖π x - π y‖)| ≤ δ + D := by
  obtain ⟨π, hp, h⟩ := KleinerLottApproximation.KleinerLottApprox.projection_distortion f hZ
  have hs := ball_six_subset f (le_trans dist_nonneg (hZ z z)) hε
  refine ⟨π, hp, fun x hx y hy => ?_⟩
  obtain ⟨h1, h2⟩ := h x (hs hx) y (hs hy)
  have hD : 0 ≤ D := le_trans dist_nonneg (hZ z z)
  rw [dist_eq_norm] at h1 h2
  rw [abs_le]
  constructor <;> linarith

theorem exists_halfplane_projection {a : {v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 1}}
    (f : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D)
    (hε : δ + D ≤ 1 / 100) :
    ∃ π : X → EuclideanSpace ℝ (Fin 2), (∀ x, 0 ≤ π x 1) ∧ π p = a.1 ∧
      ∀ x ∈ Metric.ball p 6, ∀ y ∈ Metric.ball p 6, |(dist x y - ‖π x - π y‖)| ≤ δ + D := by
  obtain ⟨π, hp, h⟩ := KleinerLottApproximation.KleinerLottApprox.projection_distortion f hZ
  have hs := ball_six_subset f (le_trans dist_nonneg (hZ z z)) hε
  refine ⟨fun x => (π x).1, fun x => (π x).2, congrArg Subtype.val hp, fun x hx y hy => ?_⟩
  obtain ⟨h1, h2⟩ := h x (hs hx) y (hs hy)
  have hD : 0 ≤ D := le_trans dist_nonneg (hZ z z)
  rw [Subtype.dist_eq, dist_eq_norm] at h1 h2
  rw [abs_le]
  constructor <;> linarith

end Shapes

end DifferentialGeometry.Geometry.Metric.Approximation
