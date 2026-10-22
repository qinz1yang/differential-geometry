import Mathlib.Analysis.InnerProductSpace.PiL2
import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
import DifferentialGeometry.Geometry.Metric.L2Product

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

section Projection

variable {X : Type*} [MetricSpace X] {A Z : Type*} [MetricSpace A] [MetricSpace Z]
  {p : X} {a : A} {z : Z} {δ D : ℝ}

theorem kl_projection_distortion_SMR (f : KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ)
    (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D) :
    ∃ π : X → A, π p = a ∧ ∀ x ∈ Metric.ball p δ⁻¹, ∀ y ∈ Metric.ball p δ⁻¹,
      -δ ≤ dist x y - dist (π x) (π y) ∧ dist x y - dist (π x) (π y) ≤ δ + D := by
  refine ⟨fun x => (f.toFun x).fst, ?_, fun x hx y hy => ?_⟩
  · change (f.toFun p).fst = a
    rw [f.basepoint]
    rfl
  · have hdist := f.distortion x hx y hy
    rw [abs_le] at hdist
    have hsq := WithLp.prod_dist_sq_eq_add_sq (f.toFun x) (f.toFun y)
    have hzz := hZ (f.toFun x).snd (f.toFun y).snd
    have ha := dist_nonneg (x := (f.toFun x).fst) (y := (f.toFun y).fst)
    have hb := dist_nonneg (x := (f.toFun x).snd) (y := (f.toFun y).snd)
    have hd := dist_nonneg (x := f.toFun x) (y := f.toFun y)
    have hle : dist (f.toFun x).fst (f.toFun y).fst ≤ dist (f.toFun x) (f.toFun y) := by
      nlinarith
    have hge : dist (f.toFun x) (f.toFun y) ≤
        dist (f.toFun x).fst (f.toFun y).fst + dist (f.toFun x).snd (f.toFun y).snd := by
      nlinarith [mul_nonneg ha hb]
    constructor
    · change -δ ≤ dist x y - dist (f.toFun x).fst (f.toFun y).fst
      linarith [hdist.1, hdist.2]
    · change dist x y - dist (f.toFun x).fst (f.toFun y).fst ≤ δ + D
      linarith [hdist.1, hdist.2]

theorem kl_projection_abs_SMR (f : KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ)
    (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D) :
    ∃ π : X → A, π p = a ∧ ∀ x ∈ Metric.ball p δ⁻¹, ∀ y ∈ Metric.ball p δ⁻¹,
      |dist x y - dist (π x) (π y)| ≤ δ + D := by
  obtain ⟨π, hp, h⟩ := kl_projection_distortion_SMR f hZ
  have hD : 0 ≤ D := le_trans dist_nonneg (hZ z z)
  refine ⟨π, hp, fun x hx y hy => ?_⟩
  obtain ⟨h1, h2⟩ := h x hx y hy
  rw [abs_le]
  constructor <;> linarith

theorem kl_distortion_SMR {Y : Type*} [MetricSpace Y] {q : Y} (f : KleinerLottApprox p q δ) :
    ∃ π : X → Y, π p = q ∧ ∀ x ∈ Metric.ball p δ⁻¹, ∀ y ∈ Metric.ball p δ⁻¹,
      |dist x y - dist (π x) (π y)| ≤ δ :=
  ⟨f.toFun, f.basepoint, fun x hx y hy => by
    rw [abs_sub_comm]
    exact f.distortion x hx y hy⟩

end Projection

section Numbers

theorem add_le_hundredth_SMR {δ D : ℝ} (hδ : δ ≤ 1 / 200) (hD : D ≤ 1 / 200) :
    δ + D ≤ 1 / 100 := by
  linarith

theorem six_le_inv_of_add_le_SMR {δ D : ℝ} (hδ : 0 < δ) (hD : 0 ≤ D) (h : δ + D ≤ 1 / 100) :
    (6 : ℝ) ≤ δ⁻¹ := by
  rw [← one_div, le_div_iff₀ hδ]
  linarith

end Numbers

section Shapes

variable {X : Type*} [MetricSpace X] {Z : Type*} [MetricSpace Z] {p : X} {z : Z} {δ D : ℝ}

theorem ball_six_subset_SMR {Y : Type*} [MetricSpace Y] {q : Y} (f : KleinerLottApprox p q δ)
    (hD : 0 ≤ D) (hε : δ + D ≤ 1 / 100) : Metric.ball p 6 ⊆ Metric.ball p δ⁻¹ :=
  Metric.ball_subset_ball (six_le_inv_of_add_le_SMR f.error_pos hD hε)

theorem exists_line_projection_SMR {a : ℝ}
    (f : KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D)
    (hε : δ + D ≤ 1 / 100) :
    ∃ π : X → ℝ, π p = a ∧ ∀ x ∈ Metric.ball p 6, ∀ y ∈ Metric.ball p 6,
      |(dist x y - |π x - π y|)| ≤ δ + D := by
  obtain ⟨π, hp, h⟩ := kl_projection_abs_SMR f hZ
  have hs := ball_six_subset_SMR f (le_trans dist_nonneg (hZ z z)) hε
  exact ⟨π, hp, fun x hx y hy => by
    have := h x (hs hx) y (hs hy)
    rwa [Real.dist_eq] at this⟩

theorem exists_plane_projection_SMR {a : EuclideanSpace ℝ (Fin 2)}
    (f : KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D)
    (hε : δ + D ≤ 1 / 100) :
    ∃ π : X → EuclideanSpace ℝ (Fin 2), π p = a ∧ ∀ x ∈ Metric.ball p 6,
      ∀ y ∈ Metric.ball p 6, |(dist x y - ‖π x - π y‖)| ≤ δ + D := by
  obtain ⟨π, hp, h⟩ := kl_projection_abs_SMR f hZ
  have hs := ball_six_subset_SMR f (le_trans dist_nonneg (hZ z z)) hε
  exact ⟨π, hp, fun x hx y hy => by
    have := h x (hs hx) y (hs hy)
    rwa [dist_eq_norm] at this⟩

theorem exists_halfplane_projection_SMR {a : {v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 1}}
    (f : KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D)
    (hε : δ + D ≤ 1 / 100) :
    ∃ π : X → EuclideanSpace ℝ (Fin 2), (∀ x, 0 ≤ π x 1) ∧ π p = a.1 ∧
      ∀ x ∈ Metric.ball p 6, ∀ y ∈ Metric.ball p 6, |(dist x y - ‖π x - π y‖)| ≤ δ + D := by
  obtain ⟨π, hp, h⟩ := kl_projection_abs_SMR f hZ
  have hs := ball_six_subset_SMR f (le_trans dist_nonneg (hZ z z)) hε
  exact ⟨fun x => (π x).1, fun x => (π x).2, congrArg Subtype.val hp, fun x hx y hy => by
    have := h x (hs hx) y (hs hy)
    rwa [Subtype.dist_eq, dist_eq_norm] at this⟩

theorem dist_le_of_diam_le_SMR (hb : Bornology.IsBounded (Set.univ : Set Z))
    (hdiam : Metric.diam (Set.univ : Set Z) ≤ D) (z₁ z₂ : Z) : dist z₁ z₂ ≤ D :=
  le_trans (Metric.dist_le_diam_of_mem hb (Set.mem_univ _) (Set.mem_univ _)) hdiam

end Shapes

end DifferentialGeometry.MetricGeometry
