module

public import DifferentialGeometry.Geometry.Thurston.Models

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

def planeDot (v w : ModelCoordinates) : ℝ := v 0 * w 0 + v 1 * w 1

def planeCross (v w : ModelCoordinates) : ℝ := v 0 * w 1 - v 1 * w 0

theorem planeDot_self_nonneg (v : ModelCoordinates) : 0 ≤ planeDot v v :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem planeDot_sq_add_planeCross_sq (p v : ModelCoordinates) :
    planeDot p v ^ 2 + planeCross p v ^ 2 = planeDot p p * planeDot v v := by
  unfold planeDot planeCross; ring

structure RadialProfile where
  base : ℝ → ℝ
  radial : ℝ → ℝ
  twist : ℝ → ℝ
  contDiffOn_base : ContDiffOn ℝ ∞ base (Set.Ioi (-1))
  contDiffOn_radial : ContDiffOn ℝ ∞ radial (Set.Ioi (-1))
  contDiffOn_twist : ContDiffOn ℝ ∞ twist (Set.Ioi (-1))
  base_pos : ∀ s, 0 ≤ s → 0 < base s
  base_add_radial_pos : ∀ s, 0 ≤ s → 0 < base s + radial s * s

namespace RadialProfile

variable (P : RadialProfile)

def fibre (p v : ModelCoordinates) : ℝ := v 2 + P.twist (planeDot p p) * planeCross p v

def inner (p v w : ModelCoordinates) : ℝ :=
  P.base (planeDot p p) * planeDot v w +
    P.radial (planeDot p p) * (planeDot p v * planeDot p w) + P.fibre p v * P.fibre p w

theorem inner_pos (p v : ModelCoordinates) (hv : v ≠ 0) : 0 < P.inner p v v := by
  have hs := planeDot_self_nonneg p
  have hb := P.base_pos _ hs
  have hbr := P.base_add_radial_pos _ hs
  have hL := planeDot_sq_add_planeCross_sq p v
  have hf := sq_nonneg (P.fibre p v)
  have hc := sq_nonneg (planeCross p v)
  unfold inner
  rcases (planeDot_self_nonneg v).lt_or_eq with hvv | hvv
  · rcases le_or_gt 0 (P.radial (planeDot p p)) with hr | hr
    · have := mul_nonneg hr (sq_nonneg (planeDot p v))
      nlinarith [mul_pos hb hvv]
    · have h1 : P.radial (planeDot p p) * planeDot p v ^ 2 ≥
          P.radial (planeDot p p) * (planeDot p p * planeDot v v) := by
        rw [← hL]; nlinarith
      nlinarith [mul_pos hbr hvv]
  · have h0 : v 0 = 0 := by unfold planeDot at hvv; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h1 : v 1 = 0 := by unfold planeDot at hvv; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h2 : v 2 ≠ 0 := by
      intro h2
      apply hv
      ext i
      fin_cases i <;> simp [h0, h1, h2]
    simp only [fibre, planeDot, planeCross, h0, h1]
    have := pow_pos (abs_pos.mpr h2) 2
    rw [sq_abs] at this
    nlinarith

end RadialProfile

end DifferentialGeometry.Geometry
