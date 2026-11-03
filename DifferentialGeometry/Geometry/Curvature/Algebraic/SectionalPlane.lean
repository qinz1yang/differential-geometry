module

public import Mathlib.Algebra.Module.Basic
public import Mathlib.Tactic

@[expose] public section

namespace DifferentialGeometry.Geometry.Curvature

theorem sq_det_of_antisymm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (N : E → E → E → E → ℝ)
    (hAdd : ∀ (a c : ℝ) (p q Y Z W : E),
      N (a • p + c • q) Y Z W = a * N p Y Z W + c * N q Y Z W)
    (hAdd2 : ∀ (a c : ℝ) (p q X Z W : E),
      N X (a • p + c • q) Z W = a * N X p Z W + c * N X q Z W)
    (hAdd3 : ∀ (a c : ℝ) (p q X Y W : E),
      N X Y (a • p + c • q) W = a * N X Y p W + c * N X Y q W)
    (hAdd4 : ∀ (a c : ℝ) (p q X Y Z : E),
      N X Y Z (a • p + c • q) = a * N X Y Z p + c * N X Y Z q)
    (hAntiFirst : ∀ X Y Z W : E, N Y X Z W = -N X Y Z W)
    (hAntiLast : ∀ X Y Z W : E, N X Y W Z = -N X Y Z W)
    (alpha beta gamma delta : ℝ) (v u : E) :
    N (alpha • v + beta • u) (gamma • v + delta • u)
        (gamma • v + delta • u) (alpha • v + beta • u) =
      (alpha * delta - beta * gamma) ^ 2 * N v u u v := by
  have s1 : ∀ Z W : E,
      N (alpha • v + beta • u) (gamma • v + delta • u) Z W =
        (alpha * delta - beta * gamma) * N v u Z W := by
    intro Z W
    have hvv : N v v Z W = 0 := by
      linarith [hAntiFirst v v Z W]
    have huu : N u u Z W = 0 := by
      linarith [hAntiFirst u u Z W]
    rw [hAdd, hAdd2, hAdd2, hvv, huu, hAntiFirst v u Z W]
    ring
  have s2 : N v u (gamma • v + delta • u) (alpha • v + beta • u) =
      (alpha * delta - beta * gamma) * N v u u v := by
    have hvv : N v u v v = 0 := by
      linarith [hAntiLast v u v v]
    have huu : N v u u u = 0 := by
      linarith [hAntiLast v u u u]
    rw [hAdd3, hAdd4, hAdd4, hvv, huu, hAntiLast v u u v]
    ring
  rw [s1, s2]
  ring

end DifferentialGeometry.Geometry.Curvature
