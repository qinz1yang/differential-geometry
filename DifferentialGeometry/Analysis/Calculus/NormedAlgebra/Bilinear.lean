module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Calculus.NormedAlgebra

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]


theorem map_sub_map_sub_eq_add
    {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (B : X → Y → Z)
    (hleft : ∀ x1 x2 y, B (x1 - x2) y = B x1 y - B x2 y)
    (hright : ∀ x y1 y2, B x (y1 - y2) = B x y1 - B x y2)
    (x1 x2 : X) (y1 y2 : Y) :
    B x1 y1 - B x2 y2 = B (x1 - x2) y1 + B x2 (y1 - y2) := by
  rw [hleft, hright]
  abel

theorem norm_bilinear_sub_le
    (B : X →L[ℝ] Y →L[ℝ] Z) (C : ℝ)
    (hB : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖) (x1 x2 : X) (y1 y2 : Y) :
    ‖B x1 y1 - B x2 y2‖ ≤
      C * (‖x1 - x2‖ * ‖y1‖ + ‖x2‖ * ‖y1 - y2‖) := by
  have hdecomp : B x1 y1 - B x2 y2 = B (x1 - x2) y1 + B x2 (y1 - y2) := by
    simp only [map_sub, sub_apply]
    abel
  rw [hdecomp]
  calc
    ‖B (x1 - x2) y1 + B x2 (y1 - y2)‖ ≤
        ‖B (x1 - x2) y1‖ + ‖B x2 (y1 - y2)‖ := norm_add_le _ _
    _ ≤ C * ‖x1 - x2‖ * ‖y1‖ + C * ‖x2‖ * ‖y1 - y2‖ :=
      add_le_add (hB _ _) (hB _ _)
    _ = C * (‖x1 - x2‖ * ‖y1‖ + ‖x2‖ * ‖y1 - y2‖) := by ring

theorem norm_bilinear_sub_le_two
    (B : X →L[ℝ] Y →L[ℝ] Z) (C Xd YT XU Yd : ℝ) (hC : 0 ≤ C)
    (hB : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖) (x1 x2 : X) (y1 y2 : Y)
    (hXd : ‖x1 - x2‖ ≤ Xd) (hYT : ‖y1‖ ≤ YT) (hXU : ‖x2‖ ≤ XU)
    (hYd : ‖y1 - y2‖ ≤ Yd) :
    ‖B x1 y1 - B x2 y2‖ ≤ 2 * (C * Xd * YT + C * XU * Yd) := by
  have hXd0 : 0 ≤ Xd := (norm_nonneg _).trans hXd
  have hXU0 : 0 ≤ XU := (norm_nonneg _).trans hXU
  have hYT0 : 0 ≤ YT := (norm_nonneg _).trans hYT
  have hYd0 : 0 ≤ Yd := (norm_nonneg _).trans hYd
  have hterm1 : 0 ≤ C * Xd * YT := mul_nonneg (mul_nonneg hC hXd0) hYT0
  have hterm2 : 0 ≤ C * XU * Yd := mul_nonneg (mul_nonneg hC hXU0) hYd0
  have hfirst : C * (‖x1 - x2‖ * ‖y1‖) ≤ C * (Xd * YT) := by
    gcongr
  have hsecond : C * (‖x2‖ * ‖y1 - y2‖) ≤ C * (XU * Yd) := by
    gcongr
  calc
    ‖B x1 y1 - B x2 y2‖ ≤
        C * (‖x1 - x2‖ * ‖y1‖ + ‖x2‖ * ‖y1 - y2‖) :=
      norm_bilinear_sub_le B C hB x1 x2 y1 y2
    _ = C * (‖x1 - x2‖ * ‖y1‖) + C * (‖x2‖ * ‖y1 - y2‖) := by ring
    _ ≤ C * (Xd * YT) + C * (XU * Yd) := add_le_add hfirst hsecond
    _ ≤ 2 * (C * Xd * YT + C * XU * Yd) := by
      nlinarith

theorem seminorm_bilinear_sub_le_two
    {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (B : X → Y → Z) (PX : X → ℝ) (PY : Y → ℝ) (PZ : Z → ℝ)
    (C Xd YT XU Yd : ℝ)
    (hPX0 : ∀ x, 0 ≤ PX x) (hPY0 : ∀ y, 0 ≤ PY y)
    (hadd : ∀ z w, PZ (z + w) ≤ 2 * (PZ z + PZ w))
    (hC : 0 ≤ C) (hB : ∀ x y, PZ (B x y) ≤ C * PX x * PY y)
    (x1 x2 : X) (y1 y2 : Y)
    (hdec : B x1 y1 - B x2 y2 = B (x1 - x2) y1 + B x2 (y1 - y2))
    (hXd : PX (x1 - x2) ≤ Xd) (hYT : PY y1 ≤ YT) (hXU : PX x2 ≤ XU)
    (hYd : PY (y1 - y2) ≤ Yd) :
    PZ (B x1 y1 - B x2 y2) ≤ 2 * (C * Xd * YT + C * XU * Yd) := by
  have hXd0 : 0 ≤ Xd := (hPX0 _).trans hXd
  have hXU0 : 0 ≤ XU := (hPX0 _).trans hXU
  have hYT0 : 0 ≤ YT := (hPY0 _).trans hYT
  have hYd0 : 0 ≤ Yd := (hPY0 _).trans hYd
  have hterm1 : 0 ≤ C * Xd * YT := mul_nonneg (mul_nonneg hC hXd0) hYT0
  have hterm2 : 0 ≤ C * XU * Yd := mul_nonneg (mul_nonneg hC hXU0) hYd0
  have hfirst : C * PX (x1 - x2) * PY y1 ≤ C * Xd * YT := by
    calc
      C * PX (x1 - x2) * PY y1 ≤ C * Xd * PY y1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXd hC) (hPY0 _)
      _ ≤ C * Xd * YT :=
        mul_le_mul_of_nonneg_left hYT (mul_nonneg hC hXd0)
  have hsecond : C * PX x2 * PY (y1 - y2) ≤ C * XU * Yd := by
    calc
      C * PX x2 * PY (y1 - y2) ≤ C * XU * PY (y1 - y2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXU hC) (hPY0 _)
      _ ≤ C * XU * Yd :=
        mul_le_mul_of_nonneg_left hYd (mul_nonneg hC hXU0)
  rw [hdec]
  have hsum : PZ (B (x1 - x2) y1) + PZ (B x2 (y1 - y2)) ≤
      C * PX (x1 - x2) * PY y1 + C * PX x2 * PY (y1 - y2) :=
    add_le_add (hB _ _) (hB _ _)
  calc
    PZ (B (x1 - x2) y1 + B x2 (y1 - y2)) ≤
        2 * (PZ (B (x1 - x2) y1) + PZ (B x2 (y1 - y2))) := hadd _ _
    _ ≤ 2 * (C * PX (x1 - x2) * PY y1 + C * PX x2 * PY (y1 - y2)) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ 2 * (C * Xd * YT + C * XU * Yd) := by
      nlinarith

end DifferentialGeometry.Analysis.Calculus.NormedAlgebra
