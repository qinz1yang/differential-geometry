module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace DifferentialGeometry.Analysis.InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [_root_.InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [_root_.InnerProductSpace ℝ F]

theorem sqrt_div_mul_sqrt_rev {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / b) * Real.sqrt (b / a) = 1 := by
  have h1 : 0 ≤ a / b := div_nonneg (le_of_lt ha) (le_of_lt hb)
  rw [← Real.sqrt_mul h1]
  have hprod : (a / b) * (b / a) = 1 := by field_simp [ne_of_gt ha, ne_of_gt hb]
  rw [hprod, Real.sqrt_one]

theorem norm_smul_sqrt_div_sq {A D : ℝ} (hA : 0 ≤ A) (hD : 0 < D) (v : F) :
    ‖(Real.sqrt (A / D) : ℝ) • v‖ ^ 2 = ‖v‖ ^ 2 * (A / D) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (div_nonneg hA hD.le)]
  ring

omit [_root_.InnerProductSpace ℝ E] in
theorem radialStretch_norm_sq (D : E → ℝ) (r : ℝ) (u : E) (v : F) (hD : 0 < D u) :
    ‖(Real.sqrt ((‖u‖ ^ 2 + r ^ 2) / D u) : ℝ) • v‖ ^ 2 =
      ‖v‖ ^ 2 * ((‖u‖ ^ 2 + r ^ 2) / D u) :=
  norm_smul_sqrt_div_sq (add_nonneg (sq_nonneg _) (sq_nonneg _)) hD v

omit [_root_.InnerProductSpace ℝ E] in
theorem radialStretch_mem_sublevel (D : E → ℝ) (r : ℝ) (hD : ∀ u, 0 < D u)
    {u : E} {v : F} (hv : ‖v‖ ^ 2 ≤ D u) :
    ‖(Real.sqrt ((‖u‖ ^ 2 + r ^ 2) / D u) : ℝ) • v‖ ^ 2 ≤ ‖u‖ ^ 2 + r ^ 2 := by
  rw [radialStretch_norm_sq D r u v (hD u)]
  have hA : 0 ≤ ‖u‖ ^ 2 + r ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    ‖v‖ ^ 2 * ((‖u‖ ^ 2 + r ^ 2) / D u) ≤ D u * ((‖u‖ ^ 2 + r ^ 2) / D u) :=
      mul_le_mul_of_nonneg_right hv (div_nonneg hA (hD u).le)
    _ = ‖u‖ ^ 2 + r ^ 2 := by field_simp [(hD u).ne']

omit [_root_.InnerProductSpace ℝ E] in
theorem radialStretch_mem_boundary (D : E → ℝ) (r : ℝ) (hD : ∀ u, 0 < D u)
    {u : E} {v : F} (hv : ‖v‖ ^ 2 = D u) :
    ‖(Real.sqrt ((‖u‖ ^ 2 + r ^ 2) / D u) : ℝ) • v‖ ^ 2 = ‖u‖ ^ 2 + r ^ 2 := by
  rw [radialStretch_norm_sq D r u v (hD u), hv]
  field_simp [(hD u).ne']

omit [_root_.InnerProductSpace ℝ E] in
theorem radialStretch_mem_strict (D : E → ℝ) (r : ℝ) (hD : ∀ u, 0 < D u)
    {u : E} {v : F} (hA : 0 < ‖u‖ ^ 2 + r ^ 2) (hv : ‖v‖ ^ 2 < D u) :
    ‖(Real.sqrt ((‖u‖ ^ 2 + r ^ 2) / D u) : ℝ) • v‖ ^ 2 < ‖u‖ ^ 2 + r ^ 2 := by
  rw [radialStretch_norm_sq D r u v (hD u)]
  calc
    ‖v‖ ^ 2 * ((‖u‖ ^ 2 + r ^ 2) / D u) < D u * ((‖u‖ ^ 2 + r ^ 2) / D u) :=
      mul_lt_mul_of_pos_right hv (div_pos hA (hD u))
    _ = ‖u‖ ^ 2 + r ^ 2 := by field_simp [(hD u).ne']

omit [_root_.InnerProductSpace ℝ E] in
theorem radialUnstretch_radialStretch (D : E → ℝ) (r : ℝ)
    (hD : ∀ u, 0 < D u) {u : E} {v : F} (hA : 0 < ‖u‖ ^ 2 + r ^ 2) :
    (Real.sqrt (D u / (‖u‖ ^ 2 + r ^ 2)) : ℝ) •
      ((Real.sqrt ((‖u‖ ^ 2 + r ^ 2) / D u) : ℝ) • v) = v := by
  rw [smul_smul]
  rw [sqrt_div_mul_sqrt_rev (hD u) hA, one_smul]

omit [_root_.InnerProductSpace ℝ E] in
theorem radialStretch_radialUnstretch (D : E → ℝ) (r : ℝ)
    (hD : ∀ u, 0 < D u) {u : E} {v : F} (hA : 0 < ‖u‖ ^ 2 + r ^ 2) :
    (Real.sqrt ((‖u‖ ^ 2 + r ^ 2) / D u) : ℝ) •
      ((Real.sqrt (D u / (‖u‖ ^ 2 + r ^ 2)) : ℝ) • v) = v := by
  rw [smul_smul]
  rw [sqrt_div_mul_sqrt_rev hA (hD u), one_smul]

end DifferentialGeometry.Analysis.InnerProductSpace
