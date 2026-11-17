module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.Calculus

private theorem abs_deriv_inv_sqrt_le {R fp C : ℝ} (hpos : 0 < R)
    (hb : |fp| ≤ C * R * Real.sqrt R) :
    |-(1 / (2 * Real.sqrt R) * fp) / Real.sqrt R ^ 2| ≤ C / 2 := by
  have hs : 0 < Real.sqrt R := Real.sqrt_pos.2 hpos
  have hsq : Real.sqrt R ^ 2 = R := Real.sq_sqrt hpos.le
  have hEq : |-(1 / (2 * Real.sqrt R) * fp) / Real.sqrt R ^ 2| =
      |fp| / (2 * Real.sqrt R * R) := by
    rw [abs_div, abs_neg, abs_mul, hsq, abs_of_pos hpos,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.sqrt R))]
    field_simp [hs.ne']
  rw [hEq, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt R * R)]
  nlinarith [hb]

theorem abs_inv_sqrt_sub_le_of_deriv_le_mul_sqrt
    {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hpos : ∀ x ∈ Set.Icc a b, 0 < f x)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Set.Icc a b,
      |f' x| ≤ C * f x * Real.sqrt (f x)) :
    |(Real.sqrt (f b))⁻¹ - (Real.sqrt (f a))⁻¹| ≤ C / 2 * (b - a) := by
  let g : ℝ → ℝ := fun x => (Real.sqrt (f x))⁻¹
  let g' : ℝ → ℝ := fun x =>
    -(1 / (2 * Real.sqrt (f x)) * f' x) / Real.sqrt (f x) ^ 2
  have hg_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x := by
    intro x hx
    have hfpos : 0 < f x := hpos x hx
    have hsqrt : HasDerivAt (fun y => Real.sqrt (f y))
        (1 / (2 * Real.sqrt (f x)) * f' x) x :=
      (Real.hasDerivAt_sqrt (ne_of_gt hfpos)).comp x (hderiv x hx)
    exact hsqrt.inv (ne_of_gt (Real.sqrt_pos.2 hfpos))
  have hg_bound : ∀ x ∈ Set.Icc a b, ‖g' x‖ ≤ C / 2 := by
    intro x hx
    rw [Real.norm_eq_abs]
    exact abs_deriv_inv_sqrt_le (hpos x hx) (hbound x hx)
  have hg_diff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ g x :=
    fun x hx => (hg_deriv x hx).differentiableAt
  have hg_bound_deriv : ∀ x ∈ Set.Icc a b, ‖deriv g x‖ ≤ C / 2 := by
    intro x hx
    rw [(hg_deriv x hx).deriv]
    exact hg_bound x hx
  have hmain := Convex.norm_image_sub_le_of_norm_deriv_le hg_diff hg_bound_deriv
    (convex_Icc a b) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  simpa [g, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using hmain

theorem hasDerivAt_inv_sqrt {f : ℝ → ℝ} {fp tau : ℝ}
    (hf : HasDerivAt f fp tau) (hpos : 0 < f tau) :
    HasDerivAt (fun sigma : ℝ => (Real.sqrt (f sigma))⁻¹)
      (-(1 / (2 * Real.sqrt (f tau)) * fp) / Real.sqrt (f tau) ^ 2) tau :=
  ((Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp tau hf).inv (ne_of_gt (Real.sqrt_pos.2 hpos))

theorem abs_deriv_inv_sqrt_le_two_mul_bound {R fp K : ℝ}
    (hpos : 0 < R) (hb : |fp| ≤ 2 * K * (R * Real.sqrt R)) :
    |-(1 / (2 * Real.sqrt R) * fp) / Real.sqrt R ^ 2| ≤ K := by
  have h := abs_deriv_inv_sqrt_le (R := R) (fp := fp) (C := 2 * K) hpos (by
    calc |fp| ≤ 2 * K * (R * Real.sqrt R) := hb
      _ = 2 * K * R * Real.sqrt R := by ring)
  convert h using 1
  ring

theorem abs_deriv_inv_le {R fp K : ℝ}
    (hpos : 0 < R) (hb : |fp| ≤ K * R ^ 2) :
    |-fp / R ^ 2| ≤ K := by
  have hsq : (0 : ℝ) < R ^ 2 := by positivity
  rw [abs_div, abs_neg, abs_of_pos hsq, div_le_iff₀ hsq]
  linarith [hb]

end DifferentialGeometry.Analysis.Calculus
