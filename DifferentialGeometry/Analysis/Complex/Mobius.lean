module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace Complex

def mobiusPartialDiffeomorph (a : ℂ) :
    PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ where
  toFun z := z / (1 - a * z)
  invFun z := z / (1 + a * z)
  source := {z | 1 - a * z ≠ 0}
  target := {z | 1 + a * z ≠ 0}
  map_source' z hz := by
    have he : 1 + a * (z / (1 - a * z)) = (1 - a * z)⁻¹ := by
      field_simp [show 1 - a * z ≠ 0 from hz]
      ring
    change 1 + a * (z / (1 - a * z)) ≠ 0
    rw [he]
    exact inv_ne_zero hz
  map_target' z hz := by
    have he : 1 - a * (z / (1 + a * z)) = (1 + a * z)⁻¹ := by
      field_simp [show 1 + a * z ≠ 0 from hz]
      ring
    change 1 - a * (z / (1 + a * z)) ≠ 0
    rw [he]
    exact inv_ne_zero hz
  left_inv' z hz := by
    have he : 1 + a * (z / (1 - a * z)) = (1 - a * z)⁻¹ := by
      field_simp [show 1 - a * z ≠ 0 from hz]
      ring
    rw [he, div_inv_eq_mul]
    exact div_mul_cancel₀ z hz
  right_inv' z hz := by
    have he : 1 - a * (z / (1 + a * z)) = (1 + a * z)⁻¹ := by
      field_simp [show 1 + a * z ≠ 0 from hz]
      ring
    rw [he, div_inv_eq_mul]
    exact div_mul_cancel₀ z hz
  open_source := isOpen_ne_fun (continuous_const.sub (continuous_const.mul continuous_id))
    continuous_const
  open_target := isOpen_ne_fun (continuous_const.add (continuous_const.mul continuous_id))
    continuous_const
  contMDiffOn_toFun := by
    intro z hz
    have hc : ContDiffAt ℂ ∞ (fun z : ℂ => z / (1 - a * z)) z :=
      contDiffAt_id.div (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)) hz
    exact (hc.restrict_scalars ℝ).contMDiffAt.contMDiffWithinAt
  contMDiffOn_invFun := by
    intro z hz
    have hc : ContDiffAt ℂ ∞ (fun z : ℂ => z / (1 + a * z)) z :=
      contDiffAt_id.div (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) hz
    exact (hc.restrict_scalars ℝ).contMDiffAt.contMDiffWithinAt

end Complex
