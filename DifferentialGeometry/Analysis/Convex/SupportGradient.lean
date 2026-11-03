module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.Convex

theorem tendsto_normalized_supportGradient_of_eventual_support
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {l : Filter ι} {D : E → ℝ} {G : E} {W : ι → E}
    (hsmul : ∀ a, 0 ≤ a → ∀ v, D (a • v) = a * D v)
    (hsupport : ∀ v, D v ≤ inner ℝ G v) (hcal : D G = ‖G‖ ^ 2) (hG : G ≠ 0)
    (hvalue : ∀ᶠ i in l, 1 ≤ D (W i))
    (hspeed : ∀ ε > 0, ∀ᶠ i in l, ‖W i‖ ≤ ‖G‖⁻¹ + ε) :
    Tendsto W l (𝓝 ((‖G‖ ^ 2)⁻¹ • G)) := by
  let U : E := (‖G‖ ^ 2)⁻¹ • G
  have hpos : 0 < ‖G‖ := norm_pos_iff.mpr hG
  have _ : D U = 1 := by
    dsimp only [U]
    rw [hsmul _ (inv_nonneg.mpr (sq_nonneg _)) G, hcal,
      inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne')]
  have hUnorm : ‖U‖ = ‖G‖⁻¹ := by
    dsimp only [U]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hpos))]
    field_simp [hpos.ne']
  have hinner : ∀ᶠ i in l, 1 ≤ inner ℝ G (W i) := by
    filter_upwards [hvalue] with i hi
    exact hi.trans (hsupport (W i))
  have hlower : ∀ᶠ i in l, ‖G‖⁻¹ ≤ ‖W i‖ := by
    filter_upwards [hinner] with i hi
    rw [← one_div]
    apply (div_le_iff₀ hpos).mpr
    simpa only [mul_comm] using hi.trans (real_inner_le_norm G (W i))
  have hnorm : Tendsto (fun i => ‖W i‖) l (𝓝 ‖G‖⁻¹) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [hlower] with i hi
      exact ha.trans_le hi
    · intro b hb
      have hε : 0 < (b - ‖G‖⁻¹) / 2 := by linarith
      filter_upwards [hspeed _ hε] with i hi
      linarith
  have hsqbound : ∀ᶠ i in l, ‖W i - U‖ ^ 2 ≤ ‖W i‖ ^ 2 - (‖G‖⁻¹) ^ 2 := by
    filter_upwards [hinner] with i hi
    have hcoeff : (‖G‖ ^ 2)⁻¹ = (‖G‖⁻¹) ^ 2 := (inv_pow _ _).symm
    have hcross : (‖G‖ ^ 2)⁻¹ ≤ (‖G‖ ^ 2)⁻¹ * inner ℝ G (W i) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr (sq_nonneg ‖G‖))
    have hWU : inner ℝ (W i) U = (‖G‖ ^ 2)⁻¹ * inner ℝ G (W i) := by
      dsimp only [U]
      rw [real_inner_smul_right, real_inner_comm (W i) G]
    rw [norm_sub_sq_real, hUnorm, hWU]
    nlinarith [hcoeff, hcross]
  have hupper : Tendsto (fun i => ‖W i‖ ^ 2 - (‖G‖⁻¹) ^ 2) l (𝓝 0) := by
    convert! (hnorm.pow 2).sub_const ((‖G‖⁻¹) ^ 2) using 1
    simp only [sub_self]
  have hsquared : Tendsto (fun i => ‖W i - U‖ ^ 2) l (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun i => sq_nonneg ‖W i - U‖) hsqbound hupper
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hsquared
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hroot

end DifferentialGeometry.Analysis.Convex
