module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace DifferentialGeometry

theorem norm_le_inv_sqrt_one_sub_of_inner_add_bilin
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (g1 : V → V → ℝ) (h : V → V → ℝ)
    (hg1 : ∀ v w, g1 v w = ⟪v, w⟫_ℝ + h v w)
    (_hsym : ∀ v w, h v w = h w v)
    {δ δ0 : ℝ} (_hδ0 : 0 ≤ δ) (hδle : δ ≤ δ0) (hδlt : δ0 < 1)
    (hbound : ∀ v w, |h v w| ≤ δ * ‖v‖ * ‖w‖) :
    ∀ v : V, g1 v v = 1 → ‖v‖ ≤ 1 / Real.sqrt (1 - δ0) := by
  intro v hv
  have hdiag : |h v v| ≤ δ * ‖v‖ ^ 2 := by
    simpa [pow_two, mul_assoc] using hbound v v
  have hge : -(δ * ‖v‖ ^ 2) ≤ h v v := neg_le_of_abs_le hdiag
  have hg1v := hg1 v v
  rw [hv, real_inner_self_eq_norm_sq] at hg1v
  have hlow : (1 - δ) * ‖v‖ ^ 2 ≤ 1 := by
    nlinarith
  have hden : 0 < 1 - δ0 := by
    linarith
  have hlow' : (1 - δ0) * ‖v‖ ^ 2 ≤ 1 := by
    have hle : 1 - δ0 ≤ 1 - δ := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)
    nlinarith
  have hsq : ‖v‖ ^ 2 ≤ 1 / (1 - δ0) := by
    rw [le_div_iff₀ hden]
    linarith
  have hright_nonneg : 0 ≤ 1 / Real.sqrt (1 - δ0) := by
    positivity
  have htarget_sq : (1 / Real.sqrt (1 - δ0)) ^ 2 = 1 / (1 - δ0) := by
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hden)]
  rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_sq hright_nonneg, htarget_sq]
  exact Real.sqrt_le_sqrt hsq

theorem abs_inner_add_bilin_le_two_mul_norm_mul_norm
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (g1 : V → V → ℝ) (h : V → V → ℝ)
    (hg1 : ∀ v w, g1 v w = ⟪v, w⟫_ℝ + h v w)
    {δ : ℝ} (_hδ0 : 0 ≤ δ) (hδle : δ ≤ 1)
    (hbound : ∀ v w, |h v w| ≤ δ * ‖v‖ * ‖w‖) :
    ∀ v w : V, |g1 v w| ≤ 2 * ‖v‖ * ‖w‖ := by
  intro v w
  rw [hg1 v w]
  have hinner : |⟪v, w⟫_ℝ| ≤ ‖v‖ * ‖w‖ := abs_real_inner_le_norm v w
  have hprod_nonneg : 0 ≤ ‖v‖ * ‖w‖ :=
    mul_nonneg (norm_nonneg v) (norm_nonneg w)
  have hpert : |h v w| ≤ ‖v‖ * ‖w‖ := by
    calc
      |h v w| ≤ δ * ‖v‖ * ‖w‖ := hbound v w
      _ ≤ 1 * ‖v‖ * ‖w‖ := by
        have hδprod : δ * ‖v‖ * ‖w‖ ≤ 1 * ‖v‖ * ‖w‖ := by
          gcongr
        exact hδprod
      _ = ‖v‖ * ‖w‖ := by ring
  calc
    |⟪v, w⟫_ℝ + h v w| ≤ |⟪v, w⟫_ℝ| + |h v w| := abs_add_le _ _
    _ ≤ ‖v‖ * ‖w‖ + ‖v‖ * ‖w‖ := add_le_add hinner hpert
    _ = 2 * ‖v‖ * ‖w‖ := by ring

end DifferentialGeometry

end
