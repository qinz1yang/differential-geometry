module

public import Mathlib.Analysis.Complex.Exponential
public import DifferentialGeometry.Analysis.ODE.Gronwall.ScaledSpeed
public import Mathlib.Topology.Algebra.Module.ModuleTopology

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set

namespace DifferentialGeometry.Analysis

theorem scaled_speed_bound
    (n : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (hepsilonSmall : epsilon ≤
      min (1 / 100 : ℝ) (1 / (16 * (1 + 2 * A + 4 * (n : ℝ) ^ 2) ^ 2)))
    (F F' : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hLscale : L ≤ Real.sqrt epsilon)
    (hF : ∀ q ∈ Icc (0 : ℝ) L, 0 ≤ F q)
    (hderiv : ∀ q ∈ Icc (0 : ℝ) L, HasDerivAt F (F' q) q)
    (hbound : ∀ q ∈ Icc (0 : ℝ) L,
      |F' q| ≤ 4 * A * q ^ 2 * Real.sqrt (F q) + 4 * (n : ℝ) ^ 2 * q * F q)
    (hinit : F 0 ≤ 1 / (25 * epsilon)) :
    ∀ q ∈ Icc (0 : ℝ) L, F q ≤ 1 / (15 * epsilon) := by
  let C : ℝ := 1 + 2 * A + 4 * (n : ℝ) ^ 2
  have hC : 0 < C := by dsimp only [C]; positivity
  have heps100 : epsilon ≤ 1 / 100 := hepsilonSmall.trans (min_le_left _ _)
  have hepsC : epsilon ≤ 1 / (16 * C ^ 2) := hepsilonSmall.trans (min_le_right _ _)
  have hroot : Real.sqrt epsilon ≤ 1 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num, by nlinarith only [heps100]⟩
  have hCsq : (C * Real.sqrt epsilon) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 16 * C ^ 2)).mp hepsC
    rw [mul_pow, Real.sq_sqrt hepsilon.le]
    nlinarith only [hmul]
  have hCroot : C * Real.sqrt epsilon ≤ 1 / 4 :=
    (sq_le_sq₀ (mul_nonneg hC.le (Real.sqrt_nonneg epsilon)) (by norm_num)).mp hCsq
  have hLone : L ≤ 1 := hLscale.trans hroot
  have hgen := DifferentialGeometry.Analysis.ODE.scaled_speed_gronwall_bound
    n A hA L hF hderiv hbound hLone
  intro q hq
  have hqbound := hgen q hq
  have hCq : C * q ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (hq.2.trans hLscale) hC.le).trans hCroot
  have hexp : Real.exp (C * q) ≤ 4 / 3 := by
    have hnonneg := mul_nonneg hC.le hq.1
    have hlt : C * q < 1 := by linarith only [hCq]
    apply (Real.exp_bound_div_one_sub_of_interval hnonneg hlt).trans
    apply (div_le_iff₀ (sub_pos.mpr hlt)).mpr
    nlinarith only [hCq]
  have hF0 : 0 ≤ F 0 := hF 0 ⟨le_rfl, hL⟩
  have hupper : F q ≤ (4 / 3 : ℝ) * (F 0 + 1) :=
    hqbound.trans (mul_le_mul_of_nonneg_right hexp (by linarith only [hF0]))
  have hbudget : (4 / 3 : ℝ) * (F 0 + 1) ≤ 1 / (15 * epsilon) := by
    have hinitMul := (le_div_iff₀ (by positivity : 0 < 25 * epsilon)).mp hinit
    apply (le_div_iff₀ (by positivity : 0 < 15 * epsilon)).mpr
    nlinarith only [hinitMul, heps100]
  exact hupper.trans hbudget

end DifferentialGeometry.Analysis

end
