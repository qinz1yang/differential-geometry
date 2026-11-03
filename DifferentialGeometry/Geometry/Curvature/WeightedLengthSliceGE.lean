module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry

theorem hasDerivAt_line (a b : ℂ) (ε : ℝ) : HasDerivAt (fun t : ℝ => a + t • b) b ε := by
  have h := ((hasDerivAt_id ε).smul_const b).const_add a
  simpa only [id, one_smul] using h

theorem hasDerivAt_norm_line (a b : ℂ) {ε : ℝ} (h : a + ε • b ≠ 0) :
    HasDerivAt (fun t : ℝ => ‖a + t • b‖) (inner ℝ (a + ε • b) b / ‖a + ε • b‖) ε := by
  have h1 := (hasDerivAt_line a b ε).norm_sq
  have hn : ‖a + ε • b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h)
  have h2 := h1.sqrt hn
  have h3 : (fun t : ℝ => √(‖a + t • b‖ ^ 2)) = fun t : ℝ => ‖a + t • b‖ := by
    funext t
    exact Real.sqrt_sq (norm_nonneg _)
  rw [h3] at h2
  refine h2.congr_deriv ?_
  rw [Real.sqrt_sq (norm_nonneg _)]
  have : ‖a + ε • b‖ ≠ 0 := norm_ne_zero_iff.2 h
  field_simp

theorem hasDerivAt_ratio_line (a b : ℂ) {ε : ℝ} (h : a + ε • b ≠ 0) :
    HasDerivAt (fun t : ℝ => inner ℝ (a + t • b) b / ‖a + t • b‖)
      ((‖b‖ ^ 2 - (inner ℝ (a + ε • b) b / ‖a + ε • b‖) ^ 2) / ‖a + ε • b‖) ε := by
  have hn := hasDerivAt_norm_line a b h
  have hi : HasDerivAt (fun t : ℝ => inner ℝ (a + t • b) b) (inner ℝ b b) ε := by
    have := (hasDerivAt_line a b ε).inner (𝕜 := ℝ) (hasDerivAt_const ε b)
    simpa using this
  have hne : ‖a + ε • b‖ ≠ 0 := norm_ne_zero_iff.2 h
  refine (hi.div hn hne).congr_deriv ?_
  rw [real_inner_self_eq_norm_sq]
  field_simp

theorem hasDerivAt_rho_line {ρ : ℂ → ℝ} {p x : ℂ} {ε : ℝ}
    (h : DifferentiableAt ℝ ρ (p + ε • x)) :
    HasDerivAt (fun t : ℝ => ρ (p + t • x)) (fderiv ℝ ρ (p + ε • x) x) ε :=
  h.hasFDerivAt.comp_hasDerivAt ε (hasDerivAt_line p x ε)

theorem hasDerivAt_drho_line {ρ : ℂ → ℝ} {p x : ℂ} {ε : ℝ}
    (h : DifferentiableAt ℝ (fderiv ℝ ρ) (p + ε • x)) :
    HasDerivAt (fun t : ℝ => fderiv ℝ ρ (p + t • x) x)
      (fderiv ℝ (fderiv ℝ ρ) (p + ε • x) x x) ε := by
  have h1 := h.hasFDerivAt.comp_hasDerivAt ε (hasDerivAt_line p x ε)
  have h2 := h1.clm_apply (hasDerivAt_const ε x)
  simpa using h2

def wlF (ρ : ℂ → ℝ) (p x a b : ℂ) (ε : ℝ) : ℝ := ρ (p + ε • x) * ‖a + ε • b‖

def weightedLengthSliceDeriv (ρ : ℂ → ℝ) (p x a b : ℂ) (ε : ℝ) : ℝ :=
  fderiv ℝ ρ (p + ε • x) x * ‖a + ε • b‖ +
    ρ (p + ε • x) * (inner ℝ (a + ε • b) b / ‖a + ε • b‖)

def wlG2 (ρ : ℂ → ℝ) (p x a b : ℂ) (ε : ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ ρ) (p + ε • x) x x * ‖a + ε • b‖ +
    2 * fderiv ℝ ρ (p + ε • x) x * (inner ℝ (a + ε • b) b / ‖a + ε • b‖) +
    ρ (p + ε • x) * ((‖b‖ ^ 2 - (inner ℝ (a + ε • b) b / ‖a + ε • b‖) ^ 2) / ‖a + ε • b‖)

theorem hasDerivAt_wlF {ρ : ℂ → ℝ} {p x a b : ℂ} {ε : ℝ}
    (hρ : DifferentiableAt ℝ ρ (p + ε • x)) (h : a + ε • b ≠ 0) :
    HasDerivAt (wlF ρ p x a b) (weightedLengthSliceDeriv ρ p x a b ε) ε :=
  (hasDerivAt_rho_line hρ).mul (hasDerivAt_norm_line a b h)
    |>.congr_deriv (by simp only [weightedLengthSliceDeriv])

theorem hasDerivAt_weightedLengthSliceDeriv {ρ : ℂ → ℝ} {p x a b : ℂ} {ε : ℝ}
    (hρ : DifferentiableAt ℝ ρ (p + ε • x))
    (hρ' : DifferentiableAt ℝ (fderiv ℝ ρ) (p + ε • x)) (h : a + ε • b ≠ 0) :
    HasDerivAt (weightedLengthSliceDeriv ρ p x a b) (wlG2 ρ p x a b ε) ε :=
  (((hasDerivAt_drho_line hρ').mul (hasDerivAt_norm_line a b h)).add
    ((hasDerivAt_rho_line hρ).mul (hasDerivAt_ratio_line a b h)))
    |>.congr_deriv (by simp only [wlG2]; ring)

end DifferentialGeometry.Geometry
