module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import DifferentialGeometry.Analysis.Calculus.FDeriv.Bounds

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

theorem affine_comp_fderiv_bounds_of_abs_le_one {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : ℝ → G} (hW : ContDiff ℝ 2 W) {B σ c : ℝ} (hσ : |σ| ≤ 1) (hB : 0 ≤ B)
    (h1 : ∀ y, ‖fderiv ℝ W y‖ ≤ B) (h2 : ∀ y, ‖fderiv ℝ (fderiv ℝ W) y‖ ≤ B) (a : ℝ) :
    ‖fderiv ℝ (fun a => W (σ * a + c)) a‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ (fun a => W (σ * a + c))) a‖ ≤ B := by
  let A : ℝ →L[ℝ] ℝ := σ • ContinuousLinearMap.id ℝ ℝ
  have hA : ‖A‖ ≤ 1 := by
    change ‖σ • ContinuousLinearMap.id ℝ ℝ‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hσ ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans
      (by norm_num)
  let g : ℝ → ℝ := fun a => A a + c
  have hfun : (fun a => W (σ * a + c)) = W ∘ g := by
    funext a
    simp [g, A, smul_eq_mul]
  have hg : ∀ b, HasFDerivAt g A b := fun b => A.hasFDerivAt.add_const c
  have hDg : fderiv ℝ g = fun _ => A := funext fun b => (hg b).fderiv
  have hgd : Differentiable ℝ g := fun b => (hg b).differentiableAt
  have hWd : Differentiable ℝ W := hW.differentiable (by norm_num)
  have hDW : Differentiable ℝ (fderiv ℝ W) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hW).2.2.differentiable (by norm_num)
  have hDDg : fderiv ℝ (fderiv ℝ g) a = 0 := by
    rw [hDg]
    exact fderiv_const_apply A
  rw [hfun]
  constructor
  · rw [fderiv_comp a (hWd (g a)) (hgd a), (hg a).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (h1 _) hA (norm_nonneg _) hB).trans (by linarith))
  · have hDgd : DifferentiableAt ℝ (fderiv ℝ g) a := by
      rw [hDg]
      exact differentiableAt_const A
    refine (norm_second_fderiv_comp_le hWd hgd (hDW (g a)) hDgd).trans ?_
    rw [hDDg, norm_zero, mul_zero, add_zero, (hg a).fderiv]
    have hA2 : ‖A‖ ^ 2 ≤ 1 := by
      have := norm_nonneg A
      nlinarith
    exact (mul_le_mul (h2 _) hA2 (sq_nonneg _) hB).trans (by linarith)

theorem fderiv_affine_comp_apply {E F' W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : F' → W} (hG : Differentiable ℝ G) (U : E →L[ℝ] F')
    (u₀ : F') (a v : E) :
    fderiv ℝ (fun a => G (U a + u₀)) a v = fderiv ℝ G (U a + u₀) (U v) := by
  have hk : HasFDerivAt (fun a => U a + u₀) U a := U.hasFDerivAt.add_const u₀
  have h := (hG (U a + u₀)).hasFDerivAt.comp a hk
  rw [show (fun a => G (U a + u₀)) = G ∘ fun a => U a + u₀ from rfl, h.fderiv]
  rfl

end DifferentialGeometry.Analysis
