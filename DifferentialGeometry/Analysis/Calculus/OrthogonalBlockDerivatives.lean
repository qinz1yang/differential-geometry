module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Tactic.Linter.Style
public import DifferentialGeometry.Analysis.Calculus.OrthogonalBlockBounds
public import Mathlib.Analysis.InnerProductSpace.Defs

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem second_fderiv_postcomp_apply {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {f : E → F} (hf : ContDiff ℝ 2 f) (x v w : E) :
    fderiv ℝ (fderiv ℝ (L ∘ f)) x v w = L (fderiv ℝ (fderiv ℝ f) x v w) := by
  let T := ContinuousLinearMap.compL ℝ E F G L
  have hfd := hf.differentiable (by norm_num)
  have hDf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by norm_num)
  have heq : fderiv ℝ (L ∘ f) = T ∘ fderiv ℝ f := by
    funext y
    exact (L.hasFDerivAt.comp y (hfd y).hasFDerivAt).fderiv
  rw [heq, fderiv_comp x T.differentiableAt (hDf x), T.fderiv]
  rfl

variable {ι : Type*} [Fintype ι] {F : ι → Type*}
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]

noncomputable def orthogonalBlocks (f : ∀ i, E → F i) (x : E) : PiLp 2 F :=
  WithLp.toLp 2 (fun i => f i x)

theorem contDiff_orthogonalBlocks {f : ∀ i, E → F i} {n : WithTop ℕ∞}
    (hf : ∀ i, ContDiff ℝ n (f i)) : ContDiff ℝ n (orthogonalBlocks f) :=
  (PiLp.continuousLinearEquiv 2 ℝ F).symm.contDiff.comp (contDiff_pi.mpr hf)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [∀ i, InnerProductSpace ℝ (F i)] in
theorem norm_orthogonalBlocks_le {f : ∀ i, E → F i} {x : E} {A : ℝ}
    (hA : 0 ≤ A) (hv : ∀ i, ‖f i x‖ ≤ A) :
    ‖orthogonalBlocks f x‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * A := by
  exact norm_le_sqrt_card_mul_of_blocks (orthogonalBlocks f x) hA (fun i => by
    simpa [orthogonalBlocks] using hv i)

theorem norm_iteratedFDeriv_orthogonalBlocks_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    (f : ∀ i, E → F i) (hf : ∀ i, ContDiff ℝ 2 (f i)) {n : ℕ} (hn : n ≤ 2) (x : E)
    (b : ι → ℝ) (hb : ∀ i, ‖iteratedFDeriv ℝ n (f i) x‖ ≤ b i) :
    ‖iteratedFDeriv ℝ n (orthogonalBlocks f) x‖ ≤ Real.sqrt (∑ i, b i ^ 2) := by
  have hW : ContDiff ℝ 2 (orthogonalBlocks f) := contDiff_orthogonalBlocks hf
  have hn' : (n : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hn
  have hcomp : ∀ i (m : Fin n → E), (iteratedFDeriv ℝ n (orthogonalBlocks f) x m) i =
      iteratedFDeriv ℝ n (f i) x m := by
    intro i m
    have hfi : f i = (PiLp.proj 2 (𝕜 := ℝ) F i) ∘ orthogonalBlocks f := rfl
    rw [hfi, ContinuousLinearMap.iteratedFDeriv_comp_left _ hW.contDiffAt hn']
    rfl
  refine ContinuousMultilinearMap.opNorm_le_bound (Real.sqrt_nonneg _) (fun m => ?_)
  have hprod : 0 ≤ ∏ j, ‖m j‖ := Finset.prod_nonneg fun j _ => norm_nonneg (m j)
  have hsq : ‖iteratedFDeriv ℝ n (orthogonalBlocks f) x m‖ ^ 2 ≤
      (∑ i, b i ^ 2) * (∏ j, ‖m j‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hcomp]
    have h1 := (iteratedFDeriv ℝ n (f i) x).le_opNorm m
    have h2 : ‖iteratedFDeriv ℝ n (f i) x‖ * ∏ j, ‖m j‖ ≤ b i * ∏ j, ‖m j‖ :=
      mul_le_mul_of_nonneg_right (hb i) hprod
    have h3 : 0 ≤ ‖iteratedFDeriv ℝ n (f i) x m‖ := norm_nonneg _
    calc ‖iteratedFDeriv ℝ n (f i) x m‖ ^ 2 ≤ (b i * ∏ j, ‖m j‖) ^ 2 :=
          pow_le_pow_left₀ h3 (h1.trans h2) 2
      _ = b i ^ 2 * (∏ j, ‖m j‖) ^ 2 := by ring
  have hs : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hr := Real.sq_sqrt hs
  have hp := mul_nonneg (Real.sqrt_nonneg (∑ i, b i ^ 2)) hprod
  nlinarith [sq_nonneg (Real.sqrt (∑ i, b i ^ 2) * ∏ j, ‖m j‖ -
    ‖iteratedFDeriv ℝ n (orthogonalBlocks f) x m‖),
    norm_nonneg (iteratedFDeriv ℝ n (orthogonalBlocks f) x m)]

theorem orthogonalBlocks_derivative_bounds {f : ∀ i, E → F i}
    (hf : ∀ i, ContDiff ℝ 2 (f i)) {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hvalue : ∀ i x, ‖f i x‖ ≤ A) (hfirst : ∀ i x, ‖fderiv ℝ (f i) x‖ ≤ B)
    (hsecond : ∀ i x, ‖fderiv ℝ (fderiv ℝ (f i)) x‖ ≤ C) (x : E) :
    ‖orthogonalBlocks f x‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * A ∧
      ‖fderiv ℝ (orthogonalBlocks f) x‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * B ∧
      ‖fderiv ℝ (fderiv ℝ (orthogonalBlocks f)) x‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * C := by
  have hW : ContDiff ℝ 2 (orthogonalBlocks f) := contDiff_orthogonalBlocks hf
  have hWd : DifferentiableAt ℝ (orthogonalBlocks f) x :=
    (hW.differentiable (by norm_num)) x
  let P (i : ι) : PiLp 2 F →L[ℝ] F i :=
    (ContinuousLinearMap.proj i).comp (PiLp.continuousLinearEquiv 2 ℝ F).toContinuousLinearMap
  have hDD (i : ι) (v w : E) :
      fderiv ℝ (fderiv ℝ (f i)) x v w = (fderiv ℝ (fderiv ℝ (orthogonalBlocks f)) x v w) i :=
    second_fderiv_postcomp_apply (P i) hW x v w
  refine ⟨norm_orthogonalBlocks_le hA (fun i => hvalue i x), ?_, ?_⟩
  · refine norm_fderiv_le_of_blocks (f := orthogonalBlocks f) hWd hB (fun i => ?_)
    simpa only [orthogonalBlocks] using hfirst i x
  · refine (fderiv ℝ (fderiv ℝ (orthogonalBlocks f)) x).opNorm_le_bound
      (by positivity) fun v => ?_
    have hinner := norm_continuousLinearMap_le_of_blocks
      (A := (fderiv ℝ (fderiv ℝ (orthogonalBlocks f)) x) v)
      (c := C * ‖v‖) (mul_nonneg hC (norm_nonneg v)) (fun i => ?_)
    · simpa only [mul_assoc] using hinner
    · rw [show (PiLp.proj 2 (𝕜 := ℝ) F i).comp
          ((fderiv ℝ (fderiv ℝ (orthogonalBlocks f)) x) v) =
          (fderiv ℝ (fderiv ℝ (f i)) x) v by
        ext w
        exact (hDD i v w).symm]
      exact ((fderiv ℝ (fderiv ℝ (f i)) x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hsecond i x) (norm_nonneg v))

end DifferentialGeometry.Analysis
