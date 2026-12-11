module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Tactic.Linter.Style
public import DifferentialGeometry.Analysis.Calculus.OrthogonalBlockBounds
public import DifferentialGeometry.Analysis.InnerProductSpace.BlockNormBounds
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative
public import Mathlib.Analysis.InnerProductSpace.Defs

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

open scoped Manifold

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
  have hW : ContDiff ℝ 2 (orthogonalBlocks f) :=
    contDiff_piLp' (p := 2) (fun i => hf i)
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
  have hW : ContDiff ℝ 2 (orthogonalBlocks f) :=
    contDiff_piLp' (p := 2) (fun i => hf i)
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

section ManifoldBlock

variable {κ : Type*} [Fintype κ] {W : κ → Type*} [∀ t, NormedAddCommGroup (W t)]
  [∀ t, InnerProductSpace ℝ (W t)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {Ep : Type*} [NormedAddCommGroup Ep] [NormedSpace ℝ Ep]

omit [Fintype κ] in
theorem fderiv_orthogonalBlocks_apply [Finite κ] {φ : ∀ t, E → W t}
    (hφ : ∀ t, Differentiable ℝ (φ t)) (a x : E) (t : κ) :
    fderiv ℝ (orthogonalBlocks φ) a x t = fderiv ℝ (φ t) a x := by
  have := Fintype.ofFinite κ
  have hΦ : Differentiable ℝ (orthogonalBlocks φ) := by
    have h : Differentiable ℝ (fun a => fun t => φ t a) := differentiable_pi.2 hφ
    exact (PiLp.continuousLinearEquiv 2 ℝ W).symm.differentiable.comp h
  let π : PiLp 2 W →L[ℝ] W t := PiLp.proj 2 W t
  have h := π.hasFDerivAt.comp a (hΦ a).hasFDerivAt
  have hfun : (π ∘ orthogonalBlocks φ) = φ t := rfl
  rw [hfun] at h
  rw [h.fderiv]
  rfl


theorem fderiv_orthogonalBlocks_real_apply {κ : Type*} [Finite κ] {W : κ → Type*}
    [∀ t, NormedAddCommGroup (W t)] [∀ t, InnerProductSpace ℝ (W t)] (f : ∀ t, ℝ → W t)
    {a : ℝ} (hf : ∀ t, DifferentiableAt ℝ (f t) a) (h : ℝ) (t : κ) :
    fderiv ℝ (orthogonalBlocks f) a h t = fderiv ℝ (f t) a h := by
  have : Fintype κ := Fintype.ofFinite κ
  have hW : DifferentiableAt ℝ (orthogonalBlocks f) a := by
    have hfun : orthogonalBlocks f =
        (PiLp.continuousLinearEquiv 2 ℝ W).symm ∘ fun y i => f i y := rfl
    rw [hfun]
    exact (PiLp.continuousLinearEquiv 2 ℝ W).symm.differentiableAt.comp a
      (differentiableAt_pi.mpr hf)
  let P : PiLp 2 W →L[ℝ] W t :=
    (ContinuousLinearMap.proj t).comp (PiLp.continuousLinearEquiv 2 ℝ W).toContinuousLinearMap
  have hD : fderiv ℝ (f t) a = P.comp (fderiv ℝ (orthogonalBlocks f) a) :=
    (P.hasFDerivAt.comp a hW.hasFDerivAt).fderiv
  rw [hD]
  rfl

theorem orthogonalBlocks_approximation_le {G : M → PiLp 2 W} {x : M}
    (hG : MDifferentiableAt I 𝓘(ℝ, PiLp 2 W) G x) {φ : ∀ t, Ep → W t}
    (hφ : ∀ t, Differentiable ℝ (φ t)) (η : M → Ep) (R : ℝ) (A : Finset κ) {b : ℝ}
    (hb : 0 ≤ b) (ν : TangentSpace I x → ℝ) (hν : ∀ w, 0 ≤ ν w)
    (hin : ∀ t ∈ A, ‖R⁻¹ • G x t - φ t (η x)‖ ≤ b ∧
      ∀ w, ‖R⁻¹ • mvfderiv I (fun y => G y t) x w -
        fderiv ℝ (φ t) (η x) (mvfderiv I η x w)‖ ≤ b * ν w)
    (hout : ∀ t, t ∉ A → R⁻¹ • G x t - φ t (η x) = 0 ∧
      ∀ w, R⁻¹ • mvfderiv I (fun y => G y t) x w -
        fderiv ℝ (φ t) (η x) (mvfderiv I η x w) = 0) :
    ‖R⁻¹ • G x - orthogonalBlocks φ (η x)‖ ≤ Real.sqrt (A.card : ℝ) * b ∧
      ∀ w, ‖R⁻¹ • mvfderiv I G x w - fderiv ℝ (orthogonalBlocks φ) (η x) (mvfderiv I η x w)‖ ≤
        Real.sqrt (A.card : ℝ) * (b * ν w) := by
  refine ⟨?_, fun w => ?_⟩
  · refine norm_le_of_active_blocks _ A hb (fun t ht => ?_) (fun t ht => ?_)
    · rw [PiLp.sub_apply, PiLp.smul_apply]
      exact (hin t ht).1
    · rw [PiLp.sub_apply, PiLp.smul_apply]
      exact (hout t ht).1
  · refine norm_le_of_active_blocks _ A (mul_nonneg hb (hν w)) (fun t ht => ?_)
      (fun t ht => ?_)
    · rw [PiLp.sub_apply, PiLp.smul_apply, DifferentialGeometry.Analysis.mvfderiv_piLp_apply hG,
        DifferentialGeometry.Analysis.fderiv_orthogonalBlocks_apply hφ]
      exact (hin t ht).2 w
    · rw [PiLp.sub_apply, PiLp.smul_apply, DifferentialGeometry.Analysis.mvfderiv_piLp_apply hG,
        DifferentialGeometry.Analysis.fderiv_orthogonalBlocks_apply hφ]
      exact (hout t ht).2 w

end ManifoldBlock

theorem norm_fderiv_orthogonalBlocks_support_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Type*} [Fintype κ] {V : κ → Type*} [∀ t, NormedAddCommGroup (V t)]
    [∀ t, InnerProductSpace ℝ (V t)] {φ : ∀ t, E → V t} (hφ : ∀ t, ContDiff ℝ 2 (φ t))
    (s : Finset κ) {B : ℝ} (hB : 0 ≤ B) (hz : ∀ t, t ∉ s → φ t = 0)
    (h1 : ∀ t, t ∈ s → ∀ a, ‖fderiv ℝ (φ t) a‖ ≤ B)
    (h2 : ∀ t, t ∈ s → ∀ a, ‖fderiv ℝ (fderiv ℝ (φ t)) a‖ ≤ B) (a : E) :
    ‖fderiv ℝ (orthogonalBlocks φ) a‖ ≤ Real.sqrt (s.card : ℝ) * B ∧
      ‖fderiv ℝ (fderiv ℝ (orthogonalBlocks φ)) a‖ ≤ Real.sqrt (s.card : ℝ) * B := by
  have hφd : ∀ t, Differentiable ℝ (φ t) := fun t => (hφ t).differentiable (by norm_num)
  have hcomp2 : ∀ (x y : E) (t : κ),
      fderiv ℝ (fderiv ℝ (orthogonalBlocks φ)) a x y t = fderiv ℝ (fderiv ℝ (φ t)) a x y := by
    intro x y t
    have hΦ : ContDiff ℝ 2 (orthogonalBlocks φ) :=
      contDiff_piLp' (p := 2) (fun i => hφ i)
    have hDΦ : Differentiable ℝ (fderiv ℝ (orthogonalBlocks φ)) :=
      ((contDiff_succ_iff_fderiv (n := 1)).mp hΦ).2.2.differentiable (by norm_num)
    let π : PiLp 2 V →L[ℝ] V t := PiLp.proj 2 V t
    let Cπ : (E →L[ℝ] PiLp 2 V) →L[ℝ] (E →L[ℝ] V t) :=
      ContinuousLinearMap.compL ℝ E (PiLp 2 V) (V t) π
    have hfun : (Cπ ∘ fderiv ℝ (orthogonalBlocks φ)) = fderiv ℝ (φ t) := by
      funext b
      refine ContinuousLinearMap.ext fun z => ?_
      exact DifferentialGeometry.Analysis.fderiv_orthogonalBlocks_apply hφd b z t
    have h := Cπ.hasFDerivAt.comp a (hDΦ a).hasFDerivAt
    rw [hfun] at h
    rw [h.fderiv]
    rfl
  have hzero1 : ∀ t, t ∉ s → ∀ b, fderiv ℝ (φ t) b = 0 := by
    intro t ht b
    rw [hz t ht]
    exact fderiv_const_apply 0
  have hzero2 : ∀ t, t ∉ s → ∀ b, fderiv ℝ (fderiv ℝ (φ t)) b = 0 := by
    intro t ht b
    have : fderiv ℝ (φ t) = fun _ => 0 := funext (hzero1 t ht)
    rw [this]
    exact fderiv_const_apply 0
  constructor
  · refine ContinuousLinearMap.norm_le_sqrt_active_blocks _ s hB (fun x t ht => ?_)
      (fun x t ht => ?_)
    · rw [DifferentialGeometry.Analysis.fderiv_orthogonalBlocks_apply hφd]
      exact ((fderiv ℝ (φ t) a).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (h1 t ht a) (norm_nonneg x))
    · rw [DifferentialGeometry.Analysis.fderiv_orthogonalBlocks_apply hφd, hzero1 t ht a]
      rfl
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have hBx : 0 ≤ B * ‖x‖ := mul_nonneg hB (norm_nonneg x)
    have h := ContinuousLinearMap.norm_le_sqrt_active_blocks
      (fderiv ℝ (fderiv ℝ (orthogonalBlocks φ)) a x) s hBx (fun y t ht => ?_) (fun y t ht => ?_)
    · calc _ ≤ Real.sqrt (s.card : ℝ) * (B * ‖x‖) := h
        _ = Real.sqrt (s.card : ℝ) * B * ‖x‖ := by ring
    · rw [hcomp2]
      refine ((fderiv ℝ (fderiv ℝ (φ t)) a x).le_opNorm y).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg y)
      exact ((fderiv ℝ (fderiv ℝ (φ t)) a).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (h2 t ht a) (norm_nonneg x))
    · rw [hcomp2, hzero2 t ht a]
      rfl

end DifferentialGeometry.Analysis
