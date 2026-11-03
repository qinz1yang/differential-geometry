module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.PosDef
public import DifferentialGeometry.Analysis.Calculus.SecondDerivative.Minimum

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Matrix Topology
open InnerProductSpace

namespace DifferentialGeometry.Analysis

private lemma isHermitian_real_entry
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (i j : n) :
    A i j = ∑ k : n,
        (hA.eigenvectorUnitary : Matrix n n ℝ) i k *
          hA.eigenvalues k *
          (hA.eigenvectorUnitary : Matrix n n ℝ) j k := by
  classical
  have hspec : A = ((hA.eigenvectorUnitary : Matrix n n ℝ) *
      (Matrix.diagonal hA.eigenvalues) *
        star (hA.eigenvectorUnitary : Matrix n n ℝ)) := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have hcomp : (RCLike.ofReal (K := ℝ)) ∘ hA.eigenvalues = hA.eigenvalues := by
      funext k
      simp
    rw [hcomp] at h
    exact h
  have h := congr_fun (congr_fun hspec i) j
  rw [h]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · rw [Matrix.diagonal_apply_eq]
    have hstar : (star (hA.eigenvectorUnitary : Matrix n n ℝ)) k j =
        (hA.eigenvectorUnitary : Matrix n n ℝ) j k := by
      change star ((hA.eigenvectorUnitary : Matrix n n ℝ) j k) = _
      exact star_trivial _
    rw [hstar]
  · intro l _ hl
    rw [Matrix.diagonal_apply_ne _ hl]
    ring
  · intro hk
    exact absurd (Finset.mem_univ k) hk

private lemma sum_posSemidef_mul_neg_semidef_le_zero
    {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef)
    {H : Matrix n n ℝ}
    (hH_neg : ∀ v : n → ℝ, v ⬝ᵥ (H *ᵥ v) ≤ 0) :
    ∑ i, ∑ j, M i j * H i j ≤ 0 := by
  classical
  have h_lambda_nn : ∀ k : n, 0 ≤ hM.isHermitian.eigenvalues k :=
    fun k => Matrix.PosSemidef.eigenvalues_nonneg hM k
  let U : Matrix n n ℝ := (hM.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  have h1 : ∑ i, ∑ j, M i j * H i j =
      ∑ k, hM.isHermitian.eigenvalues k *
        (∑ i, ∑ j, U i k * U j k * H i j) := by
    have step1 : ∀ i j : n, M i j * H i j =
        ∑ k, hM.isHermitian.eigenvalues k * (U i k * U j k * H i j) := by
      intro i j
      rw [isHermitian_real_entry hM.isHermitian i j]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro k _
      ring
    have step2 : ∑ i, ∑ j, M i j * H i j =
        ∑ i, ∑ j, ∑ k,
          hM.isHermitian.eigenvalues k * (U i k * U j k * H i j) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      exact step1 i j
    rw [step2]
    rw [Finset.sum_comm_cycle (s := Finset.univ) (t := Finset.univ) (u := Finset.univ)
        (f := fun i j k =>
          hM.isHermitian.eigenvalues k * (U i k * U j k * H i j))]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.mul_sum]
  rw [h1]
  apply Finset.sum_nonpos
  intro k _
  have h_quad : ∑ i, ∑ j, U i k * U j k * H i j =
      (fun i => U i k) ⬝ᵥ (H *ᵥ (fun i => U i k)) := by
    rw [dotProduct]
    congr 1
    funext i
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  rw [h_quad]
  exact mul_nonpos_of_nonneg_of_nonpos (h_lambda_nn k) (hH_neg _)

private theorem trace_comp_nonpos_of_isPositive_of_isSymmetric_of_quadratic_nonpos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S H : E →L[ℝ] E) (hS : S.toLinearMap.IsPositive)
    (hH : H.toLinearMap.IsSymmetric) (hHq : ∀ v, ⟪H v, v⟫_ℝ ≤ 0) :
    LinearMap.trace ℝ E (S.toLinearMap.comp H.toLinearMap) ≤ 0 := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let n := Module.finrank ℝ E
  let SM : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix b.toBasis b.toBasis S.toLinearMap
  let HM : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix b.toBasis b.toBasis H.toLinearMap
  have hSM : SM.PosSemidef := (LinearMap.posSemidef_toMatrix_iff b).mpr hS
  have hHMherm : HM.IsHermitian := (LinearMap.isHermitian_toMatrix_iff b).mpr hH
  have hnegH : (-H).toLinearMap.IsPositive := by
    rw [LinearMap.isPositive_iff]
    constructor
    · intro v w
      change ⟪(-H) v, w⟫_ℝ = ⟪v, (-H) w⟫_ℝ
      simp only [neg_apply, inner_neg_left, inner_neg_right]
      exact congrArg Neg.neg (hH v w)
    · intro v
      change 0 ≤ ⟪(-H) v, v⟫_ℝ
      simp only [neg_apply, inner_neg_left]
      exact neg_nonneg.mpr (hHq v)
  have hnegHM : (-HM).PosSemidef := by
    have h := (LinearMap.posSemidef_toMatrix_iff b).mpr hnegH
    simpa only [HM, ContinuousLinearMap.toLinearMap_neg, map_neg] using h
  have hHMq : ∀ v : Fin n → ℝ, v ⬝ᵥ (HM *ᵥ v) ≤ 0 := by
    intro v
    have h := hnegHM.dotProduct_mulVec_nonneg v
    simp only [Matrix.neg_mulVec, dotProduct_neg, star_trivial] at h
    linarith
  have hmain := sum_posSemidef_mul_neg_semidef_le_zero hSM hHMq
  have htrace : LinearMap.trace ℝ E (S.toLinearMap.comp H.toLinearMap) =
      ∑ i, ∑ j, SM i j * HM i j := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
    change Matrix.trace (LinearMap.toMatrix b.toBasis b.toBasis
      (S.toLinearMap.comp H.toLinearMap)) = ∑ i, ∑ j, SM i j * HM i j
    rw [LinearMap.toMatrix_comp (v₁ := b.toBasis) (v₂ := b.toBasis) (v₃ := b.toBasis)]
    change Matrix.trace (SM * HM) = ∑ i, ∑ j, SM i j * HM i j
    rw [Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [show HM j i = HM i j by
      simpa only [star_trivial] using hHMherm.apply i j]
  rw [htrace]
  exact hmain

private lemma trace_symmPart_mul
    {n : Type*} [Fintype n]
    (M N : Matrix n n ℝ) (hN : N.IsSymm) :
    Matrix.trace (((1 / 2 : ℝ) • (M + Mᵀ)) * N) = Matrix.trace (M * N) := by
  classical
  have htrans : Matrix.trace (Mᵀ * N) = Matrix.trace (M * N) := by
    calc
      Matrix.trace (Mᵀ * N) = Matrix.trace ((Mᵀ * N)ᵀ) :=
        (Matrix.trace_transpose _).symm
      _ = Matrix.trace (Nᵀ * M) := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = Matrix.trace (N * M) := by rw [hN.eq]
      _ = Matrix.trace (M * N) := Matrix.trace_mul_comm N M
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, htrans]
  simp only [smul_eq_mul]
  ring

private theorem trace_comp_eq_trace_symmPart_comp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A H : E →L[ℝ] E) (hH : H.toLinearMap.IsSymmetric) :
    let S : E →L[ℝ] E := (1 / 2 : ℝ) • (A + A.adjoint)
    LinearMap.trace ℝ E (A.toLinearMap.comp H.toLinearMap) =
      LinearMap.trace ℝ E (S.toLinearMap.comp H.toLinearMap) := by
  intro S
  classical
  let b := stdOrthonormalBasis ℝ E
  let M : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap
  let N : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    LinearMap.toMatrix b.toBasis b.toBasis H.toLinearMap
  let SM : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    LinearMap.toMatrix b.toBasis b.toBasis S.toLinearMap
  have hN : N.IsSymm := by
    have h : N.IsHermitian := (LinearMap.isHermitian_toMatrix_iff b).mpr hH
    ext i j
    simpa only [Matrix.transpose_apply, star_trivial] using h.apply i j
  have hSlin : S.toLinearMap =
      (1 / 2 : ℝ) • (A.toLinearMap + A.toLinearMap.adjoint) := by
    ext v
    simp only [S, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_add,
      ContinuousLinearMap.adjoint_toLinearMap, LinearMap.smul_apply,
      LinearMap.add_apply]
  have hSM : SM = (1 / 2 : ℝ) • (M + Mᵀ) := by
    ext i j
    rw [show SM = LinearMap.toMatrix b.toBasis b.toBasis S.toLinearMap from rfl, hSlin]
    rw [map_smul, map_add, LinearMap.toMatrix_adjoint b b A.toLinearMap]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Matrix.conjTranspose_apply, star_trivial]
    ring
  have htraceA : LinearMap.trace ℝ E (A.toLinearMap.comp H.toLinearMap) =
      Matrix.trace (M * N) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
    change Matrix.trace (LinearMap.toMatrix b.toBasis b.toBasis
      (A.toLinearMap.comp H.toLinearMap)) = Matrix.trace (M * N)
    rw [LinearMap.toMatrix_comp (v₁ := b.toBasis) (v₂ := b.toBasis) (v₃ := b.toBasis)]
  have htraceS : LinearMap.trace ℝ E (S.toLinearMap.comp H.toLinearMap) =
      Matrix.trace (SM * N) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
    change Matrix.trace (LinearMap.toMatrix b.toBasis b.toBasis
      (S.toLinearMap.comp H.toLinearMap)) = Matrix.trace (SM * N)
    rw [LinearMap.toMatrix_comp (v₁ := b.toBasis) (v₂ := b.toBasis) (v₃ := b.toBasis)]
  rw [htraceA, htraceS, hSM, trace_symmPart_mul M N hN]


private theorem second_fderiv_nonpos_of_localMax
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hm : IsLocalMax f x) (v : E) :
    fderiv ℝ (fderiv ℝ f) x v v ≤ 0 := by
  have hh := secondDirectional_nonneg_of_localMin hf.neg hm.neg v
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : fderiv ℝ (fun q => fderiv ℝ f q v) x v = fderiv ℝ (fderiv ℝ f) x v v := by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  have hfn : (fun q => fderiv ℝ (fun y => -f y) q v) =
      fun q => -(fderiv ℝ f q v) := by
    funext q
    rw [fderiv_fun_neg]
    rfl
  rw [hfn, fderiv_fun_neg] at hh
  change 0 ≤ -(fderiv ℝ (fun q => fderiv ℝ f q v) x v) at hh
  rw [he] at hh
  linarith

theorem trace_hessian_nonpos_of_localMax
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hmax : IsLocalMax f x)
    {A : E →L[ℝ] E} (hA : ∀ v, 0 ≤ ⟪A v, v⟫_ℝ) :
    let H : E →L[ℝ] E :=
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x)
    LinearMap.trace ℝ E (A.toLinearMap.comp H.toLinearMap) ≤ 0 := by
  let B : E →L[ℝ] (E →L[ℝ] ℝ) := fderiv ℝ (fderiv ℝ f) x
  let H : E →L[ℝ] E := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp B
  change LinearMap.trace ℝ E (A.toLinearMap.comp H.toLinearMap) ≤ 0
  have hB_symm : ∀ v w, B v w = B w v := by
    intro v w
    have hf' : ∀ᶠ y in 𝓝 x, HasFDerivAt f (fderiv ℝ f y) y := by
      filter_upwards [hf.eventually (by norm_num)] with y hy
      exact (hy.differentiableAt (by norm_num)).hasFDerivAt
    have hx'' : HasFDerivAt (fderiv ℝ f) B x :=
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    exact second_derivative_symmetric_of_eventually hf' hx'' v w
  have hHinner : ∀ v w, ⟪H v, w⟫_ℝ = B v w := by
    intro v w
    change ⟪(InnerProductSpace.toDual ℝ E).symm (B v), w⟫_ℝ = B v w
    exact InnerProductSpace.toDual_symm_apply
  have hHsym : H.toLinearMap.IsSymmetric := by
    intro v w
    calc
      ⟪H v, w⟫_ℝ = B v w := hHinner v w
      _ = B w v := hB_symm v w
      _ = ⟪H w, v⟫_ℝ := (hHinner w v).symm
      _ = ⟪v, H w⟫_ℝ := real_inner_comm _ _
  have hHq : ∀ v, ⟪H v, v⟫_ℝ ≤ 0 := by
    intro v
    rw [hHinner v v]
    exact second_fderiv_nonpos_of_localMax hf hmax v
  let S : E →L[ℝ] E := (1 / 2 : ℝ) • (A + A.adjoint)
  have hSpos : S.toLinearMap.IsPositive := by
    rw [LinearMap.isPositive_iff]
    constructor
    · intro v w
      change ⟪((1 / 2 : ℝ) • (A + A.adjoint)) v, w⟫_ℝ =
        ⟪v, ((1 / 2 : ℝ) • (A + A.adjoint)) w⟫_ℝ
      simp only [smul_apply, add_apply, inner_smul_left, inner_smul_right,
        inner_add_left, inner_add_right, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_right, starRingEnd_apply, star_trivial]
      ring
    · intro v
      change 0 ≤ ⟪((1 / 2 : ℝ) • (A + A.adjoint)) v, v⟫_ℝ
      rw [smul_apply, add_apply, inner_smul_left, inner_add_left,
        ContinuousLinearMap.adjoint_inner_left]
      simp only [starRingEnd_apply, star_trivial]
      nlinarith [hA v, real_inner_comm (A v) v]
  have hSH := trace_comp_nonpos_of_isPositive_of_isSymmetric_of_quadratic_nonpos
    S H hSpos hHsym hHq
  rw [trace_comp_eq_trace_symmPart_comp A H hHsym]
  exact hSH


end DifferentialGeometry.Analysis
