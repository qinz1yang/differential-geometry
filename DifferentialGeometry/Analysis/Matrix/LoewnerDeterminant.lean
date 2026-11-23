module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Analysis.Matrix.LDL

@[expose] public section

section SpectrumBody


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Matrix

open scoped BigOperators

theorem trace_mul_self_eq_sum_sq_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    Matrix.trace (A * A) = ∑ i : n, hA.eigenvalues i ^ 2 := by
  classical
  set U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ) with hU
  set D : Matrix n n ℝ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) with hD
  have hUs : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * D * star U := by
    conv_lhs => rw [hA.spectral_theorem]
    simp [hU, hD]
  calc Matrix.trace (A * A)
      = Matrix.trace ((U * D * star U) * (U * D * star U)) := by rw [← hspec]
    _ = Matrix.trace (U * (D * D) * star U) := by
        congr 1
        simp only [mul_assoc]
        rw [← mul_assoc (star U) U, hUs, one_mul]
    _ = Matrix.trace (D * D * (star U * U)) := by
        rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc]
    _ = Matrix.trace (D * D) := by rw [hUs, mul_one]
    _ = ∑ i : n, hA.eigenvalues i ^ 2 := by
        rw [hD, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [sq]

theorem sum_mul_self_eq_sum_sq_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ∑ p : n, ∑ q : n, A p q * A p q = ∑ i : n, hA.eigenvalues i ^ 2 := by
  have hsymm : ∀ p q : n, A q p = A p q := by
    intro p q
    have h := congrFun (congrFun hA q) p
    simpa [Matrix.conjTranspose_apply] using h.symm
  have htr : Matrix.trace (A * A) = ∑ p : n, ∑ q : n, A p q * A p q := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hsymm p q]
  rw [← htr, trace_mul_self_eq_sum_sq_eigenvalues hA]

end DifferentialGeometry.Analysis.Matrix

end

end SpectrumBody


set_option autoImplicit false

noncomputable section

open Matrix
open scoped Matrix MatrixOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_le_one_of_posSemidef_of_dotProduct_le_self {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hray : ∀ x : ι → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ x) :
    A.det ≤ 1 := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues]
  refine Finset.prod_le_one₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · exact_mod_cast hA.eigenvalues_nonneg i
  · have hle : hA.isHermitian.eigenvalues i ≤ 1 := by
      rw [hA.isHermitian.eigenvalues_eq i]
      set v := hA.isHermitian.eigenvectorBasis i
      have hv : ‖v‖ = 1 := hA.isHermitian.eigenvectorBasis.norm_eq_one i
      have hnorm : (⇑v : ι → ℝ) ⬝ᵥ ⇑v = 1 := by
        have h1 := EuclideanSpace.inner_eq_star_dotProduct (𝕜 := ℝ) v v
        rw [star_trivial] at h1
        have h2 : (⇑v : ι → ℝ) ⬝ᵥ ⇑v = ‖v‖ ^ 2 := by
          rw [← h1]
          exact real_inner_self_eq_norm_sq v
        rw [h2, hv, one_pow]
      simp only [star_trivial, RCLike.re_to_real]
      exact (hray ⇑v).trans hnorm.le
    exact_mod_cast hle

theorem det_le_det_of_posDef_of_dotProduct_le {A B : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hB : B.PosDef) (hAB : ∀ x : ι → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) :
    A.det ≤ B.det := by
  have quad_symm : ∀ (S : Matrix ι ι ℝ), Sᵀ = S → ∀ x z : ι → ℝ,
      x ⬝ᵥ (S *ᵥ z) = (S *ᵥ x) ⬝ᵥ z := by
    intro S hS x z
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS]
  set P := CFC.sqrt B with hP_def
  have hP_nonneg : (0 : Matrix ι ι ℝ) ≤ P := by
    rw [hP_def]
    exact CFC.sqrt_nonneg B
  have hP_psd : P.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hP_nonneg
  have hP_herm : Pᴴ = P := hP_psd.isHermitian
  have hPsymm : Pᵀ = P := by
    ext i j
    simpa [Matrix.transpose_apply, star_trivial] using hP_psd.isHermitian.apply i j
  have hPP : P * P = B := by
    rw [hP_def]
    exact CFC.sqrt_mul_sqrt_self B (Matrix.nonneg_iff_posSemidef.mpr hB.posSemidef)
  have hdetB_pos : 0 < B.det := hB.det_pos
  have hdetPP : P.det * P.det = B.det := by rw [← Matrix.det_mul, hPP]
  have hdetP_ne : P.det ≠ 0 := fun h0 ↦
    hdetB_pos.ne' (by rw [← hdetPP, h0, zero_mul])
  have hdetP_unit : IsUnit P.det := isUnit_iff_ne_zero.mpr hdetP_ne
  have hPinv_r : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hdetP_unit
  have hPinv_l : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hdetP_unit
  have hPinvsymm : (P⁻¹)ᵀ = P⁻¹ := by rw [Matrix.transpose_nonsing_inv, hPsymm]
  have hC_psd : (P⁻¹ * A * P⁻¹).PosSemidef := by
    have h := hA.conjTranspose_mul_mul_same P⁻¹
    rwa [Matrix.conjTranspose_nonsing_inv, hP_herm] at h
  have hC_ray : ∀ x : ι → ℝ, x ⬝ᵥ ((P⁻¹ * A * P⁻¹) *ᵥ x) ≤ x ⬝ᵥ x := by
    intro x
    have hPw : P *ᵥ (P⁻¹ *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, hPinv_r, Matrix.one_mulVec]
    have e1 : x ⬝ᵥ ((P⁻¹ * A * P⁻¹) *ᵥ x) = (P⁻¹ *ᵥ x) ⬝ᵥ (A *ᵥ (P⁻¹ *ᵥ x)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact quad_symm P⁻¹ hPinvsymm x (A *ᵥ (P⁻¹ *ᵥ x))
    have e3 : (P⁻¹ *ᵥ x) ⬝ᵥ (B *ᵥ (P⁻¹ *ᵥ x)) = x ⬝ᵥ x := by
      rw [← hPP, ← Matrix.mulVec_mulVec,
        quad_symm P hPsymm (P⁻¹ *ᵥ x) (P *ᵥ (P⁻¹ *ᵥ x)), hPw]
    calc x ⬝ᵥ ((P⁻¹ * A * P⁻¹) *ᵥ x) = (P⁻¹ *ᵥ x) ⬝ᵥ (A *ᵥ (P⁻¹ *ᵥ x)) := e1
      _ ≤ (P⁻¹ *ᵥ x) ⬝ᵥ (B *ᵥ (P⁻¹ *ᵥ x)) := hAB (P⁻¹ *ᵥ x)
      _ = x ⬝ᵥ x := e3
  have hdetC : (P⁻¹ * A * P⁻¹).det ≤ 1 :=
    det_le_one_of_posSemidef_of_dotProduct_le_self hC_psd hC_ray
  have hACM : P * (P⁻¹ * A * P⁻¹) * P = A := by
    rw [show P * (P⁻¹ * A * P⁻¹) * P = (P * P⁻¹) * A * (P⁻¹ * P) by simp only [mul_assoc]]
    rw [hPinv_r, hPinv_l, one_mul, mul_one]
  have hdetA : A.det = B.det * (P⁻¹ * A * P⁻¹).det := by
    have hcongr := congrArg Matrix.det hACM
    rw [Matrix.det_mul, Matrix.det_mul] at hcongr
    rw [← hcongr, ← hdetPP]
    ring
  rw [hdetA]
  exact mul_le_of_le_one_right hdetB_pos.le hdetC

theorem det_le_det_of_posSemidef_of_dotProduct_le {A B : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hAB : ∀ x : ι → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) :
    A.det ≤ B.det := by
  by_cases hBd : B.PosDef
  · exact det_le_det_of_posDef_of_dotProduct_le hA hBd hAB
  · have hex : ∃ x : ι → ℝ, x ≠ 0 ∧ x ⬝ᵥ (B *ᵥ x) ≤ 0 := by
      by_contra hne
      push Not at hne
      refine hBd (Matrix.PosDef.of_dotProduct_mulVec_pos hB.isHermitian fun x hx => ?_)
      simpa [star_trivial] using hne x hx
    obtain ⟨x, hx0, hxB⟩ := hex
    have hA0 : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by simpa [star_trivial] using hA.dotProduct_mulVec_nonneg x
    have hAx : A *ᵥ x = 0 := by
      have h : star x ⬝ᵥ A *ᵥ x = 0 := by
        rw [star_trivial]
        exact le_antisymm ((hAB x).trans hxB) hA0
      exact hA.dotProduct_mulVec_zero_iff.mp h
    have hdetA : A.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hx0, hAx⟩
    rw [hdetA]
    exact hB.det_nonneg
theorem det_le_prod_diag_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) : A.det ≤ ∏ i, A i i := by
  by_cases hdet : A.det = 0
  · rw [hdet]
    exact Finset.prod_nonneg fun i _ => hA.diag_nonneg
  · have hpos : A.PosDef := (hA.posDef_iff_det_ne_zero).mpr hdet
    let L := LDL.lower hpos
    let B := L * Matrix.diagonal (fun i => Real.sqrt ((LDL.diag hpos) i i))
    have hDpos : (LDL.diag hpos).PosDef := by
      rw [LDL.diag_eq_lowerInv_conj hpos]
      exact hpos.mul_mul_conjTranspose_same
        (Matrix.vecMul_injective_of_invertible (LDL.lowerInv hpos))
    have hdiag : ∀ i, 0 ≤ (LDL.diag hpos) i i := fun i => (hDpos.diag_pos (i := i)).le
    have htriL : L.IsLowerTriangular := LDL.isLowerTriangular_lower hpos
    have htriD : (Matrix.diagonal (fun i => Real.sqrt ((LDL.diag hpos) i i))).IsLowerTriangular := by
      intro i j hij
      rw [Matrix.diagonal_apply_ne]
      exact ne_of_lt (by simpa using hij)
    have htriB : B.IsLowerTriangular := htriL.mul htriD
    have hBdet : B.det = ∏ i, B i i := Matrix.det_of_isLowerTriangular B htriB
    have hBB : B * Bᴴ = A := by
      calc
        B * Bᴴ = L * Matrix.diagonal (fun i => Real.sqrt ((LDL.diag hpos) i i)) *
            (Matrix.diagonal (fun i => Real.sqrt ((LDL.diag hpos) i i)) * Lᴴ) := by
          simp only [B, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, star_trivial,
            Matrix.mul_assoc]
        _ = L * (Matrix.diagonal (fun i => Real.sqrt ((LDL.diag hpos) i i)) *
            Matrix.diagonal (fun i => Real.sqrt ((LDL.diag hpos) i i))) * Lᴴ := by
          simp only [Matrix.mul_assoc]
        _ = L * LDL.diag hpos * Lᴴ := by
          congr 2
          ext i j
          by_cases hij : i = j
          · subst j
            rw [Matrix.mul_apply, Finset.sum_eq_single i]
            · simpa only [LDL.diag, Matrix.diagonal_apply_eq, pow_two] using
                Real.sq_sqrt (hdiag i)
            · intro b _ hb
              simp only [Matrix.diagonal_apply_ne _ hb, mul_zero]
            · intro hi
              exact (hi (Finset.mem_univ i)).elim
          · rw [show (LDL.diag hpos) i j = 0 by
              simp only [LDL.diag, Matrix.diagonal_apply_ne _ hij]]
            rw [Matrix.mul_apply]
            apply Finset.sum_eq_zero
            intro k _
            by_cases hki : k = i
            · subst k
              simp only [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ hij, mul_zero]
            · simp only [Matrix.diagonal_apply_ne _ (Ne.symm hki), zero_mul]
        _ = A := by
          change LDL.lower hpos * LDL.diag hpos *
            (LDL.lower hpos)ᴴ = A
          exact LDL.lower_conj_diag hpos
    have hdetA : A.det = B.det * B.det := by
      rw [← hBB, Matrix.det_mul, Matrix.det_conjTranspose, star_trivial]
    rw [hdetA, hBdet, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => mul_self_nonneg _) fun i _ => ?_
    have hrow : A i i = ∑ j, B i j * B i j := by
      rw [← hBB]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
    rw [hrow]
    have hmem : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
    have hnonneg : ∀ j, 0 ≤ B i j * B i j := fun j => mul_self_nonneg _
    simpa only [pow_two] using Finset.single_le_sum (fun j _ => hnonneg j) hmem

theorem sqrt_det_le_prod_diag_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) :
    Real.sqrt A.det ≤ ∏ i, Real.sqrt (A i i) := by
  rw [← Real.sqrt_prod (s := Finset.univ) (fun i _ => hA.diag_nonneg (i := i))]
  exact Real.sqrt_le_sqrt (det_le_prod_diag_of_posSemidef hA)


end Matrix

namespace LinearMap.BilinForm

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι]

theorem posSemidef_toMatrix (b : Module.Basis ι ℝ V) (B : LinearMap.BilinForm ℝ V)
    (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, 0 ≤ B v v) :
    (toMatrix b B).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [toMatrix_apply, star_trivial]
    exact hsymm _ _
  · rw [star_trivial, dotProduct_toMatrix_mulVec]
    exact hpos _

theorem det_toMatrix_le_det_toMatrix (b : Module.Basis ι ℝ V) {B₁ B₂ : LinearMap.BilinForm ℝ V}
    (hsymm₁ : ∀ v w, B₁ v w = B₁ w v) (hsymm₂ : ∀ v w, B₂ v w = B₂ w v)
    (hpos₁ : ∀ v, 0 ≤ B₁ v v) (hle : ∀ v, B₁ v v ≤ B₂ v v) :
    (toMatrix b B₁).det ≤ (toMatrix b B₂).det := by
  refine Matrix.det_le_det_of_posSemidef_of_dotProduct_le (posSemidef_toMatrix b B₁ hsymm₁ hpos₁)
    (posSemidef_toMatrix b B₂ hsymm₂ fun v => (hpos₁ v).trans (hle v)) fun x => ?_
  rw [dotProduct_toMatrix_mulVec, dotProduct_toMatrix_mulVec]
  exact hle _
theorem sqrt_det_gram_le_prod {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (B : LinearMap.BilinForm ℝ V) (hBsym : ∀ v w, B v w = B w v)
    (hBpos : ∀ v, 0 ≤ B v v) (v : Fin n → V) :
    Real.sqrt (Matrix.det (Matrix.of (fun i j => B (v i) (v j)))) ≤
      ∏ i, Real.sqrt (B (v i) (v i)) := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => B (v i) (v j))
  have hA : A.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext i j
      simp only [A, Matrix.of_apply]
      exact hBsym _ _
    · intro x
      rw [star_trivial]
      have hquad : x ⬝ᵥ (A *ᵥ x) =
          B (∑ i, x i • v i) (∑ j, x j • v j) := by
        simp only [A, dotProduct, Matrix.mulVec_apply, Matrix.row_apply, Matrix.of_apply]
        rw [show B (∑ i, x i • v i) = ∑ i, x i • B (v i) by
          simp only [map_sum, map_smul]]
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hBsym (v i) (v j)]
        ring
      rw [hquad]
      exact hBpos _
  simpa only [A, Matrix.of_apply] using sqrt_det_le_prod_diag_of_posSemidef hA


end LinearMap.BilinForm
