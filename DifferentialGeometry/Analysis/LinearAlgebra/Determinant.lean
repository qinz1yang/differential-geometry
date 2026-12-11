module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.Module.Determinant
public import DifferentialGeometry.Analysis.LinearAlgebra.ComplexDeterminant

public section

section DeterminantBody

noncomputable section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem abs_det_le_factorial_mul_norm_pow_finrank
    (L : E →L[ℝ] E) :
    |LinearMap.det (L : E →ₗ[ℝ] E)| ≤
      ((Module.finrank ℝ E).factorial : ℝ) * ‖L‖ ^ (Module.finrank ℝ E) := by
  classical
  set n : ℕ := Module.finrank ℝ E with hn
  set e : OrthonormalBasis (Fin n) ℝ E := stdOrthonormalBasis ℝ E with he
  set b : Module.Basis (Fin n) ℝ E := e.toBasis with hb
  set M : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix b b (L : E →ₗ[ℝ] E) with hM
  have hopNorm_nonneg : (0 : ℝ) ≤ ‖L‖ := norm_nonneg _
  have entry_bound : ∀ i j : Fin n, |M i j| ≤ ‖L‖ := by
    intro i j
    have hMij : M i j = ⟪e i, L (e j)⟫_ℝ := by
      simp [hM, hb, LinearMap.toMatrix_apply,
        OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply]
    rw [hMij]
    have hCS : |⟪e i, L (e j)⟫_ℝ| ≤ ‖e i‖ * ‖L (e j)‖ :=
      abs_real_inner_le_norm (e i) (L (e j))
    have hei : ‖e i‖ = 1 := e.norm_eq_one i
    have hLej : ‖L (e j)‖ ≤ ‖L‖ * ‖e j‖ := L.le_opNorm (e j)
    have hej : ‖e j‖ = 1 := e.norm_eq_one j
    calc |⟪e i, L (e j)⟫_ℝ|
        ≤ ‖e i‖ * ‖L (e j)‖ := hCS
      _ = ‖L (e j)‖ := by rw [hei, one_mul]
      _ ≤ ‖L‖ * ‖e j‖ := hLej
      _ = ‖L‖ := by rw [hej, mul_one]
  have hdet :
      AbsoluteValue.abs (M.det) ≤
        (Fintype.card (Fin n)).factorial • ‖L‖ ^ Fintype.card (Fin n) :=
    Matrix.det_le (abv := AbsoluteValue.abs) (x := ‖L‖) entry_bound
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hMdet : M.det = LinearMap.det (L : E →ₗ[ℝ] E) := by
    simp [hM, hb, LinearMap.det_toMatrix]
  have h1 :
      |LinearMap.det (L : E →ₗ[ℝ] E)| ≤
        (Fintype.card (Fin n)).factorial • ‖L‖ ^ Fintype.card (Fin n) := by
    have := hdet
    rw [AbsoluteValue.abs_apply, hMdet] at this
    exact this
  have h2 :
      (Fintype.card (Fin n)).factorial • ‖L‖ ^ Fintype.card (Fin n) =
        ((n.factorial : ℕ) : ℝ) * ‖L‖ ^ n := by
    rw [hcard, nsmul_eq_mul]
  calc |LinearMap.det (L : E →ₗ[ℝ] E)|
      ≤ (Fintype.card (Fin n)).factorial • ‖L‖ ^ Fintype.card (Fin n) := h1
    _ = ((n.factorial : ℕ) : ℝ) * ‖L‖ ^ n := h2
    _ = (n.factorial : ℝ) * ‖L‖ ^ n := by norm_cast

end ContinuousLinearMap

end

end DeterminantBody

noncomputable section
open Module
open scoped RealInnerProductSpace

namespace DifferentialGeometry

theorem sign_det_comp_eq_sign_det_frame
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [AddCommGroup W] [Module ℝ W] {n : ℕ}
    (bV : OrthonormalBasis (Option (Fin n)) ℝ V) (bW : Basis (Fin n) ℝ W)
    (w : V) (L : V →ₗ[ℝ] W) (Φ : W →ₗ[ℝ] V) (hw : w ≠ 0)
    (hLw : L w = 0) (horth : ∀ z, inner ℝ w (Φ z) = 0)
    (hpos : 0 < (Matrix.of fun i j : Option (Fin n) =>
      match j with
      | none => bV.repr w i
      | some m => bV.repr (Φ (bW m)) i).det) :
    SignType.sign (LinearMap.det (L.comp Φ)) =
      SignType.sign (Matrix.of fun i j : Option (Fin n) =>
        match i with
        | none => bV.repr w j
        | some p => bW.repr (L (bV j)) p).det := by
  classical
  let B : Matrix (Option (Fin n)) (Option (Fin n)) ℝ :=
    Matrix.of fun i j : Option (Fin n) =>
      match j with
      | none => bV.repr w i
      | some m => bV.repr (Φ (bW m)) i
  let A : Matrix (Option (Fin n)) (Option (Fin n)) ℝ :=
    Matrix.of fun i j : Option (Fin n) =>
      match i with
      | none => bV.repr w j
      | some p => bW.repr (L (bV j)) p
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix bW bW (L.comp Φ)
  have hBpos : 0 < B.det := hpos
  have hcoord : ∀ x y : V, inner ℝ x y = ∑ j, bV.repr x j * bV.repr y j := by
    intro x y
    rw [← bV.sum_inner_mul_inner x y]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bV.repr_apply_apply x j, bV.repr_apply_apply y j, real_inner_comm x (bV j)]
  have hAB_none_none : (A * B) none none = ‖w‖ ^ 2 := by
    rw [Matrix.mul_apply]
    calc
      ∑ j, A none j * B j none = ∑ j, bV.repr w j * bV.repr w j := by
        simp [A, B]
      _ = inner ℝ w w := (hcoord w w).symm
      _ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  have hAB_none_some : ∀ m : Fin n, (A * B) none (some m) = 0 := by
    intro m
    rw [Matrix.mul_apply]
    calc
      ∑ j, A none j * B j (some m) =
          ∑ j, bV.repr w j * bV.repr (Φ (bW m)) j := by
        simp [A, B]
      _ = inner ℝ w (Φ (bW m)) := (hcoord w (Φ (bW m))).symm
      _ = 0 := horth (bW m)
  have hAB_some_none : ∀ p : Fin n, (A * B) (some p) none = 0 := by
    intro p
    rw [Matrix.mul_apply]
    have hm := congrFun (LinearMap.toMatrix_mulVec_repr bV.toBasis bW L w) p
    have hsum : (∑ j, bW.repr (L (bV j)) p * bV.repr w j) = 0 := by
      simpa [Matrix.mulVec, dotProduct, LinearMap.toMatrix_apply, hLw] using hm
    simpa [A, B] using hsum
  have hAB_some_some : ∀ p m : Fin n,
      (A * B) (some p) (some m) = bW.repr (L (Φ (bW m))) p := by
    intro p m
    rw [Matrix.mul_apply]
    have hm := congrFun
      (LinearMap.toMatrix_mulVec_repr bV.toBasis bW L (Φ (bW m))) p
    simpa [Matrix.mulVec, dotProduct, LinearMap.toMatrix_apply, A, B] using hm
  let e : Fin (n + 1) ≃ Option (Fin n) := finSuccEquiv n
  let A' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := A.submatrix e e
  let B' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := B.submatrix e e
  have hAB' : (A * B).submatrix e e = A' * B' := by
    simp [A', B', Matrix.submatrix_mul_equiv]
  have hAB0' : ∀ p : Fin n, (A' * B') p.succ 0 = 0 := by
    intro p
    simpa [A', B', e] using hAB_some_none p
  have hAB00' : (A' * B') 0 0 = ‖w‖ ^ 2 := by
    simpa [A', B', e] using hAB_none_none
  have hABss' : ∀ p m : Fin n, (A' * B') p.succ m.succ = M p m := by
    intro p m
    simpa [A', B', M, e, LinearMap.toMatrix_apply] using hAB_some_some p m
  have hdetAB' : (A' * B').det = ‖w‖ ^ 2 * M.det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp only [hAB0', mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hAB00']
    rw [Fin.val_zero, pow_zero, one_mul]
    congr 1
    apply congrArg Matrix.det
    ext p m
    simpa using hABss' p m
  have hdetAB : (A * B).det = ‖w‖ ^ 2 * M.det := by
    rw [← Matrix.det_submatrix_equiv_self e (A * B), hAB', hdetAB']
  have hw2 : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw) 2
  have hsign : SignType.sign A.det = SignType.sign M.det := by
    have hs := congrArg SignType.sign hdetAB
    rw [Matrix.det_mul, sign_mul, sign_mul, sign_pos hBpos, sign_pos hw2] at hs
    simpa using hs
  have hMdet : M.det = LinearMap.det (L.comp Φ) := by simp [M]
  change SignType.sign (LinearMap.det (L.comp Φ)) = SignType.sign A.det
  rw [← hMdet]
  exact hsign.symm

namespace Analysis

open Complex

theorem det_trans_symm_eq_one {A₀ A₁ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hA : LinearMap.det A₀.toLinearMap = LinearMap.det A₁.toLinearMap) :
    LinearMap.det (A₁.trans A₀.symm).toLinearMap = 1 := by
  have e : (A₁.trans A₀.symm).toLinearMap = A₀.symm.toLinearMap ∘ₗ A₁.toLinearMap := rfl
  have e' : A₀.symm.toLinearMap ∘ₗ A₀.toLinearMap = LinearMap.id := by
    ext x
    simp
  rw [e, LinearMap.det_comp, ← hA, ← LinearMap.det_comp, e', LinearMap.det_id]

theorem det_neg_conj_comp (A : ℂ →L[ℝ] ℂ) :
    ((-(conjCLE : ℂ →L[ℝ] ℂ)).comp (A.comp (-(conjCLE : ℂ →L[ℝ] ℂ)))).det = A.det := by
  have hdet : LinearMap.det ((-(conjCLE : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = -1 := by
    rw [Analysis.LinearAlgebra.complex_linearMap_det]
    simp
  simp only [ContinuousLinearMap.det]
  change LinearMap.det (((-(conjCLE : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ∘ₗ
    ((A : ℂ →ₗ[ℝ] ℂ) ∘ₗ ((-(conjCLE : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ))) = _
  rw [LinearMap.det_comp, LinearMap.det_comp, hdet]
  ring

end Analysis

end DifferentialGeometry
