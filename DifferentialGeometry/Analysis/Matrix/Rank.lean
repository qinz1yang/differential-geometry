module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Matrix

variable {K : Type*} [Field K]

theorem rank_eq_zero_iff {m n : Type*} [Fintype n]
    {A : Matrix m n K} :
    A.rank = 0 ↔ A = 0 := by
  classical
  constructor
  · intro h
    have hfin : Module.finrank K (LinearMap.range A.mulVecLin) = 0 := by
      simpa only [Matrix.rank] using h
    have hrange : LinearMap.range A.mulVecLin = ⊥ :=
      (Submodule.finrank_eq_zero (R := K)).mp hfin
    have hlin : A.mulVecLin = 0 := LinearMap.range_eq_bot.mp hrange
    ext i j
    have hcol : A.col j = 0 := by
      have hmul : A.mulVec (Pi.single j (1 : K)) = 0 := by
        rw [← Matrix.mulVecLin_apply]
        exact congrArg (fun L => L (Pi.single j (1 : K))) hlin
      simpa only [Matrix.mulVec_single_one] using hmul
    exact congrFun hcol i
  · intro h
    rw [h]
    exact Matrix.rank_zero

theorem rank_eq_card_iff_injective_mulVec {n : Type*} [Fintype n]
    {A : Matrix n n K} :
    A.rank = Fintype.card n ↔ Function.Injective A.mulVec := by
  rw [← Matrix.coe_mulVecLin]
  constructor
  · intro h
    rw [← LinearMap.ker_eq_bot]
    apply (Submodule.finrank_eq_zero (R := K)).mp
    have hdim := A.mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.rank] at h
    rw [h, Module.finrank_pi] at hdim
    omega
  · intro h
    have hker : Module.finrank K (LinearMap.ker A.mulVecLin) = 0 := by
      rw [Submodule.finrank_eq_zero]
      exact LinearMap.ker_eq_bot.mpr h
    rw [Matrix.rank]
    have hdim := A.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, hker, add_zero] at hdim
    exact hdim

theorem adjugate_eq_zero_of_rank_lt {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hrank : A.rank < n) :
    A.adjugate = 0 := by
  ext i j
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hminor : (A.submatrix j.succAbove i.succAbove).det = 0 := by
    by_contra hdet
    have heq := Matrix.rank_of_det_ne_zero hdet
    have hle := Matrix.rank_submatrix_le A j.succAbove i.succAbove
    rw [heq, Fintype.card_fin] at hle
    omega
  rw [hminor, mul_zero]
  rfl

end Matrix
