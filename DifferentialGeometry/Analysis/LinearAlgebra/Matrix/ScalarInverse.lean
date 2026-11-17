module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]

theorem inv_smul_field (G : Matrix ι ι 𝕜) (c : 𝕜) :
    (c • G)⁻¹ = c⁻¹ • G⁻¹ := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  by_cases hG : IsUnit G.det
  · let : Invertible c := invertibleOfNonzero hc
    simpa only [invOf_eq_inv] using Matrix.inv_smul G c hG
  · have hscaled : ¬IsUnit (c • G).det := by
      intro hs
      apply hG
      rw [Matrix.det_smul] at hs
      exact isUnit_of_mul_isUnit_right hs
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hscaled,
      Matrix.nonsing_inv_apply_not_isUnit _ hG, smul_zero]


variable {Idx : Type*} [Fintype Idx]

theorem mul_right_inverse_vec_apply
    [DecidableEq Idx]
    (metric gInv : Idx -> Idx -> Real)
    (hright : forall a b : Idx,
      (∑ k : Idx, metric a k * gInv k b) = (if a = b then 1 else 0))
    (v : Idx -> Real) (i : Idx) :
    (∑ j : Idx, metric i j * (∑ k : Idx, gInv j k * v k)) = v i := by
  classical
  calc
    (∑ j : Idx, metric i j * (∑ k : Idx, gInv j k * v k))
        = ∑ j : Idx, ∑ k : Idx, metric i j * (gInv j k * v k) := by
            simp [Finset.mul_sum]
    _ = ∑ k : Idx, ∑ j : Idx, metric i j * (gInv j k * v k) := by
            rw [Finset.sum_comm]
    _ = ∑ k : Idx, (∑ j : Idx, metric i j * gInv j k) * v k := by
            refine Finset.sum_congr rfl fun k _hk => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _hj => ?_
            ring
    _ = ∑ k : Idx, (if i = k then 1 else 0) * v k := by
            refine Finset.sum_congr rfl fun k _hk => ?_
            rw [hright i k]
    _ = v i := by
            simp

theorem left_inverse_mul_vec_apply
    [DecidableEq Idx]
    (metric gInv : Idx -> Idx -> Real)
    (hleft : forall a b : Idx,
      (∑ k : Idx, gInv a k * metric k b) = (if a = b then 1 else 0))
    (v : Idx -> Real) (i : Idx) :
    (∑ j : Idx, gInv i j * (∑ k : Idx, metric j k * v k)) = v i := by
  classical
  calc
    (∑ j : Idx, gInv i j * (∑ k : Idx, metric j k * v k))
        = ∑ j : Idx, ∑ k : Idx, gInv i j * (metric j k * v k) := by
            simp [Finset.mul_sum]
    _ = ∑ k : Idx, ∑ j : Idx, gInv i j * (metric j k * v k) := by
            rw [Finset.sum_comm]
    _ = ∑ k : Idx, (∑ j : Idx, gInv i j * metric j k) * v k := by
            refine Finset.sum_congr rfl fun k _hk => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _hj => ?_
            ring
    _ = ∑ k : Idx, (if i = k then 1 else 0) * v k := by
            refine Finset.sum_congr rfl fun k _hk => ?_
            rw [hleft i k]
    _ = v i := by
            simp

end Matrix
