module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.InnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def twoJacobianOf (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v w : V) : ℝ :=
  Real.sqrt (g v v * g w w - g v w ^ 2)

theorem twoJacobianOf_eq_abs_det_mul
    {g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hg : ∀ v w, g v w = g w v)
    (b : Module.Basis (Fin 2) ℝ V) (v w : V) :
    twoJacobianOf g v w =
      |b.repr v 0 * b.repr w 1 - b.repr v 1 * b.repr w 0| *
        twoJacobianOf g (b 0) (b 1) := by
  let a : ℝ := b.repr v 0
  let c : ℝ := b.repr v 1
  let d : ℝ := b.repr w 0
  let e : ℝ := b.repr w 1
  let A : ℝ := g (b 0) (b 0)
  let B : ℝ := g (b 0) (b 1)
  let C : ℝ := g (b 1) (b 1)
  have hv : v = a • b 0 + c • b 1 := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [Fin.sum_univ_two]
    rfl
  have hw : w = d • b 0 + e • b 1 := by
    conv_lhs => rw [← b.sum_repr w]
    simp only [Fin.sum_univ_two]
    rfl
  have hvv : g v v = a ^ 2 * A + 2 * a * c * B + c ^ 2 * C := by
    rw [hv]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    rw [hg (b 1) (b 0)]
    ring
  have hww : g w w = d ^ 2 * A + 2 * d * e * B + e ^ 2 * C := by
    rw [hw]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    rw [hg (b 1) (b 0)]
    ring
  have hvw : g v w =
      a * d * A + (a * e + c * d) * B + c * e * C := by
    rw [hv, hw]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    rw [hg (b 1) (b 0)]
    ring
  have hdet : g v v * g w w - g v w ^ 2 =
      (a * e - c * d) ^ 2 * (A * C - B ^ 2) := by
    rw [hvv, hww, hvw]
    ring
  rw [twoJacobianOf, hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rfl

theorem tangentTwoJacobian_eq_mul_of_orthonormalBasis
    (g₀ g₁ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hg₁symm : ∀ v w, g₁ v w = g₁ w v)
    (b : Module.Basis (Fin 2) ℝ V)
    (hb : ∀ i j, g₀ (b i) (b j) = if i = j then 1 else 0)
    (v w : V) :
    twoJacobianOf g₁ v w = twoJacobianOf g₀ v w * twoJacobianOf g₁ (b 0) (b 1) := by
  classical
  have hsymm₀ : ∀ v w, g₀ v w = g₀ w v := by
    intro v w
    have hv : v = b.repr v 0 • b 0 + b.repr v 1 • b 1 := by
      conv_lhs => rw [← b.sum_repr v]
      simp only [Fin.sum_univ_two]
    have hw : w = b.repr w 0 • b 0 + b.repr w 1 • b 1 := by
      conv_lhs => rw [← b.sum_repr w]
      simp only [Fin.sum_univ_two]
    rw [hv, hw]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    rw [hb 0 0, hb 0 1, hb 1 0, hb 1 1]
    norm_num
    ring
  have hgeneral := twoJacobianOf_eq_abs_det_mul hg₁symm b v w
  have hzero := twoJacobianOf_eq_abs_det_mul hsymm₀ b v w
  have hbase₀ : twoJacobianOf g₀ (b 0) (b 1) = 1 := by
    simp [twoJacobianOf, hb]
  have hdet₀ : twoJacobianOf g₀ v w =
      |b.repr v 0 * b.repr w 1 - b.repr v 1 * b.repr w 0| := by
    rw [hzero, hbase₀, mul_one]
  rw [hgeneral, hdet₀]

end DifferentialGeometry.Analysis.InnerProductSpace

end
