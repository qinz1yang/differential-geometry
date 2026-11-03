module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import DifferentialGeometry.Analysis.InnerProductSpace.HilbertSchmidt
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace DifferentialGeometry.Analysis.InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def continuousBilinearToLinear (G : V →L[ℝ] V →L[ℝ] ℝ) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  { toFun := fun x => (G x).toLinearMap
    map_add' := by
      intro x y
      ext z
      exact congrArg (fun L : V →L[ℝ] ℝ => L z) (map_add G x y)
    map_smul' := by
      intro r x
      ext z
      exact congrArg (fun L : V →L[ℝ] ℝ => L z) (map_smul G r x) }

private theorem bilin_expand_linear
    (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
    (x y : V) (cx cy : Fin (Module.finrank ℝ V) → ℝ)
    (hx : x = ∑ k, cx k • b k) (hy : y = ∑ k, cy k • b k) :
    A x y = ∑ k, ∑ l, (cx k * cy l) * A (b k) (b l) := by
  classical
  subst hx
  subst hy
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

private theorem sum_orthonormal_bilin_eq_gram
    (G : V →L[ℝ] V →L[ℝ] ℝ)
    (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
    (e : Fin (Module.finrank ℝ V) → V)
    (he : ∀ i j, G (e i) (e j) = if i = j then (1 : ℝ) else 0) :
    (∑ i, A (e i) (e i)) =
      ∑ k, ∑ l,
        (Matrix.of (fun k l => G (b k) (b l)))⁻¹ k l * A (b k) (b l) := by
  classical
  let Glin := continuousBilinearToLinear G
  let P : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
    Matrix.of fun i k => b.repr (e i) k
  let Gmat : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
    Matrix.of fun k l => G (b k) (b l)
  have hdecomp (i : Fin (Module.finrank ℝ V)) : e i = ∑ k, P i k • b k := by
    simp [P]
  have hPGP : P * Gmat * P.transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    rw [show (∑ k, (P * Gmat) i k * P.transpose k j) =
        ∑ k, ∑ l, P i l * Gmat l k * P j k from by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]]
    rw [show (1 : Matrix (Fin (Module.finrank ℝ V))
        (Fin (Module.finrank ℝ V)) ℝ) i j = (if i = j then (1 : ℝ) else 0) from by
      rw [Matrix.one_apply]]
    rw [← he i j]
    rw [show G (e i) (e j) = ∑ k, ∑ l, P i k * P j l * G (b k) (b l) from by
      change Glin (e i) (e j) =
        ∑ k, ∑ l, P i k * P j l * Glin (b k) (b l)
      exact bilin_expand_linear Glin b (e i) (e j) (fun k => P i k) (fun l => P j l)
        (hdecomp i) (hdecomp j)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp [Gmat]
    ring
  have hPGP_right : P * (Gmat * P.transpose) = 1 := by
    rw [← Matrix.mul_assoc]
    exact hPGP
  have hleft : (Gmat * P.transpose) * P = 1 := (mul_eq_one_comm).mp hPGP_right
  rw [Matrix.mul_assoc] at hleft
  have hPtP : P.transpose * P = Gmat⁻¹ :=
    (Matrix.inv_eq_right_inv hleft).symm
  have hcoef (k l : Fin (Module.finrank ℝ V)) :
      (∑ i, P i k * P i l) = Gmat⁻¹ k l := by
    have := congrArg (fun M => M k l) hPtP
    rw [Matrix.mul_apply] at this
    rw [show (∑ i, P.transpose k i * P i l) = ∑ i, P i k * P i l from
      Finset.sum_congr rfl (fun i _ => by rw [Matrix.transpose_apply])] at this
    exact this
  have hee : (∑ i, A (e i) (e i)) =
      ∑ i, ∑ k, ∑ l, (P i k * P i l) * A (b k) (b l) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact bilin_expand_linear A b (e i) (e i) (fun k => P i k) (fun k => P i k)
      (hdecomp i) (hdecomp i)
  rw [hee, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [← Finset.sum_mul, hcoef]

private def innerPairAt (K D : V →L[ℝ] V →L[ℝ] ℝ) (x : V) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun y z => K x y * D x z)
    (by
      intro y₁ y₂ z
      rw [map_add, add_mul])
    (by
      intro r y z
      simp [map_smul, smul_eq_mul, mul_assoc])
    (by
      intro y z₁ z₂
      rw [map_add, mul_add])
    (by
      intro r y z
      simp [map_smul, smul_eq_mul, mul_left_comm])

private def outerPair (K D : V →L[ℝ] V →L[ℝ] ℝ)
    (Ginv : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun x y => ∑ k, ∑ l, Ginv k l * K x (b k) * D y (b l))
    (by
      intro x₁ x₂ y
      simp only [map_add, add_apply, mul_add, add_mul]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_add_distrib])
    (by
      intro r x y
      simp only [map_smul, smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      ring)
    (by
      intro x y₁ y₂
      simp only [map_add, add_apply, mul_add]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_add_distrib])
    (by
      intro r x y
      simp only [map_smul, smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      ring)

private theorem outerPair_apply
    (K D : V →L[ℝ] V →L[ℝ] ℝ)
    (Ginv : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (x y : V) :
    (outerPair K D Ginv b) x y =
      ∑ k, ∑ l, Ginv k l * (K x (b k) * D y (b l)) := by
  simp only [outerPair, LinearMap.mk₂_apply]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem sum_orthonormalBasis_bilin_mul_eq_gram
    (G K D : V →L[ℝ] V →L[ℝ] ℝ)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
    (e : Fin (Module.finrank ℝ V) → V)
    (he : ∀ i j, G (e i) (e j) = if i = j then (1 : ℝ) else 0) :
    (∑ a, ∑ c, K (e a) (e c) * D (e a) (e c)) =
      ∑ m, ∑ n,
        (Matrix.of (fun m n => G (b m) (b n)))⁻¹ m n *
          ∑ k, ∑ l,
            (Matrix.of (fun k l => G (b k) (b l)))⁻¹ k l *
              (K (b m) (b k) * D (b n) (b l)) := by
  classical
  have hsingle (x : V) :
      ∑ c, K x (e c) * D x (e c) =
        ∑ k, ∑ l,
          (Matrix.of (fun k l => G (b k) (b l)))⁻¹ k l *
            (K x (b k) * D x (b l)) := by
    change (∑ i, (innerPairAt K D x) (e i) (e i)) =
      ∑ k, ∑ l,
        (Matrix.of (fun k l => G (b k) (b l)))⁻¹ k l *
          (innerPairAt K D x) (b k) (b l)
    simpa [innerPairAt] using
      sum_orthonormal_bilin_eq_gram G (innerPairAt K D x) b e he
  have hstep :
      (∑ a, ∑ c, K (e a) (e c) * D (e a) (e c)) =
        ∑ a, (outerPair K D (Matrix.of (fun k l => G (b k) (b l)))⁻¹ b) (e a) (e a) := by
    apply Finset.sum_congr rfl
    intro a _
    rw [hsingle (e a), outerPair_apply]
  rw [hstep]
  have houter := sum_orthonormal_bilin_eq_gram G (outerPair K D (Matrix.of (fun k l => G (b k) (b l)))⁻¹ b) b e he
  rw [houter]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  rw [outerPair_apply]

end DifferentialGeometry.Analysis.InnerProductSpace
