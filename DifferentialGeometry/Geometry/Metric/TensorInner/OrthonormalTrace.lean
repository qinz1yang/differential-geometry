module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace DifferentialGeometry.Geometry.Metric

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
variable {ι : Type*} [Fintype ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem bilinearTrace_eq_invGram_sum
    (β : V →ₗ[ℝ] V →ₗ[ℝ] W) (e : ι → V) (b : Module.Basis κ ℝ V)
    (he : Orthonormal ℝ e) (hspan : Submodule.span ℝ (Set.range e) = ⊤) :
    (∑ i, β (e i) (e i)) =
      ∑ k, ∑ l, (Matrix.gram ℝ b)⁻¹ k l • β (b k) (b l) := by
  classical
  let eB : OrthonormalBasis ι ℝ V := OrthonormalBasis.mk he hspan.ge
  have heB : ⇑eB = e := OrthonormalBasis.coe_mk he hspan.ge
  have hcard : Fintype.card κ = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis b, ← Module.finrank_eq_card_basis eB.toBasis]
  let σ : κ ≃ ι := Fintype.equivOfCardEq hcard
  let b' : Module.Basis ι ℝ V := b.reindex σ
  have hb' (i : ι) : b' i = b (σ.symm i) := Module.Basis.reindex_apply b σ i
  let c : ι → ι → ℝ := fun a i => (eB.repr (b' a)).ofLp i
  let P : Matrix ι ι ℝ := Matrix.of c
  let Q : Matrix ι ι ℝ := Matrix.of fun i a => b'.repr (eB i) a
  have hPQentry (k : ι) (l : ι) :
      ∑ i, c k i * (b'.repr (eB i)) l = if k = l then (1 : ℝ) else 0 := by
    have hsum : b'.repr (∑ i, c k i • eB i) l =
        ∑ i, c k i * (b'.repr (eB i)) l := by
      rw [map_sum]
      rw [show (∑ i, b'.repr (c k i • eB i)) l =
          ∑ i, b'.repr (c k i • eB i) l from by simp]
      simp [map_smul]
    calc
      ∑ i, c k i * (b'.repr (eB i)) l =
          b'.repr (∑ i, c k i • eB i) l := hsum.symm
      _ = b'.repr (b' k) l := by
        rw [show (∑ i, c k i • eB i) = b' k from eB.sum_repr (b' k)]
      _ = if k = l then (1 : ℝ) else 0 := by
        rw [b'.repr_self, Finsupp.single_apply]
  have hQPentry (i : ι) (j : ι) :
      ∑ k, (b'.repr (eB i)) k * c k j = if i = j then (1 : ℝ) else 0 := by
    have hsum : eB.repr (∑ k, (b'.repr (eB i)) k • b' k) j =
        ∑ k, (b'.repr (eB i)) k * c k j := by
      rw [map_sum]
      rw [show (∑ k, eB.repr ((b'.repr (eB i)) k • b' k)) j =
          ∑ k, eB.repr ((b'.repr (eB i)) k • b' k) j from by simp]
      simp [map_smul, mul_comm, c]
    calc
      ∑ k, (b'.repr (eB i)) k * c k j =
          eB.repr (∑ k, (b'.repr (eB i)) k • b' k) j := hsum.symm
      _ = eB.repr (eB i) j := by
        rw [show (∑ k, (b'.repr (eB i)) k • b' k) = eB i from b'.sum_repr (eB i)]
      _ = if i = j then (1 : ℝ) else 0 := by
        rw [eB.repr_self, PiLp.single_apply]
        by_cases h : i = j <;> simp [h, eq_comm]
  have hPQ : P * Q = 1 := by
    ext k l
    rw [Matrix.mul_apply, Matrix.one_apply]
    change ∑ i, c k i * (b'.repr (eB i)) l = if k = l then (1 : ℝ) else 0
    exact hPQentry k l
  have hQP : Q * P = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    change ∑ k, (b'.repr (eB i)) k * c k j = if i = j then (1 : ℝ) else 0
    exact hQPentry i j
  have hGentry (k : ι) (l : ι) :
      Matrix.gram ℝ b' k l = ∑ i, c k i * c l i := by
    rw [Matrix.gram_apply]
    have h := eB.sum_inner_mul_inner (b' k) (b' l)
    rw [← h]
    refine Finset.sum_congr rfl ?_
    intro i _
    change ⟪b' k, eB i⟫_ℝ * ⟪eB i, b' l⟫_ℝ =
      (eB.repr (b' k)).ofLp i * (eB.repr (b' l)).ofLp i
    rw [eB.repr_apply_apply, eB.repr_apply_apply, real_inner_comm]
  have hG : Matrix.gram ℝ b' = P * P.transpose := by
    ext k l
    rw [Matrix.mul_apply]
    change Matrix.gram ℝ b' k l = ∑ i, c k i * c l i
    exact hGentry k l
  have hbeta (k : ι) (l : ι) :
      β (b' k) (b' l) =
        ∑ i, ∑ j, (c k i * c l j) • β (eB i) (eB j) := by
    conv_lhs =>
      rw [← eB.sum_repr (b' k)]
      rw [← eB.sum_repr (b' l)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [smul_smul, mul_comm, c]
  have hRHS :
      (∑ k, ∑ l, (Matrix.gram ℝ b')⁻¹ k l • β (b' k) (b' l)) =
        ∑ i, ∑ j,
          (∑ k, ∑ l, (Matrix.gram ℝ b')⁻¹ k l * (c k i * c l j)) •
          β (eB i) (eB j) := by
    simp_rw [hbeta]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm_cycle]
    conv_lhs =>
      enter [2, i]
      rw [Finset.sum_comm_cycle]
    conv_lhs =>
      enter [2, i, 2, j, 2, k]
      rw [← Finset.sum_smul]
    conv_lhs =>
      enter [2, i, 2, j]
      rw [← Finset.sum_smul]
  have hGinv : (Matrix.gram ℝ b')⁻¹ = Q.transpose * Q := by
    rw [hG]
    calc
      (P * P.transpose)⁻¹ = P.transpose⁻¹ * P⁻¹ := Matrix.mul_inv_rev _ _
      _ = Q.transpose * Q := by
        rw [← Matrix.transpose_nonsing_inv P, Matrix.inv_eq_right_inv hPQ]
  have hmat : P.transpose * (Matrix.gram ℝ b')⁻¹ * P = 1 := by
    rw [hGinv]
    calc
      P.transpose * (Q.transpose * Q) * P =
          (P.transpose * Q.transpose) * (Q * P) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = (Q * P).transpose * (Q * P) := by
        rw [Matrix.transpose_mul]
      _ = 1 := by
        rw [hQP]
        simp
  have hcoeff (i : ι) (j : ι) :
      ∑ k, ∑ l, (Matrix.gram ℝ b')⁻¹ k l * (c k i * c l j) =
        if i = j then (1 : ℝ) else 0 := by
    have h := congrArg (fun M : Matrix ι ι ℝ => M i j) hmat
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
    simp only [Finset.sum_mul] at h
    have h' : ∑ l, ∑ k, (c k i * (Matrix.gram ℝ b')⁻¹ k l) * c l j =
        if i = j then (1 : ℝ) else 0 := by
      simpa only [P, Matrix.of_apply, Matrix.one_apply] using h
    rw [Finset.sum_comm]
    rw [show (∑ l, ∑ k, (Matrix.gram ℝ b')⁻¹ k l * (c k i * c l j)) =
        ∑ l, ∑ k, (c k i * (Matrix.gram ℝ b')⁻¹ k l) * c l j from by
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro k _
      ring]
    exact h'
  have hGram : Matrix.gram ℝ b' = (Matrix.gram ℝ b).submatrix σ.symm σ.symm := by
    ext u v
    rw [Matrix.gram_apply, Matrix.submatrix_apply, Matrix.gram_apply]
    rw [show b' u = b (σ.symm u) from Module.Basis.reindex_apply b σ u]
    rw [show b' v = b (σ.symm v) from Module.Basis.reindex_apply b σ v]
  have hR :
      (∑ k, ∑ l, (Matrix.gram ℝ b)⁻¹ k l • β (b k) (b l)) =
        ∑ a, ∑ b, (Matrix.gram ℝ b')⁻¹ a b • β (b' a) (b' b) := by
    rw [← Equiv.sum_comp σ.symm
      (fun k => ∑ l, (Matrix.gram ℝ b)⁻¹ k l • β (b k) (b l))]
    congr 1 with a
    rw [← Equiv.sum_comp σ.symm
      (fun l => (Matrix.gram ℝ b)⁻¹ (σ.symm a) l • β (b (σ.symm a)) (b l))]
    congr 1 with d
    rw [hGram, Matrix.inv_submatrix_equiv]
    simp only [Matrix.submatrix_apply]
    rw [hb' a, hb' d]
  have hdiag :
      (∑ i, ∑ j, (if i = j then (1 : ℝ) else 0) • β (eB i) (eB j)) =
        ∑ i, β (eB i) (eB i) := by
    simp [Finset.sum_ite_eq]
  have hmain :
      (∑ i, β (eB i) (eB i)) =
        ∑ k, ∑ l, (Matrix.gram ℝ b')⁻¹ k l • β (b' k) (b' l) := by
    calc
      (∑ i, β (eB i) (eB i)) =
          ∑ i, ∑ j, (if i = j then (1 : ℝ) else 0) • β (eB i) (eB j) :=
        hdiag.symm
      _ = ∑ i, ∑ j,
          (∑ k, ∑ l, (Matrix.gram ℝ b')⁻¹ k l * (c k i * c l j)) •
            β (eB i) (eB j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hcoeff i j]
      _ = ∑ k, ∑ l, (Matrix.gram ℝ b')⁻¹ k l • β (b' k) (b' l) := hRHS.symm
  calc
    (∑ i, β (e i) (e i)) = ∑ i, β (eB i) (eB i) := by rw [heB]
    _ = ∑ k, ∑ l, (Matrix.gram ℝ b')⁻¹ k l • β (b' k) (b' l) := hmain
    _ = ∑ k, ∑ l, (Matrix.gram ℝ b)⁻¹ k l • β (b k) (b l) := hR.symm

end DifferentialGeometry.Geometry.Metric
