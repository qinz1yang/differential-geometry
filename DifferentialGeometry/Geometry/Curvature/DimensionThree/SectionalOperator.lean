module

public import DifferentialGeometry.Analysis.LinearAlgebra.Bivector
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.ExteriorRepresentation
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Tactic
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open scoped BigOperators RealInnerProductSpace

abbrev AlgebraicCurvatureTensor (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  {R : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => V) ℝ //
    IsAlgCurvForm (fun a b c d => R ![a, b, c, d])}

def sectional {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R : AlgebraicCurvatureTensor V) (u v : V) : ℝ :=
  R.1 ![u, v, v, u]

def curvatureOperatorQuadratic {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (R : AlgebraicCurvatureTensor V) (b : ⋀[ℝ]^2 V) : ℝ :=
  ⟪(exteriorPower.traceNormalizedCurvatureEndomorphism R.1 R.2) b, b⟫

private def pairEmb (i : Fin 3) : Fin 2 ↪o Fin 3 where
  toFun j := if j = 0 then
      (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).1
    else
      (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).2
  inj' := by
    intro j k h
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3] at h ⊢
  map_rel_iff' := by
    intro j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3]

private def pairSet (i : Fin 3) : Set.powersetCard (Fin 3) 2 :=
  Set.powersetCard.ofFinEmbEquiv (pairEmb i)

private theorem pairSet_injective : Function.Injective pairSet := by
  intro i j h
  have h' := congrArg (fun s => Set.powersetCard.ofFinEmbEquiv.symm s) h
  simp only [pairSet, Equiv.symm_apply_apply] at h'
  have h0 := congrFun (congrArg DFunLike.coe h') 0
  have h1 := congrFun (congrArg DFunLike.coe h') 1
  fin_cases i <;> fin_cases j <;>
    simp [pairEmb, DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3] at h0 h1 ⊢

private theorem pairSet_bijective : Function.Bijective pairSet := by
  refine ⟨pairSet_injective, ?_⟩
  by_contra hsurj
  have hcard : Fintype.card (Set.powersetCard (Fin 3) 2) = 3 := by
    rw [Fintype.card_eq_nat_card, Set.powersetCard.card]
    simp
  have hlt := Fintype.card_lt_of_injective_not_surjective pairSet pairSet_injective hsurj
  rw [hcard] at hlt
  norm_num at hlt

private def pairEquiv : Fin 3 ≃ Set.powersetCard (Fin 3) 2 :=
  Equiv.ofBijective pairSet pairSet_bijective


private theorem exteriorPower_basis_repr_pair
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : OrthonormalBasis (Fin 3) ℝ V) (i : Fin 3) (u v : V) :
    (B.toBasis.exteriorPower 2).repr (exteriorPower.ιMulti ℝ 2 ![u, v]) (pairSet i) =
      B.repr u (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).1 *
          B.repr v (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).2 -
        B.repr u (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).2 *
          B.repr v (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).1 := by
  rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
  fin_cases i <;>
    simp [pairSet, Equiv.symm_apply_apply, pairEmb,
      DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3,
      Matrix.det_fin_two, Module.Basis.coord_apply]

private theorem exists_pair_eq_ιMulti_of_finrank_three
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Fact (Module.finrank ℝ V = 3)] (b : ⋀[ℝ]^2 V) :
    ∃ u v : V, b = exteriorPower.ιMulti ℝ 2 ![u, v] := by
  let hdim : Module.finrank ℝ V = 3 := Fact.out
  let B : OrthonormalBasis (Fin 3) ℝ V :=
    (stdOrthonormalBasis ℝ V).reindex (finCongr hdim)
  let bBasis : Module.Basis (Fin 3) ℝ (⋀[ℝ]^2 V) :=
    (B.toBasis.exteriorPower 2).reindex pairEquiv.symm
  let z : Fin 3 → ℝ := fun i => bBasis.repr b i
  obtain ⟨u₀, v₀, hcoords⟩ :=
    DifferentialGeometry.Analysis.LinearAlgebra.exists_pair_eq_bivector_coordinates z
  let u : V := B.toBasis.equivFun.symm u₀
  let v : V := B.toBasis.equivFun.symm v₀
  have hu : ∀ j, B.repr u j = u₀ j := fun j =>
    congrArg (fun f => f j) (B.toBasis.equivFun.apply_symm_apply u₀)
  have hv : ∀ j, B.repr v j = v₀ j := fun j =>
    congrArg (fun f => f j) (B.toBasis.equivFun.apply_symm_apply v₀)
  refine ⟨u, v, ?_⟩
  apply bBasis.ext_elem_iff.mpr
  intro i
  have hcoord : bBasis.repr (exteriorPower.ιMulti ℝ 2 ![u, v]) i =
      u₀ (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).1 *
          v₀ (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).2 -
        u₀ (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).2 *
          v₀ (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).1 := by
    dsimp only [bBasis]
    rw [Module.Basis.repr_reindex_apply]
    rw [show pairEquiv.symm.symm i = pairSet i by rfl]
    rw [exteriorPower_basis_repr_pair B i u v]
    simp only [hu, hv]
  rw [show bBasis.repr b i = z i from rfl, hcoord]
  exact (hcoords i).symm

theorem curvatureOperator_nonneg_of_sectional_nonneg_of_finrank_three
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Fact (Module.finrank ℝ V = 3)]
    (R : AlgebraicCurvatureTensor V)
    (hsec : ∀ u v : V, 0 ≤ sectional R u v) :
    ∀ b : ⋀[ℝ]^2 V, 0 ≤ curvatureOperatorQuadratic R b := by
  let L : (⋀[ℝ]^2 V) →ₗ[ℝ] ⋀[ℝ]^2 V :=
    (exteriorPower.traceNormalizedCurvatureEndomorphism R.1 R.2).toLinearMap
  have hL : L.IsSymmetric := by
    simpa only [L] using
      exteriorPower.traceNormalizedCurvatureEndomorphism_isSymmetric R.1 R.2
  have hdim : Module.finrank ℝ (⋀[ℝ]^2 V) = 3 := by
    rw [exteriorPower.finrank_eq]
    change Nat.choose (Module.finrank ℝ V) 2 = 3
    rw [show Module.finrank ℝ V = 3 from Fact.out]
    norm_num
  let e : OrthonormalBasis (Fin 3) ℝ (⋀[ℝ]^2 V) := hL.eigenvectorBasis hdim
  let lam : Fin 3 → ℝ := hL.eigenvalues hdim
  have hlam : ∀ i : Fin 3, 0 ≤ lam i := by
    intro i
    obtain ⟨u, v, huv⟩ := exists_pair_eq_ιMulti_of_finrank_three (e i)
    have hquad : ⟪L (e i), e i⟫ = 2 * sectional R u v := by
      rw [huv]
      exact exteriorPower.inner_traceNormalizedCurvatureEndomorphism_ιMulti
        R.1 R.2 ![u, v] ![u, v]
    have hdiag : ⟪e i, e i⟫ = (1 : ℝ) := by
      rw [e.inner_eq_ite]
      simp
    have heig : ⟪L (e i), e i⟫ = lam i := by
      rw [show L (e i) = lam i • e i from hL.apply_eigenvectorBasis hdim i,
        real_inner_smul_left, hdiag, mul_one]
    rw [← heig, hquad]
    exact mul_nonneg (by norm_num) (hsec u v)
  intro b
  have hquad : ⟪L b, b⟫ = ∑ i : Fin 3, lam i * (e.repr b i) ^ 2 := by
    rw [← e.sum_inner_mul_inner (L b) b]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm (e i) (L b), ← e.repr_apply_apply (L b) i,
      ← e.repr_apply_apply b i, hL.eigenvectorBasis_apply_self_apply hdim b i]
    dsimp only [e, lam]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    ring
  rw [show curvatureOperatorQuadratic R b = ⟪L b, b⟫ from rfl, hquad]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (sq_nonneg _)

theorem curvatureOperatorQuadratic_coordinate_nonneg
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Fact (Module.finrank ℝ V = 3)]
    (R : AlgebraicCurvatureTensor V) (B : OrthonormalBasis (Fin 3) ℝ V)
    (hsec : ∀ u v : V, 0 ≤ sectional R u v) (c : Fin 3 → ℝ) :
    0 ≤ 2 * ∑ i : Fin 3, ∑ j : Fin 3, c i * c j *
      R.1 ![B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).1,
        B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).2,
        B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 j).2,
        B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 j).1] := by
  let e : Fin 3 → ⋀[ℝ]^2 V := fun i =>
    exteriorPower.ιMulti ℝ 2
      ![B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).1,
        B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).2]
  let b : ⋀[ℝ]^2 V := ∑ i : Fin 3, c i • e i
  have hb : 0 ≤ curvatureOperatorQuadratic R b :=
    curvatureOperator_nonneg_of_sectional_nonneg_of_finrank_three R hsec b
  have hinner : curvatureOperatorQuadratic R b =
      2 * ∑ i : Fin 3, ∑ j : Fin 3, c i * c j *
        R.1 ![B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).1,
          B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).2,
          B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 j).2,
          B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 j).1] := by
    dsimp only [curvatureOperatorQuadratic, b]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [exteriorPower.inner_traceNormalizedCurvatureEndomorphism_ιMulti]
    have h1 : R.1
        ![B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 j).1,
          B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 j).2,
          B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).2,
          B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).1] =
        - R.1
          ![B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).1,
            B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).2,
            B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 j).1,
            B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 j).2] := by
      calc
        R.1
            ![B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 j).1,
              B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 j).2,
              B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).2,
              B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).1] =
            - R.1
              ![B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 j).1,
                B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 j).2,
                B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).1,
                B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).2] :=
          R.2.anti_last
            (B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 j).1)
            (B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 j).2)
            (B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).2)
            (B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).1)
        _ = - R.1
              ![B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).1,
                B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).2,
                B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 j).1,
                B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 j).2] :=
          congrArg Neg.neg
            (R.2.pair_swap
              (B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 j).1)
              (B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 j).2)
              (B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).1)
              (B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).2))
    have h2 : R.1
        ![B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).1,
          B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).2,
          B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 j).2,
          B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 j).1] =
        - R.1
          ![B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).1,
            B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).2,
            B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 j).1,
            B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 j).2] :=
      R.2.anti_last
        (B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).1)
        (B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 i).2)
        (B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 j).2)
        (B (DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3 j).1)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 ⊢
    rw [h1, h2]
    ring
  rwa [hinner] at hb

end DifferentialGeometry.Geometry.Curvature
