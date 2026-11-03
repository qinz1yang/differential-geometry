module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

noncomputable section

open Module

namespace LinearIsometryEquiv

theorem exists_ne_zero_sq_apply_eq_self_of_odd_finrank {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hodd : Odd (Module.finrank ℝ E)) (A : E ≃ₗᵢ[ℝ] E) :
    ∃ v : E, v ≠ 0 ∧ A (A v) = v := by
  classical
  let L : E →ₗ[ℝ] E := A.toLinearMap - A.symm.toLinearMap
  have hadj : LinearMap.adjoint L = -L := by
    have h1 : LinearMap.adjoint A.toLinearMap = A.symm.toLinearMap :=
      LinearIsometryEquiv.adjoint_toLinearMap_eq_symm A
    have h2 : LinearMap.adjoint A.symm.toLinearMap = A.toLinearMap := by
      simpa using LinearIsometryEquiv.adjoint_toLinearMap_eq_symm A.symm
    calc
      LinearMap.adjoint L
          = LinearMap.adjoint A.toLinearMap - LinearMap.adjoint A.symm.toLinearMap := by
            exact ((LinearMap.adjoint :
              (E →ₗ[ℝ] E) ≃ₗ⋆[ℝ] (E →ₗ[ℝ] E)).toLinearMap).map_sub
              A.toLinearMap A.symm.toLinearMap
      _ = A.symm.toLinearMap - A.toLinearMap := by rw [h1, h2]
      _ = -L := by
            simp only [L, neg_sub]
  let b := stdOrthonormalBasis ℝ E
  let B : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    LinearMap.toMatrix b.toBasis b.toBasis L
  have htranspose : B.transpose = -B := by
    have ht := LinearMap.toMatrix_adjoint b b L
    rw [hadj, map_neg] at ht
    simpa only [B, Matrix.conjTranspose_eq_transpose_of_trivial] using ht.symm
  have hdet := congrArg Matrix.det htranspose
  rw [Matrix.det_transpose, Matrix.det_neg] at hdet
  simp only [Fintype.card_fin] at hdet
  rw [hodd.neg_one_pow] at hdet
  have hzero : Matrix.det B = 0 := by linarith
  have hdetL : LinearMap.det L = 0 :=
    (LinearMap.det_toMatrix b.toBasis L).symm.trans hzero
  have hker : LinearMap.ker L ≠ ⊥ :=
    LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdetL
  obtain ⟨v, hvker, hv⟩ := (LinearMap.ker L).ne_bot_iff.mp hker
  have hLv : L v = 0 := hvker
  change A v - A.symm v = 0 at hLv
  have hAv : A v = A.symm v := sub_eq_zero.mp hLv
  refine ⟨v, hv, ?_⟩
  rw [hAv, A.apply_symm_apply]

theorem sq_eq_one_of_forall_sq_apply_ne {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hodd : Odd (Module.finrank ℝ E)) (A : E ≃ₗᵢ[ℝ] E)
    (hfree : ∀ y : Metric.sphere (0 : E) 1, (A * A) y ≠ y) : A * A = 1 := by
  by_contra hne
  obtain ⟨v, hv, hfix⟩ := A.exists_ne_zero_sq_apply_eq_self_of_odd_finrank hodd
  have hnorm : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := norm_smul_inv_norm hv
  let y : Metric.sphere (0 : E) 1 := ⟨(‖v‖⁻¹ : ℝ) • v, by
    simpa only [Metric.mem_sphere, dist_zero_right] using hnorm⟩
  apply hfree y
  change A (A ((‖v‖⁻¹ : ℝ) • v)) = (‖v‖⁻¹ : ℝ) • v
  rw [map_smul, map_smul, hfix]

theorem eq_neg_of_sq_eq_one_of_forall_sphere_ne {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E ≃ₗᵢ[ℝ] E) (hsq : A * A = 1)
    (hfree : ∀ y : Metric.sphere (0 : E) 1, A y ≠ y) :
    A = LinearIsometryEquiv.neg ℝ := by
  ext v
  change A v = -v
  let w : E := v + A v
  have hAA : A (A v) = v := by
    simpa using congrArg (fun B : E ≃ₗᵢ[ℝ] E => B v) hsq
  have hw : A w = w := by
    change A (v + A v) = v + A v
    rw [map_add, hAA, add_comm]
  have hw0 : w = 0 := by
    by_contra hwne
    have hnorm : ‖(‖w‖⁻¹ : ℝ) • w‖ = 1 := norm_smul_inv_norm hwne
    let y : Metric.sphere (0 : E) 1 := ⟨(‖w‖⁻¹ : ℝ) • w, by
      simpa only [Metric.mem_sphere, dist_zero_right] using hnorm⟩
    apply hfree y
    change A ((‖w‖⁻¹ : ℝ) • w) = (‖w‖⁻¹ : ℝ) • w
    rw [map_smul, hw]
  change v + A v = 0 at hw0
  apply (add_eq_zero_iff_eq_neg).mp
  rw [add_comm]
  exact hw0

end LinearIsometryEquiv

namespace DifferentialGeometry.Topology

theorem orthogonal_free_subgroup_eq_bot_or_neg
    (G : Subgroup (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)))
    (hfree : ∀ A ∈ G, A ≠ 1 →
      ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, A y ≠ y) :
    G = ⊥ ∨ G = Subgroup.zpowers (LinearIsometryEquiv.neg ℝ) := by
  classical
  have hodd : Odd (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) := by
    rw [finrank_euclideanSpace_fin]
    exact ⟨1, rfl⟩
  have hmem (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (hA : A ∈ G) : A = 1 ∨ A = LinearIsometryEquiv.neg ℝ := by
    by_cases hone : A = 1
    · exact Or.inl hone
    · right
      have hsq : A * A = 1 := by
        by_contra hne
        exact hne (LinearIsometryEquiv.sq_eq_one_of_forall_sq_apply_ne hodd A
          (fun y => hfree (A * A) (G.mul_mem hA hA) hne y))
      exact LinearIsometryEquiv.eq_neg_of_sq_eq_one_of_forall_sphere_ne A hsq
        (hfree A hA hone)
  by_cases hneg : (LinearIsometryEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) ∈ G
  · right
    apply le_antisymm
    · intro A hA
      rcases hmem A hA with h | h
      · rw [h]
        exact Subgroup.one_mem _
      · rw [h]
        exact Subgroup.mem_zpowers _
    · exact Subgroup.zpowers_le.mpr hneg
  · left
    apply (Subgroup.eq_bot_iff_forall G).mpr
    intro A hA
    rcases hmem A hA with h | h
    · exact h
    · exact False.elim (hneg (h ▸ hA))

end DifferentialGeometry.Topology
