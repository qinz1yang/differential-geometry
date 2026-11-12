module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Basic.Real.Basic

@[expose] public section

noncomputable section
open Module

namespace LinearMap

theorem det_eq_det_of_invariant_of_fixed
    {K V W G : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup G] [Module K G]
    (hdim : Module.finrank K V = Module.finrank K W + 1)
    (i : W →ₗ[K] V) (hi : Function.Injective i)
    (ℓ : V →ₗ[K] G) (hℓi : ∀ w, ℓ (i w) = 0)
    (X : V) (hX : ℓ X ≠ 0)
    (T : V →ₗ[K] V) (A : W →ₗ[K] W)
    (hTA : ∀ w, T (i w) = i (A w)) (hTX : T X = X) :
    LinearMap.det T = LinearMap.det A := by
  let e₀ : (W × K) →ₗ[K] V := LinearMap.coprod i (LinearMap.toSpanSingleton K V X)
  have he₀ : ∀ w c, e₀ (w, c) = i w + c • X := by
    intro w c
    simp [e₀, LinearMap.toSpanSingleton_apply]
  have hinj : Function.Injective e₀ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨w, c⟩ h
    rw [he₀] at h
    have hc : c = 0 := by
      have h1 := congrArg ℓ h
      rw [map_add, map_smul, hℓi, zero_add, map_zero] at h1
      exact (smul_eq_zero.mp h1).resolve_right hX
    rw [hc, zero_smul, add_zero] at h
    have hw : w = 0 := hi (by rw [h, map_zero])
    rw [hw, hc]
    rfl
  have hdim' : Module.finrank K (W × K) = Module.finrank K V := by
    rw [Module.finrank_prod, Module.finrank_self, hdim]
  let e : (W × K) ≃ₗ[K] V := LinearMap.linearEquivOfInjective e₀ hinj hdim'
  have hconj : (e : (W × K) →ₗ[K] V) ∘ₗ (A.prodMap LinearMap.id) ∘ₗ (e.symm : V →ₗ[K] W × K) =
      T := by
    apply LinearMap.ext
    intro v
    obtain ⟨⟨w, c⟩, rfl⟩ := e.surjective v
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply, LinearMap.id_coe, id_eq]
    change e₀ (A w, c) = T (e₀ (w, c))
    rw [he₀, he₀, map_add, map_smul, hTA, hTX]
  rw [← hconj, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one]

end LinearMap

namespace DifferentialGeometry.Analysis

theorem det_eq_normal_mul_of_horizontal
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (L : (ℝ × E) →ₗ[ℝ] (ℝ × E)) (A : E →ₗ[ℝ] E)
    (hA : ∀ z, L (0, z) = (0, A z)) :
    L.det = (L (1, 0)).1 * A.det := by
  classical
  let b₀ : Basis Unit ℝ ℝ := Basis.singleton Unit ℝ
  let b := Module.Free.chooseBasis ℝ E
  let : Fintype (Module.Free.ChooseBasisIndex ℝ E) := Module.Free.ChooseBasisIndex.fintype ℝ E
  let N : Matrix Unit Unit ℝ := fun _ _ ↦ (L (1, 0)).1
  let C : Matrix (Module.Free.ChooseBasisIndex ℝ E) Unit ℝ := fun i _ ↦ b.repr (L (1, 0)).2 i
  have hm : LinearMap.toMatrix (b₀.prod b) (b₀.prod b) L =
      Matrix.fromBlocks N 0 C (LinearMap.toMatrix b b A) := by
    ext (i | i) (j | j) <;>
      simp [LinearMap.toMatrix_apply, Basis.prod_apply, Matrix.fromBlocks, b₀, N, C, hA]
  rw [← LinearMap.det_toMatrix (b₀.prod b), hm, Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix]
  have hN : N.det = (L (1, 0)).1 := Matrix.det_unique N
  rw [hN]

theorem normal_coefficient_pos_of_surjective
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : (ℝ × E) →ₗ[ℝ] (ℝ × E)) (A : E →ₗ[ℝ] E)
    (hA : ∀ z, L (0, z) = (0, A z)) (hL : Function.Surjective L)
    (hn : 0 ≤ (L (1, 0)).1) : 0 < (L (1, 0)).1 := by
  have hnz : (L (1, 0)).1 ≠ 0 := by
    intro hz
    obtain ⟨q, hq⟩ := hL (1, 0)
    have heq : q = q.1 • ((1 : ℝ), (0 : E)) + (0, q.2) := by ext <;> simp
    have h := congrArg Prod.fst hq
    rw [heq, map_add, map_smul, hA] at h
    change q.1 * (L (1, 0)).1 + 0 = 1 at h
    rw [hz, mul_zero, zero_add] at h
    exact zero_ne_one h
  exact lt_of_le_of_ne hn hnz.symm

theorem det_pos_iff_horizontal_of_surjective
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (L : (ℝ × E) →ₗ[ℝ] (ℝ × E)) (A : E →ₗ[ℝ] E)
    (hA : ∀ z, L (0, z) = (0, A z)) (hL : Function.Surjective L)
    (hn : 0 ≤ (L (1, 0)).1) : 0 < L.det ↔ 0 < A.det := by
  rw [det_eq_normal_mul_of_horizontal L A hA]
  exact mul_pos_iff_of_pos_left (normal_coefficient_pos_of_surjective L A hA hL hn)

end DifferentialGeometry.Analysis
