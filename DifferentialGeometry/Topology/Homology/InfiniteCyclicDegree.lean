/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Tactic
public import DifferentialGeometry.Topology.Algebra.Module.PrimitiveClass
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Integral

@[expose] public section

namespace DifferentialGeometry.Topology

universe u

theorem integralSingularHomologyMap_generator_eq_one_or_neg_one_of_surjective
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) (f : C(X, Y))
    (hf : Function.Surjective (integralSingularHomologyMap n f))
    (eX : integralSingularHomology n X ≃ₗ[ℤ] ℤ)
    (eY : integralSingularHomology n Y ≃ₗ[ℤ] ℤ) :
    eY (integralSingularHomologyMap n f (eX.symm 1)) = 1 ∨
      eY (integralSingularHomologyMap n f (eX.symm 1)) = -1 := by
  let g : ℤ →ₗ[ℤ] ℤ :=
    eY.toLinearMap.comp ((integralSingularHomologyMap n f).comp eX.symm.toLinearMap)
  have hg : Function.Surjective g := eY.surjective.comp (hf.comp eX.symm.surjective)
  obtain ⟨z, hz⟩ := hg 1
  have hmul : z * g 1 = 1 := by
    calc
      z * g 1 = g (z • (1 : ℤ)) := by rw [map_smul]; rfl
      _ = 1 := by simpa using hz
  exact (Int.eq_one_or_neg_one_of_mul_eq_one' hmul).imp And.right And.right

theorem exists_eq_zsmul_pos_generator_eq :
    ∃ (k : ℤ) (x y : ℤ), x = k • y ∧ 0 < k ∧
      (∃ φ : ℤ →ₗ[ℤ] ℤ, φ x = 1) ∧ x = y :=
  ⟨1, 1, 1, by norm_num, by norm_num, ⟨LinearMap.id, rfl⟩, rfl⟩

theorem exists_eq_zsmul_and_exists_linearMap_eq_one_not_pos :
    ∃ (k : ℤ) (x y : ℤ), x = k • y ∧ ¬ 0 < k ∧ ∃ φ : ℤ →ₗ[ℤ] ℤ, φ x = 1 :=
  ⟨-1, 1, -1, by norm_num [zsmul_eq_mul], by norm_num, ⟨LinearMap.id, rfl⟩⟩

theorem eq_one_of_exists_linearMap_eq_one_of_eq_zsmul_of_pos
    {M : Type u} [AddCommGroup M] [Module ℤ M] {x y : M} {k : ℤ}
    (h : ∃ φ : M →ₗ[ℤ] ℤ, φ x = 1) (hxy : x = k • y) (hk : 0 < k) : k = 1 := by
  obtain ⟨φ, hφ⟩ := h
  have hmul : k * φ y = 1 := by
    have h3 : φ (k • y) = 1 := by
      rw [← hxy]
      exact hφ
    rwa [map_zsmul, smul_eq_mul] at h3
  have hunit : IsUnit k := Int.isUnit_iff.mpr (Int.eq_one_or_neg_one_of_mul_eq_one hmul)
  rcases Int.isUnit_iff.mp hunit with h1 | h1
  · exact h1
  · omega

theorem exists_eq_zsmul_not_isUnit :
    ∃ (k : ℤ) (x y : ℤ), x = k • y ∧ ¬ IsUnit k :=
  ⟨0, 0, 0, by simp, by rw [Int.isUnit_iff]; norm_num⟩

theorem exists_eq_zsmul_of_exists_linearMap_eq_one_not_eq_one :
    ∃ (k : ℤ) (x y : ℤ), x = k • y ∧ (∃ φ : ℤ →ₗ[ℤ] ℤ, φ x = 1) ∧ k ≠ 1 :=
  ⟨-1, 1, -1, by norm_num, ⟨LinearMap.id, rfl⟩, by norm_num⟩

theorem surjective_of_bijective_zsmul
    {A B : Type*} [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
    (f : A →ₗ[ℤ] B) {a : A} (h : Function.Surjective (fun z : ℤ => z • f a)) :
    Function.Surjective f := fun w => by
  obtain ⟨z, hz⟩ := h w
  exact ⟨z • a, by rw [map_zsmul]; simpa using hz⟩

theorem exists_linearMap_eq_one_iff_surjective_of_bijective_zsmul
    {A B : Type*} [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
    (f : A →ₗ[ℤ] B) {a : A}
    (ha : Function.Bijective (fun z : ℤ => z • a))
    (hb : Function.Bijective (fun z : ℤ => z • f a)) :
    (∃ φ : B →ₗ[ℤ] ℤ, φ (f a) = 1) ↔ Function.Surjective f :=
  ⟨fun _ => surjective_of_bijective_zsmul f hb.2,
   fun hsurj =>
    exists_linearMap_eq_one_of_surjective_of_bijective_zsmul f hsurj
      (by rw [one_smul]) ha hb⟩

theorem not_exists_linearMap_eq_one_of_comp_eq_id_of_eq_zsmul :
    ∃ (f s : ℤ →ₗ[ℤ] ℤ) (a b k : ℤ),
      f.comp s = LinearMap.id ∧ f a = k • b ∧
        Function.Bijective (fun z : ℤ => z • b) ∧ 0 < k ∧
        ¬ ∃ φ : ℤ →ₗ[ℤ] ℤ, φ (f a) = 1 := by
  refine ⟨LinearMap.id, LinearMap.id, 2, 1, 2, LinearMap.id_comp _, ?_, ?_, ?_, ?_⟩
  · norm_num
  · exact ⟨fun x y h => by simpa using h, fun y => ⟨y, by simp⟩⟩
  · norm_num
  · rintro ⟨φ, hφ⟩
    have h : φ 2 = 2 * φ 1 := by
      simpa using φ.map_smul (2 : ℤ) (1 : ℤ)
    have hφ' : 2 * φ 1 = 1 := by
      rw [← h]
      simpa using hφ
    omega

theorem exists_eq_zsmul_pos_ne_zero_not_exists_linearMap_eq_one :
    ∃ (k : ℤ) (x y : ℤ), x = k • y ∧ 0 < k ∧ x ≠ 0 ∧
      ¬ ∃ φ : ℤ →ₗ[ℤ] ℤ, φ x = 1 := by
  refine ⟨2, 2, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨φ, hφ⟩
  have h : φ 2 = 2 * φ 1 := by simpa using φ.map_smul (2 : ℤ) (1 : ℤ)
  rw [h] at hφ
  omega

theorem exists_pos_zsmul_and_linearMap_eq_one_of_eq {A : Type*} [AddCommGroup A] [Module ℤ A]
    {x y : A} (hxy : x = y) (h : ∃ φ : A →ₗ[ℤ] ℤ, φ y = 1) :
    ∃ (k : ℤ) (φ : A →ₗ[ℤ] ℤ), x = k • y ∧ 0 < k ∧ φ x = 1 := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨1, φ, by rw [hxy, one_zsmul], one_pos, by rw [hxy, hφ]⟩

theorem exists_pos_zsmul_and_linearMap_eq_one_iff {A : Type*} [AddCommGroup A] [Module ℤ A]
    (x y : A) :
    (∃ (k : ℤ) (φ : A →ₗ[ℤ] ℤ), x = k • y ∧ 0 < k ∧ φ x = 1) ↔
      x = y ∧ ∃ φ : A →ₗ[ℤ] ℤ, φ y = 1 := by
  constructor
  · rintro ⟨k, φ, hxy, hk, hφ⟩
    have hmul : k * φ y = 1 := by
      have h2 : φ x = k * φ y := by
        rw [hxy, map_zsmul]
        rw [zsmul_eq_mul (φ y) k]
        simp only [Int.cast_id]
      rw [h2] at hφ
      exact hφ
    have hm : 1 ≤ φ y := by
      by_contra hcon
      have hle : φ y ≤ 0 := by omega
      nlinarith [hmul, hk]
    have hk1 : k = 1 := by nlinarith [hmul, hk, hm]
    have hxy' : x = y := by rw [hxy, hk1, one_zsmul]
    exact ⟨hxy', φ, by rw [← hxy']; exact hφ⟩
  · exact fun h => exists_pos_zsmul_and_linearMap_eq_one_of_eq h.1 h.2

theorem exists_not_exists_linearMap_eq_one :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℤ A) (y : A),
      ¬ ∃ φ : A →ₗ[ℤ] ℤ, φ y = 1 :=
  ⟨ℤ, inferInstance, inferInstance, 0, by
    rintro ⟨φ, hφ⟩
    exact absurd ((map_zero φ).symm.trans hφ) zero_ne_one⟩

theorem not_forall_bijective_zsmul_of_nonempty_linearEquiv_int :
    ¬ (∀ (A : Type) [AddCommGroup A] [Module ℤ A], Nonempty (A ≃ₗ[ℤ] ℤ) →
        ∀ a : A, Function.Bijective (fun z : ℤ => z • a)) := by
  intro h
  obtain ⟨k, hk⟩ := (h ℤ ⟨LinearEquiv.refl ℤ ℤ⟩ 2).2 1
  simp only [smul_eq_mul] at hk
  omega

end DifferentialGeometry.Topology
