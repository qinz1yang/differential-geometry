module

public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.LinearAlgebra

universe u

theorem not_exists_linearMap_eq_one_zero {M : Type u} [AddCommGroup M] [Module ℤ M] :
    ¬ ∃ φ : M →ₗ[ℤ] ℤ, φ (0 : M) = 1 := by
  rintro ⟨φ, hφ⟩
  rw [map_zero] at hφ
  exact zero_ne_one hφ

theorem eq_of_pos_zsmul_and_linearMap_eq_one {A : Type*} [AddCommGroup A] [Module ℤ A]
    {x y : A}
    (h : ∃ (k : ℤ) (φ : A →ₗ[ℤ] ℤ), x = k • y ∧ 0 < k ∧ φ x = 1) :
    x = y ∧ ∃ φ : A →ₗ[ℤ] ℤ, φ y = 1 := by
  obtain ⟨k, φ, hxy, hk, hφ⟩ := h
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

end DifferentialGeometry.Analysis.LinearAlgebra

end
