module

public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Algebra.Module

theorem injective_of_surjective_of_linearEquiv_int {A B : Type*}
    [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
    (f : A →ₗ[ℤ] B) (eA : A ≃ₗ[ℤ] ℤ) (eB : B ≃ₗ[ℤ] ℤ)
    (hf : Function.Surjective f) : Function.Injective f := by
  let ψ : ℤ →ₗ[ℤ] ℤ := eB.toLinearMap.comp (f.comp eA.symm.toLinearMap)
  have hψ : Function.Surjective ψ := eB.surjective.comp (hf.comp eA.symm.surjective)
  have hinjψ : Function.Injective ψ := by
    intro m n hmn
    have hmul : ∀ k : ℤ, ψ k = k * ψ 1 := by
      intro k
      have h := map_zsmul ψ k (1 : ℤ)
      rw [show k • (1 : ℤ) = k by simp, smul_eq_mul] at h
      exact h
    have hone : ψ 1 ≠ 0 := by
      intro h0
      obtain ⟨k, hk⟩ := hψ 1
      rw [hmul k, h0, mul_zero] at hk
      exact one_ne_zero hk.symm
    have hzero : ψ (m - n) = 0 := by rw [map_sub, hmn, sub_self]
    rw [hmul (m - n)] at hzero
    rcases mul_eq_zero.mp hzero with h' | h'
    · exact sub_eq_zero.mp h'
    · exact absurd h' hone
  intro a b hab
  apply eA.injective
  apply hinjψ
  calc
    ψ (eA a) = eB (f a) := congrArg (fun z : A => eB (f z)) (eA.symm_apply_apply a)
    _ = eB (f b) := congrArg eB hab
    _ = ψ (eA b) := (congrArg (fun z : A => eB (f z)) (eA.symm_apply_apply b)).symm

theorem subsingleton_iff_nonempty_linearEquiv_int_of_injective_kernel {A B C : Type*}
    [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
    [AddCommGroup C] [Module ℤ C]
    (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (hf : Function.Injective f)
    (hfg : LinearMap.range f = LinearMap.ker g) (hg : Function.Surjective g)
    (e : C ≃ₗ[ℤ] ℤ) : Subsingleton A ↔ Nonempty (B ≃ₗ[ℤ] ℤ) := by
  constructor
  · intro hA
    have hf0 : f = 0 := LinearMap.ext fun a => by
      rw [Subsingleton.elim a 0, map_zero, LinearMap.zero_apply]
    have hbot : LinearMap.range f = ⊥ := by rw [hf0, LinearMap.range_zero]
    have hker : LinearMap.ker g = ⊥ := by rw [← hfg, hbot]
    have hginj : Function.Injective g := LinearMap.ker_eq_bot.mp hker
    exact ⟨(LinearEquiv.ofBijective g ⟨hginj, hg⟩).trans e⟩
  · rintro ⟨eB⟩
    have hginj : Function.Injective g :=
      injective_of_surjective_of_linearEquiv_int g eB e hg
    have hker : LinearMap.ker g = ⊥ := LinearMap.ker_eq_bot.mpr hginj
    have hrange : LinearMap.range f = ⊥ := by rw [hfg, hker]
    have hf0 : f = 0 := LinearMap.range_eq_bot.mp hrange
    exact ⟨fun a b => hf (by rw [hf0]; rfl)⟩

end DifferentialGeometry.Algebra.Module
