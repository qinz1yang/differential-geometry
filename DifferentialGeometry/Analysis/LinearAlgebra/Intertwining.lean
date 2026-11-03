module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

set_option autoImplicit false

namespace LinearEquiv

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

theorem map_ker_eq_ker_of_comp_eq (e : V ≃ₗ[ℝ] W) (S : V →ₗ[ℝ] V) (T : W →ₗ[ℝ] W)
    (h : e.toLinearMap.comp S = T.comp e.toLinearMap) :
    Submodule.map e.toLinearMap S.ker = T.ker := by
  apply le_antisymm
  · rintro y ⟨v, hv, rfl⟩
    apply LinearMap.mem_ker.mpr
    have hz := congrArg (fun L : V →ₗ[ℝ] W => L v) h
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.mp hv] at hz
    simpa using hz.symm
  · intro y hy
    let v : V := e.symm y
    have hv : S v = 0 := by
      apply e.injective
      have hmapv : e v = y := by simp [v]
      calc
        e (S v) = T (e v) := by
          simpa [LinearMap.comp_apply] using
            congrArg (fun L : V →ₗ[ℝ] W => L v) h
        _ = T y := by rw [hmapv]
        _ = 0 := LinearMap.mem_ker.mp hy
        _ = e 0 := by simp
    exact ⟨v, hv, by simp [v]⟩

theorem map_range_eq_range_of_comp_eq (e : V ≃ₗ[ℝ] W) (S : V →ₗ[ℝ] V) (T : W →ₗ[ℝ] W)
    (h : e.toLinearMap.comp S = T.comp e.toLinearMap) :
    Submodule.map e.toLinearMap S.range = T.range := by
  apply le_antisymm
  · rintro y ⟨v, ⟨z, rfl⟩, rfl⟩
    refine ⟨e z, ?_⟩
    have hz := congrArg (fun L : V →ₗ[ℝ] W => L z) h
    simpa [LinearMap.comp_apply] using hz.symm
  · intro y hy
    rcases hy with ⟨w, rfl⟩
    let z : V := e.symm w
    refine ⟨S z, ⟨z, rfl⟩, ?_⟩
    have hz := congrArg (fun L : V →ₗ[ℝ] W => L z) h
    simpa [z, LinearMap.comp_apply] using hz

theorem finrank_ker_eq_of_comp_eq (e : V ≃ₗ[ℝ] W) (S : V →ₗ[ℝ] V) (T : W →ₗ[ℝ] W)
    (h : e.toLinearMap.comp S = T.comp e.toLinearMap) :
    Module.finrank ℝ S.ker = Module.finrank ℝ T.ker := by
  rw [← map_ker_eq_ker_of_comp_eq e S T h]
  exact (Submodule.equivMapOfInjective e.toLinearMap e.injective S.ker).finrank_eq

theorem finrank_range_eq_of_comp_eq (e : V ≃ₗ[ℝ] W) (S : V →ₗ[ℝ] V) (T : W →ₗ[ℝ] W)
    (h : e.toLinearMap.comp S = T.comp e.toLinearMap) :
    Module.finrank ℝ S.range = Module.finrank ℝ T.range := by
  rw [← map_range_eq_range_of_comp_eq e S T h]
  exact (Submodule.equivMapOfInjective e.toLinearMap e.injective S.range).finrank_eq

end LinearEquiv
