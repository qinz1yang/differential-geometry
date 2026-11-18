module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.LinearMap

theorem bijective_of_ne_zero_of_finrank_eq_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (h : Module.finrank ℝ V = 1) {L : V →ₗ[ℝ] V} (hL : L ≠ 0) :
    Function.Bijective L := by
  obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
    simpa using DFunLike.ne_iff.mp hL
  have hv0 : v ≠ 0 := fun h0 => hv (by rw [h0, map_zero])
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv0).mp h u
    have hu' : c • L v = 0 := by rw [← map_smul]; exact hu
    rcases smul_eq_zero.mp hu' with hc | hc
    · rw [hc, zero_smul]
    · exact absurd hc hv
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

theorem finrank_range_eq_one_of_norm_ge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (T : ℝ →L[ℝ] H) (hT : ∀ z : ℝ, |z| ≤ ‖T z‖) :
    Module.finrank ℝ (LinearMap.range (T : ℝ →ₗ[ℝ] H)) = 1 := by
  have hinj : Function.Injective (T : ℝ →ₗ[ℝ] H) := by
    intro z z' h
    have h0 : T (z - z') = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr h
    have := hT (z - z')
    rw [h0, norm_zero] at this
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self]

end DifferentialGeometry.Analysis.LinearMap
