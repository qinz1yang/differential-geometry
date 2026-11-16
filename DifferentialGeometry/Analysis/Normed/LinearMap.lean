module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Basic

@[expose] public section

namespace ContinuousLinearMap

variable {K E F : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup E] [NormedSpace K E]
  [NormedAddCommGroup F] [NormedSpace K F]

theorem eq_zero_or_injective_of_norm_le_mul_norm (A : E →L[K] F) (H : ℝ)
    (hcomp : ∀ v w : E, ‖v‖ ≤ ‖w‖ → ‖A v‖ ≤ H * ‖A w‖) :
    A = 0 ∨ Function.Injective A := by
  by_cases hi : Function.Injective A
  · exact Or.inr hi
  left
  obtain ⟨u, v, huv, hne⟩ := Function.not_injective_iff.mp hi
  have hw : u - v ≠ 0 := sub_ne_zero.mpr hne
  have hwA : A (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have hwn : 0 < ‖u - v‖ := norm_pos_iff.mpr hw
  ext z
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm K (‖z‖ / ‖u - v‖)
  have hc' : ‖z‖ ≤ ‖c • (u - v)‖ := by
    rw [norm_smul]
    exact (div_lt_iff₀ hwn).mp hc |>.le
  have h := hcomp z (c • (u - v)) hc'
  rw [map_smul, hwA, smul_zero, norm_zero, mul_zero] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

theorem isInvertible_of_injective_of_finrank_eq
    {K E F : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E]
    [NormedAddCommGroup F] [NormedSpace K F] [FiniteDimensional K F]
    (hEF : Module.finrank K E = Module.finrank K F)
    {A : E →L[K] F} (hA : Function.Injective A) : A.IsInvertible :=
  ⟨(LinearEquiv.ofBijective (A : E →ₗ[K] F)
    ⟨hA, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hEF
      (f := (A : E →ₗ[K] F))).mp hA⟩).toContinuousLinearEquiv, by ext x; rfl⟩

theorem isInvertible_of_injective
    {K E : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E]
    {A : E →L[K] E} (hA : Function.Injective A) : A.IsInvertible :=
  isInvertible_of_injective_of_finrank_eq rfl hA

end ContinuousLinearMap
