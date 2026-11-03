module

public import DifferentialGeometry.Analysis.FiniteDimensional.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology

namespace LinearMap

theorem finrank_range_le_of_continuousWithinAt
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : ℝ → V →L[ℝ] W) (hA : ContinuousWithinAt A (Iio 0) 0) {q : ℕ}
    (hbound : ∀ t < (0 : ℝ),
      Module.finrank ℝ (LinearMap.range (A t : V →ₗ[ℝ] W)) ≤ q) :
    Module.finrank ℝ (LinearMap.range (A 0 : V →ₗ[ℝ] W)) ≤ q := by
  by_contra hle
  rw [not_le] at hle
  have hev : ∀ᶠ t in 𝓝[Iio 0] (0 : ℝ),
      Module.finrank ℝ (LinearMap.range (A 0 : V →ₗ[ℝ] W)) ≤
        Module.finrank ℝ (LinearMap.range (A t : V →ₗ[ℝ] W)) :=
    hA.eventually_finrank_range_ge
  obtain ⟨t, hge, ht⟩ := (hev.and self_mem_nhdsWithin).exists
  exact absurd (hbound t ht) (not_le.mpr (lt_of_lt_of_le hle hge))

theorem finrank_range_le_of_ker_le
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W]
    {A B : V →ₗ[ℝ] W} (hker : A.ker ≤ B.ker) :
    Module.finrank ℝ B.range ≤ Module.finrank ℝ A.range := by
  have h1 : Module.finrank ℝ A.range + Module.finrank ℝ A.ker = Module.finrank ℝ V :=
    LinearMap.finrank_range_add_finrank_ker A
  have h2 : Module.finrank ℝ B.range + Module.finrank ℝ B.ker = Module.finrank ℝ V :=
    LinearMap.finrank_range_add_finrank_ker B
  have h3 : Module.finrank ℝ A.ker ≤ Module.finrank ℝ B.ker := Submodule.finrank_mono hker
  have h5 : Module.finrank ℝ V - Module.finrank ℝ B.ker ≤
      Module.finrank ℝ V - Module.finrank ℝ A.ker := Nat.sub_le_sub_left h3 _
  have h6 : Module.finrank ℝ V - Module.finrank ℝ B.ker = Module.finrank ℝ B.range := by
    rw [← h2, Nat.add_sub_cancel]
  have h7 : Module.finrank ℝ V - Module.finrank ℝ A.ker = Module.finrank ℝ A.range := by
    rw [← h1, Nat.add_sub_cancel]
  rwa [h6, h7] at h5

theorem finrank_range_le_of_range_le
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W]
    {A B : V →ₗ[ℝ] W} (h : A.range ≤ B.range) :
    Module.finrank ℝ A.range ≤ Module.finrank ℝ B.range :=
  Submodule.finrank_mono h

theorem finrank_range_eq_of_continuousWithinAt_of_forall_lt_eq_of_ker_le
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : ℝ → V →L[ℝ] W) (hA : ContinuousWithinAt A (Iio 0) 0) {q : ℕ}
    (hq : ∀ t < (0 : ℝ), Module.finrank ℝ (LinearMap.range (A t : V →ₗ[ℝ] W)) = q)
    (hker : ∀ t < (0 : ℝ),
      (A 0 : V →ₗ[ℝ] W).ker ≤ (A t : V →ₗ[ℝ] W).ker) :
    Module.finrank ℝ (LinearMap.range (A 0 : V →ₗ[ℝ] W)) = q := by
  refine le_antisymm (finrank_range_le_of_continuousWithinAt A hA fun t ht => (hq t ht).le) ?_
  rw [← hq (-1) (by norm_num)]
  exact finrank_range_le_of_ker_le (hker (-1) (by norm_num))

theorem finrank_range_eq_of_continuousWithinAt_of_forall_lt_eq_of_range_le
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : ℝ → V →L[ℝ] W) (hA : ContinuousWithinAt A (Iio 0) 0) {q : ℕ}
    (hq : ∀ t < (0 : ℝ), Module.finrank ℝ (LinearMap.range (A t : V →ₗ[ℝ] W)) = q)
    (hnest : ∀ t < (0 : ℝ),
      (A t : V →ₗ[ℝ] W).range ≤ (A 0 : V →ₗ[ℝ] W).range) :
    Module.finrank ℝ (LinearMap.range (A 0 : V →ₗ[ℝ] W)) = q := by
  refine le_antisymm (finrank_range_le_of_continuousWithinAt A hA fun t ht => (hq t ht).le) ?_
  rw [← hq (-1) (by norm_num)]
  exact finrank_range_le_of_range_le (hnest (-1) (by norm_num))

end LinearMap
