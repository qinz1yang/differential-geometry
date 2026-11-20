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

theorem finrank_range_le_of_continuousWithinAt_of_forall_lt_eq
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : ℝ → V →L[ℝ] W) (hA : ContinuousWithinAt A (Iio 0) 0) {q : ℕ}
    (hq : ∀ t < (0 : ℝ), Module.finrank ℝ (LinearMap.range (A t : V →ₗ[ℝ] W)) = q) :
    Module.finrank ℝ (LinearMap.range (A 0 : V →ₗ[ℝ] W)) ≤ q :=
  LinearMap.finrank_range_le_of_continuousWithinAt A hA fun t ht => (hq t ht).le

theorem exists_continuousWithinAt_forall_lt_finrank_range_eq :
    ∃ A : ℝ → ℝ →L[ℝ] ℝ, Continuous A ∧
      (∀ t < (0 : ℝ), Module.finrank ℝ (LinearMap.range (A t : ℝ →ₗ[ℝ] ℝ)) = 1) ∧
      Module.finrank ℝ (LinearMap.range (A 0 : ℝ →ₗ[ℝ] ℝ)) = 1 := by
  have hfin : ∀ f : ℝ →L[ℝ] ℝ, f = 1 →
      Module.finrank ℝ (LinearMap.range (f : ℝ →ₗ[ℝ] ℝ)) = 1 := by
    rintro f rfl
    rw [show ((1 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) = 1 from rfl]
    rw [LinearMap.finrank_range_of_inj (f := (1 : ℝ →ₗ[ℝ] ℝ)) fun x y h => h]
    exact Module.finrank_self ℝ
  exact ⟨fun _ => 1, continuous_const, fun t _ => hfin 1 rfl, hfin 1 rfl⟩

theorem not_forall_lt_ker_le_of_continuousWithinAt_countermodel :
    ∃ A : ℝ → ℝ →L[ℝ] ℝ, Continuous A ∧
      (∀ t < (0 : ℝ), Module.finrank ℝ (LinearMap.range (A t : ℝ →ₗ[ℝ] ℝ)) = 1) ∧
      ¬ (∀ t < (0 : ℝ),
        (A 0 : ℝ →ₗ[ℝ] ℝ).ker ≤ (A t : ℝ →ₗ[ℝ] ℝ).ker) ∧
      Module.finrank ℝ (LinearMap.range (A 0 : ℝ →ₗ[ℝ] ℝ)) = 0 := by
  let f : ℝ → (ℝ →L[ℝ] ℝ) := fun t => t • (1 : ℝ →L[ℝ] ℝ)
  have hcoe : ∀ t : ℝ, ((f t : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) =
      t • (1 : ℝ →ₗ[ℝ] ℝ) := fun t => rfl
  have hrank : ∀ t : ℝ, t ≠ 0 → Module.finrank ℝ
      (LinearMap.range ((f t : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ)) = 1 := by
    intro t ht
    rw [hcoe t, LinearMap.range_smul (1 : ℝ →ₗ[ℝ] ℝ) t ht]
    rw [LinearMap.finrank_range_of_inj (f := (1 : ℝ →ₗ[ℝ] ℝ)) fun x y h => h]
    exact Module.finrank_self ℝ
  have hzero : ((f 0 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) = 0 := by
    rw [show f 0 = (0 : ℝ) • (1 : ℝ →L[ℝ] ℝ) from rfl, zero_smul]
    rfl
  have htop : ((f 0 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).ker = ⊤ := by
    rw [hzero, LinearMap.ker_zero]
  have hbot : ((f (-1) : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).ker = ⊥ := by
    rw [hcoe (-1), LinearMap.ker_smul (1 : ℝ →ₗ[ℝ] ℝ) (-1) (by norm_num),
      LinearMap.ker_eq_bot]
    intro x y hxy
    simpa using hxy
  refine ⟨f, continuous_id.smul continuous_const, fun t ht => hrank t (ne_of_lt ht), ?_, ?_⟩
  · intro h
    have hle : (⊤ : Submodule ℝ ℝ) ≤ ⊥ := by
      rw [← htop, ← hbot]
      exact h (-1) (by norm_num)
    exact one_ne_zero (by simpa using hle Submodule.mem_top)
  · rw [hzero, LinearMap.range_zero]
    exact Submodule.finrank_eq_zero.mpr rfl

theorem finrank_le_finrank_range_of_comp_surjective {V H E : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup H] [Module ℝ H] [AddCommGroup E]
    [Module ℝ E] (L : V →ₗ[ℝ] H) (κ : H →ₗ[ℝ] E) (hs : Function.Surjective (κ ∘ₗ L)) :
    Module.finrank ℝ E ≤ Module.finrank ℝ (LinearMap.range L) := by
  have h1 : LinearMap.range (κ ∘ₗ L) = ⊤ := LinearMap.range_eq_top.mpr hs
  have h2 : Module.finrank ℝ E = Module.finrank ℝ (LinearMap.range (κ ∘ₗ L)) := by
    rw [h1, finrank_top]
  rw [h2, LinearMap.range_comp]
  exact Submodule.finrank_map_le κ (LinearMap.range L)

end LinearMap
