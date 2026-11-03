module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

theorem exists_linear_equiv_snd_eq_of_ne_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (n : ℕ)
    (hF : Module.finrank ℝ F = n + 1) {ℓ : F →ₗ[ℝ] ℝ} (hℓ : ℓ ≠ 0) :
    ∃ M : F ≃ₗ[ℝ] (Fin n → ℝ) × ℝ, ∀ v, (M v).2 = ℓ v := by
  obtain ⟨v, hv⟩ : ∃ v, ℓ v ≠ 0 := by
    by_contra h
    apply hℓ
    ext w
    by_contra hw
    exact h ⟨w, hw⟩
  have hv₀ : ℓ ((ℓ v)⁻¹ • v) = 1 := by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]
  have hK : Module.finrank ℝ (LinearMap.ker ℓ) = n := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hℓ
    omega
  let ι : LinearMap.ker ℓ ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hK, Module.finrank_fintype_fun_eq_card]; simp)
  let π : F →ₗ[ℝ] LinearMap.ker ℓ :=
    LinearMap.codRestrict (LinearMap.ker ℓ) (LinearMap.id - ℓ.smulRight ((ℓ v)⁻¹ • v))
      (fun w => by simp [LinearMap.mem_ker, hv₀])
  let Mlin : F →ₗ[ℝ] (Fin n → ℝ) × ℝ := LinearMap.prod (ι.toLinearMap.comp π) ℓ
  have hinj : Function.Injective Mlin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h1 : ℓ w = 0 := congrArg Prod.snd hw
    have h2 : ι (π w) = 0 := congrArg Prod.fst hw
    have h3 : π w = 0 := by rwa [LinearEquiv.map_eq_zero_iff] at h2
    have h4 : w - ℓ w • ((ℓ v)⁻¹ • v) = 0 := congrArg Subtype.val h3
    rwa [h1, zero_smul, sub_zero] at h4
  have hsurj : Function.Surjective Mlin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hF]; simp [Module.finrank_fintype_fun_eq_card])).mp hinj
  exact ⟨LinearEquiv.ofBijective Mlin ⟨hinj, hsurj⟩, fun w => rfl⟩

end DifferentialGeometry.Analysis
