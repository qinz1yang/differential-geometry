module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

open Set

namespace LinearMap

theorem exists_affineCoordinates_fiber {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (r : ℝ) :
    ∃ (e : (Fin n → ℝ) →ᵃ[ℝ] E) (π : E →ₗ[ℝ] (Fin n → ℝ)),
      Function.LeftInverse π e ∧ (∀ x, e (π x) = x ↔ ℓ x = r) ∧ ∀ y, ℓ (e y) = r := by
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.mp hℓ
  rw [LinearMap.zero_apply] at hu
  let v : E := (ℓ u)⁻¹ • u
  have hv : ℓ v = 1 := by simp only [v, map_smul, smul_eq_mul, inv_mul_cancel₀ hu]
  have hrange : LinearMap.range ℓ = ⊤ := LinearMap.range_eq_top.mpr fun c =>
    ⟨c • v, by rw [map_smul, hv, smul_eq_mul, mul_one]⟩
  have hdim' : Module.finrank ℝ (LinearMap.ker ℓ) = n := by
    have h := LinearMap.finrank_range_add_finrank_ker ℓ
    rw [hrange, finrank_top, Module.finrank_self, hdim] at h
    omega
  let P : E →ₗ[ℝ] LinearMap.ker ℓ :=
    { toFun := fun x => ⟨x - ℓ x • v, by
        rw [LinearMap.mem_ker, map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self]⟩
      map_add' := fun x y => by
        apply Subtype.ext
        change x + y - ℓ (x + y) • v = (x - ℓ x • v) + (y - ℓ y • v)
        rw [map_add, add_smul]
        abel
      map_smul' := fun c x => by
        apply Subtype.ext
        change c • x - ℓ (c • x) • v = c • (x - ℓ x • v)
        simp only [map_smul, smul_eq_mul, smul_sub, smul_smul] }
  let a : (Fin n → ℝ) ≃ₗ[ℝ] LinearMap.ker ℓ := LinearEquiv.ofFinrankEq _ _ (by
    simp only [Module.finrank_fin_fun, hdim'])
  let e : (Fin n → ℝ) →ᵃ[ℝ] E :=
    ((LinearMap.ker ℓ).subtype.comp a.toLinearMap).toAffineMap +
      AffineMap.const ℝ (Fin n → ℝ) (r • v)
  let π : E →ₗ[ℝ] (Fin n → ℝ) := a.symm.toLinearMap.comp P
  have he (y : Fin n → ℝ) : e y = (a y : E) + r • v := rfl
  have heheight : ∀ y, ℓ (e y) = r := by
    intro y
    rw [he, map_add, map_smul, hv, smul_eq_mul, mul_one,
      show ℓ (a y : E) = 0 from (a y).property, zero_add]
  have hPe (y : Fin n → ℝ) : P (e y) = a y := by
    apply Subtype.ext
    change e y - ℓ (e y) • v = (a y : E)
    rw [heheight, he, add_sub_cancel_right]
  refine ⟨e, π, ?_, ?_, heheight⟩
  · intro y
    change a.symm (P (e y)) = y
    rw [hPe, a.symm_apply_apply]
  · intro x
    constructor
    · intro hx
      rw [← hx]
      exact heheight _
    · intro hx
      change (a (a.symm (P x)) : E) + r • v = x
      rw [a.apply_symm_apply]
      change x - ℓ x • v + r • v = x
      rw [hx, sub_add_cancel]

end LinearMap
