module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod

@[expose] public section

set_option autoImplicit false

namespace LinearMap

variable {W E : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

theorem range_le_of_not_surjective_coprod
    {D₁ D₂ : W →ₗ[ℝ] E} (hdim : Module.finrank ℝ E = Module.finrank ℝ W + 1)
    (hD₁ : Function.Injective D₁) (hnot : ¬ Function.Surjective (D₁.coprod (-D₂))) :
    LinearMap.range D₂ ≤ LinearMap.range D₁ := by
  let S := LinearMap.range (D₁.coprod (-D₂))
  have h₁S : LinearMap.range D₁ ≤ S := by
    rintro x ⟨z, rfl⟩
    exact ⟨(z, 0), by simp⟩
  have h₂S : LinearMap.range D₂ ≤ S := by
    rintro x ⟨z, rfl⟩
    exact ⟨(0, -z), by simp⟩
  have hSne : S ≠ ⊤ := fun h => hnot (LinearMap.range_eq_top.mp h)
  have hlt : Module.finrank ℝ S < Module.finrank ℝ W + 1 := by
    simpa only [finrank_top, hdim] using
      Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hSne)
  have hD : Module.finrank ℝ (LinearMap.range D₁) = Module.finrank ℝ W :=
    LinearMap.finrank_range_of_inj hD₁
  have hdimS : Module.finrank ℝ S = Module.finrank ℝ W := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp (by simpa only [hD] using hlt)
    · simpa only [hD] using Submodule.finrank_mono h₁S
  have hEq : LinearMap.range D₁ = S := Submodule.eq_of_le_of_finrank_eq h₁S (by rw [hD, hdimS])
  exact h₂S.trans hEq.ge

theorem comp_eq_of_not_surjective_coprod_of_projection_eq
    {D₁ D₂ : W →ₗ[ℝ] E} {P : E →ₗ[ℝ] W} {R₁ R₂ : W →ₗ[ℝ] W}
    (hdim : Module.finrank ℝ E = Module.finrank ℝ W + 1)
    (hP : Function.Injective (P.comp D₁)) (hnot : ¬ Function.Surjective (D₁.coprod (-D₂)))
    (hproj : (P.comp D₁).comp R₁ = (P.comp D₂).comp R₂) :
    D₁.comp R₁ = D₂.comp R₂ := by
  have hD₁ : Function.Injective D₁ := by
    intro x y hxy
    exact hP (congrArg P hxy)
  have hrange := range_le_of_not_surjective_coprod hdim hD₁ hnot
  ext v
  obtain ⟨w, hw⟩ := hrange (LinearMap.mem_range_self D₂ (R₂ v))
  have hweq : w = R₁ v := by
    apply hP
    change P (D₁ w) = P (D₁ (R₁ v))
    rw [hw]
    exact (congrArg (fun L : W →ₗ[ℝ] W => L v) hproj).symm
  change D₁ (R₁ v) = D₂ (R₂ v)
  simpa only [hweq] using hw

end LinearMap
