module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry

open scoped ContDiff
noncomputable section

variable {D E F : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

local instance formNormedAdd : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance formNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable def realInnerCLM : F →L[ℝ] F →L[ℝ] ℝ :=
  (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ)

noncomputable def gramLinear :
    (E →L[ℝ] F) →ₗ[ℝ] (E →L[ℝ] F) →ₗ[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  LinearMap.mk₂ ℝ
    (fun A B => realInnerCLM.bilinearComp A B)
    (by
      intro A₁ A₂ B
      ext u v
      simp only [ContinuousLinearMap.bilinearComp_apply, realInnerCLM,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add, map_smul])
    (by
      intro c A B
      ext u v
      simp only [ContinuousLinearMap.bilinearComp_apply, realInnerCLM,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add, map_smul])
    (by
      intro A B₁ B₂
      ext u v
      simp only [ContinuousLinearMap.bilinearComp_apply, realInnerCLM,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add, map_smul])
    (by
      intro c A B
      ext u v
      simp only [ContinuousLinearMap.bilinearComp_apply, realInnerCLM,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add, map_smul])

private theorem gramLinear_bound (A B : E →L[ℝ] F) :
    ‖gramLinear A B‖ ≤ ‖A‖ * ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg A) (norm_nonneg B)) ?_
  intro u
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (norm_nonneg A) (norm_nonneg B)) (norm_nonneg u)) ?_
  intro v
  calc
    ‖realInnerCLM (A u) (B v)‖ ≤
        ‖A u‖ * ‖B v‖ := by
      simpa only [realInnerCLM, innerSL_apply_apply] using!
        (norm_inner_le_norm (𝕜 := ℝ) (A u) (B v))
    _ ≤ (‖A‖ * ‖u‖) * (‖B‖ * ‖v‖) :=
      mul_le_mul (A.le_opNorm u) (B.le_opNorm v) (norm_nonneg _)
        (mul_nonneg (norm_nonneg A) (norm_nonneg u))
    _ = (‖A‖ * ‖B‖) * ‖u‖ * ‖v‖ := by ring

noncomputable def gramBilinear :
    (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  (gramLinear (E := E) (F := F)).mkContinuous₂ 1 (by
    intro A B
    change ‖gramLinear (E := E) (F := F) A B‖ ≤ 1 * ‖A‖ * ‖B‖
    simpa only [one_mul] using gramLinear_bound (E := E) (F := F) A B)

@[simp]
theorem gramBilinear_apply (A B : E →L[ℝ] F) (u v : E) :
    gramBilinear A B u v =
      (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ) (A u) (B v) :=
  rfl

theorem gram_jet_le {N : WithTop ℕ∞} {J : D → (E →L[ℝ] F)}
    (hJ : ContDiff ℝ N J) (x : D) {n : ℕ} (hn : n ≤ N) :
    ‖iteratedFDeriv ℝ n (fun z => gramBilinear (J z) (J z)) x‖ ≤
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i J x‖ *
          ‖iteratedFDeriv ℝ (n - i) J x‖ :=
  by
    have hGram : ‖gramBilinear (E := E) (F := F)‖ ≤ 1 := by
      exact ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun A B => by
        simpa only [one_mul] using!
          gramLinear_bound (E := E) (F := F) A B
    exact
      (gramBilinear (E := E) (F := F)).norm_iteratedFDeriv_le_of_bilinear_of_le_one
        hJ hJ x hn hGram

end
end DifferentialGeometry
