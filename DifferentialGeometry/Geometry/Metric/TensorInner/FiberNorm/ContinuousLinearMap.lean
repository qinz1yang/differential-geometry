module

public import Mathlib.Topology.Order.Compact
public import DifferentialGeometry.Topology.VectorBundle.HomNorm

public section

noncomputable section

open Bundle ContinuousLinearMap
open scoped Topology

namespace DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm


theorem exists_norm_sq_clm_apply_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : E →L[ℝ] F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : E, ‖φ v‖ ^ 2 ≤ C * ‖v‖ ^ 2 := by
  refine ⟨‖φ‖ ^ 2, sq_nonneg _, fun v => ?_⟩
  calc
    ‖φ v‖ ^ 2 ≤ (‖φ‖ * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (φ.le_opNorm v) 2
    _ = ‖φ‖ ^ 2 * ‖v‖ ^ 2 := by ring

variable {B : Type*} [TopologicalSpace B]
variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
variable {E₁ : B → Type*} [TopologicalSpace (TotalSpace F₁ E₁)]
variable [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, InnerProductSpace ℝ (E₁ x)]
variable [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁] [IsContinuousRiemannianBundle F₁ E₁]
variable {E₂ : B → Type*} [TopologicalSpace (TotalSpace F₂ E₂)]
variable [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℝ (E₂ x)]
variable [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂] [IsContinuousRiemannianBundle F₂ E₂]

theorem exists_continuous_riemannianFiberNormSq_clm_le
    (Ψ : ∀ x : B, E₁ x →L[ℝ] E₂ x)
    (hΨ : Continuous (fun x : B => TotalSpace.mk' (F₁ →L[ℝ] F₂)
      (E := fun z : B => E₁ z →L[ℝ] E₂ z) x (Ψ x))) :
    ∃ C : B → ℝ, Continuous C ∧ (∀ x : B, 0 ≤ C x) ∧
      ∀ (x : B) (v : E₁ x), ‖Ψ x v‖ ^ 2 ≤ C x * ‖v‖ ^ 2 := by
  have hnorm : Continuous (fun x : B => ‖Ψ x‖) := hΨ.hom_bundle_opNorm
  refine ⟨fun x => ‖Ψ x‖ ^ 2, hnorm.pow 2, fun x => sq_nonneg _, fun x v => ?_⟩
  calc
    ‖Ψ x v‖ ^ 2 ≤ (‖Ψ x‖ * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((Ψ x).le_opNorm v) 2
    _ = ‖Ψ x‖ ^ 2 * ‖v‖ ^ 2 := by ring

theorem exists_uniform_riemannianFiberNormSq_clm_le_of_compact [CompactSpace B]
    (Ψ : ∀ x : B, E₁ x →L[ℝ] E₂ x)
    (hΨ : Continuous (fun x : B => TotalSpace.mk' (F₁ →L[ℝ] F₂)
      (E := fun z : B => E₁ z →L[ℝ] E₂ z) x (Ψ x))) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : B) (v : E₁ x), ‖Ψ x v‖ ^ 2 ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨R, hR0, hR⟩ := isCompact_univ.exists_hom_bundle_opNorm_bound
    (s := Set.univ) (Ψ := Ψ) hΨ.continuousOn
  refine ⟨R ^ 2, sq_nonneg _, fun x v => ?_⟩
  have hx : ‖Ψ x‖ ≤ R := hR x (Set.mem_univ x)
  calc
    ‖Ψ x v‖ ^ 2 ≤ (‖Ψ x‖ * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((Ψ x).le_opNorm v) 2
    _ ≤ (R * ‖v‖) ^ 2 := by
      refine pow_le_pow_left₀ ?_ ?_ 2
      · positivity
      · exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ = R ^ 2 * ‖v‖ ^ 2 := by ring


end DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm

end
