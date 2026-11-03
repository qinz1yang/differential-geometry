module

public import DifferentialGeometry.Analysis.FiniteDimensional.Coercivity

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.InnerProductSpace

open Set

theorem exists_uniform_metric_equivalence_of_compact
    {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace K] [CompactSpace K]
    (g₀ : E →L[ℝ] E →L[ℝ] ℝ)
    (_hg₀sym : ∀ v w, g₀ v w = g₀ w v)
    (hg₀pos : ∀ v, v ≠ 0 → 0 < g₀ v v)
    (G : K → E →L[ℝ] E →L[ℝ] ℝ)
    (_hGsym : ∀ k v w, G k v w = G k w v)
    (hGcont : Continuous G)
    (hGpos : ∀ k v, v ≠ 0 → 0 < G k v v) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ k v, c * g₀ v v ≤ G k v v ∧ G k v v ≤ C * g₀ v v := by
  classical
  let B₀ : Unit → E →L[ℝ] E →L[ℝ] ℝ := fun _ => g₀
  have hB₀ : ContinuousOn B₀ univ := continuous_const.continuousOn
  obtain ⟨C₀, hC₀1, hB₀bound⟩ := hB₀.exists_uniform_bilin_quadratic_bounds
    isCompact_univ (fun _ _ v hv => hg₀pos v hv)
  obtain ⟨C, hC1, hGbound⟩ := hGcont.continuousOn.exists_uniform_bilin_quadratic_bounds
    (K := (univ : Set K)) isCompact_univ (fun k _ v hv => hGpos k v hv)
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀1
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  refine ⟨C⁻¹ * C₀⁻¹, C * C₀, mul_pos (inv_pos.mpr hCpos) (inv_pos.mpr hC₀pos),
    mul_pos hCpos hC₀pos, ?_⟩
  intro k v
  have h₀ := hB₀bound () (mem_univ _) v
  dsimp only [B₀] at h₀
  have hG := hGbound k (mem_univ _) v
  have hnorm_ge : C₀⁻¹ * g₀ v v ≤ ‖v‖ ^ 2 := by
    calc
      C₀⁻¹ * g₀ v v ≤ C₀⁻¹ * (C₀ * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h₀.2 (inv_nonneg.mpr hC₀pos.le)
      _ = ‖v‖ ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ hC₀pos.ne', one_mul]
  have hnorm_le : ‖v‖ ^ 2 ≤ C₀ * g₀ v v := by
    calc
      ‖v‖ ^ 2 = C₀ * (C₀⁻¹ * ‖v‖ ^ 2) := by
        rw [← mul_assoc, mul_inv_cancel₀ hC₀pos.ne', one_mul]
      _ ≤ C₀ * g₀ v v := mul_le_mul_of_nonneg_left h₀.1 hC₀pos.le
  constructor
  · calc
      (C⁻¹ * C₀⁻¹) * g₀ v v = C⁻¹ * (C₀⁻¹ * g₀ v v) := by ring
      _ ≤ C⁻¹ * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hnorm_ge (inv_nonneg.mpr hCpos.le)
      _ ≤ G k v v := hG.1
  · calc
      G k v v ≤ C * ‖v‖ ^ 2 := hG.2
      _ ≤ C * (C₀ * g₀ v v) :=
        mul_le_mul_of_nonneg_left hnorm_le hCpos.le
      _ = (C * C₀) * g₀ v v := by ring

end DifferentialGeometry.Analysis.InnerProductSpace
