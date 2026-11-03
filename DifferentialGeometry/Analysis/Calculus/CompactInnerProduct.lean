module

public import DifferentialGeometry.Analysis.FunctionalAnalysis.BilinearCoercivity

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry.Analysis.Calculus

theorem exists_norm_le_const_mul_sqrt_inner_of_isCompact {X E : Type*}
    [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set X} (hK : IsCompact K)
    (G : X → E →L[ℝ] E →L[ℝ] ℝ) (hG : ContinuousOn G K)
    (hpos : ∀ x ∈ K, ∀ v ≠ 0, 0 < G x v v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ v : E,
      ‖v‖ ≤ C * Real.sqrt (G x v v) := by
  obtain ⟨c, hc, hle⟩ :=
    DifferentialGeometry.exists_pos_mul_norm_sq_le_bilinear_of_isCompact hK G hG hpos
  refine ⟨(Real.sqrt c)⁻¹, inv_nonneg.mpr (Real.sqrt_nonneg c), ?_⟩
  intro x hx v
  have hsqrt : Real.sqrt c * ‖v‖ ≤ Real.sqrt (G x v v) := by
    have h := Real.sqrt_le_sqrt (hle x hx v)
    rwa [Real.sqrt_mul hc.le, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg v)] at h
  calc
    ‖v‖ = (Real.sqrt c)⁻¹ * (Real.sqrt c * ‖v‖) := by
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hc)]
    _ ≤ (Real.sqrt c)⁻¹ * Real.sqrt (G x v v) :=
      mul_le_mul_of_nonneg_left hsqrt (inv_nonneg.mpr (Real.sqrt_nonneg c))

end DifferentialGeometry.Analysis.Calculus
