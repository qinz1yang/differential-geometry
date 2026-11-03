module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Topology

namespace DifferentialGeometry.Analysis

theorem det_pos_of_continuous_of_eq_refl
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : ℝ → E ≃L[ℝ] E} (hL : Continuous fun t => (L t : E →L[ℝ] E))
    (h0 : L 0 = ContinuousLinearEquiv.refl ℝ E) :
    ∀ t : ℝ, 0 < (L t : E →L[ℝ] E).det := by
  let d : ℝ → ℝ := fun t => (L t : E →L[ℝ] E).det
  have hd : Continuous d := ContinuousLinearMap.continuous_det.comp hL
  have hd0 : d 0 = 1 := by
    rw [show d 0 = (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E).det by simp [d, h0]]
    change LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) = 1
    exact LinearMap.det_id
  have hne : ∀ t : ℝ, d t ≠ 0 := by
    intro t
    change LinearMap.det ((L t : E →L[ℝ] E) : E →ₗ[ℝ] E) ≠ 0
    simpa using (LinearEquiv.isUnit_det' (L t).toLinearEquiv).ne_zero
  intro t
  by_contra ht
  have ht0 : d t < 0 := lt_of_le_of_ne (le_of_not_gt ht) (hne t)
  obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hd
    (show (0 : ℝ) ∈ Icc (d t) (d 0) from ⟨ht0.le, by rw [hd0]; norm_num⟩)
  exact hne s hs

end DifferentialGeometry.Analysis
