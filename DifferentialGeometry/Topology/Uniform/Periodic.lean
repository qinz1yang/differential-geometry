module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric

namespace DifferentialGeometry.Topology.UniformContinuous

theorem of_translation_invariant {V X : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [PseudoMetricSpace X]
    {D : V → X} (hD : Continuous D) {Λ : Set V} {R : ℝ}
    (hred : ∀ y, ∃ w ∈ Λ, ‖y - w‖ ≤ R)
    (hinv : ∀ w ∈ Λ, ∀ z z', dist (D (z + w)) (D (z' + w)) = dist (D z) (D z')) :
    UniformContinuous D := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have hK : IsCompact (closedBall (0 : V) (R + 1)) := isCompact_closedBall 0 _
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hD.continuousOn) ε hε
  refine ⟨min δ 1, by positivity, fun z z' hzz' => ?_⟩
  obtain ⟨w, hw, hzw⟩ := hred z
  have heq := hinv w hw (z - w) (z' - w)
  simp only [sub_add_cancel] at heq
  rw [heq]
  have hd : dist (z - w) (z' - w) = dist z z' := dist_sub_right _ _ _
  refine h _ ?_ _ ?_ (by rw [hd]; exact lt_of_lt_of_le hzz' (min_le_left _ _))
  · rw [mem_closedBall_zero_iff]; linarith
  · rw [mem_closedBall_zero_iff]
    have h1 : ‖z' - w‖ ≤ ‖z - w‖ + dist z z' := by
      rw [dist_comm, dist_eq_norm]
      calc ‖z' - w‖ = ‖(z - w) + (z' - z)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have h2 : dist z z' < 1 := lt_of_lt_of_le hzz' (min_le_right _ _)
    linarith

end DifferentialGeometry.Topology.UniformContinuous
