module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Topology

namespace DifferentialGeometry.Analysis

variable {h : ℝ → ℝ}

theorem exists_strictMonoOn_of_deriv_pos (hh : ContDiff ℝ 1 h) {t : ℝ} (ht : 0 < deriv h t) :
    ∃ δ > 0, StrictMonoOn h (Ioo (t - δ) (t + δ)) := by
  have hc : Continuous (deriv h) := hh.continuous_deriv le_rfl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hc) t ht
  refine ⟨δ, hδ, _root_.strictMonoOn_of_deriv_pos (convex_Ioo _ _) hh.continuous.continuousOn ?_⟩
  intro x hx
  rw [interior_Ioo] at hx
  exact hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2])

theorem strictAnti_of_hasDerivAt_neg {g : ℝ → ℝ}
    (h : ∀ t, ∃ D : ℝ, D < 0 ∧ HasDerivAt g D t) : StrictAnti g := by
  have hd : ∀ t, HasDerivAt g (deriv g t) t := fun t => by
    obtain ⟨D, -, hD⟩ := h t
    exact hD.differentiableAt.hasDerivAt
  refine _root_.strictAnti_of_hasDerivAt_neg hd fun t => ?_
  obtain ⟨D, hD0, hD⟩ := h t
  rw [hD.deriv]
  exact hD0
end DifferentialGeometry.Analysis
