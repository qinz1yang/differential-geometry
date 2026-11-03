module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace DifferentialGeometry.Topology

theorem eVariationOn_eq_mul_of_edist
    {X Y : Type*} [TopologicalSpace X] [WeakPseudoEMetricSpace X]
    [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]
    (f : ℝ → X) (g : ℝ → Y) (s : Set ℝ) (c : ℝ≥0∞)
    (h : ∀ t u, edist (f t) (f u) = c * edist (g t) (g u)) :
    eVariationOn f s = c * eVariationOn g s := by
  simp only [eVariationOn, h, ← Finset.mul_sum, ENNReal.mul_iSup]

end DifferentialGeometry.Topology
