module

public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Spectral

open Filter Topology

theorem secondOrderAction_continuous_extension_and_lipschitz
    {Core Full Value : Type*}
    [TopologicalSpace Full] [TopologicalSpace Value]
    (J : Core → Full) (hJ : DenseRange J)
    (A : Full → Value) (hA : Continuous A)
    (core : Core → Value) (hcore : ∀ x, A (J x) = core x)
    (normValue : Value → ℝ) (hnormValue : Continuous normValue)
    {C : ℝ} (hC : ∀ x, normValue (core x) ≤ C) :
    ∀ v, normValue (A v) ≤ C := by
  intro v
  have hclosed : IsClosed {v : Full | normValue (A v) ≤ C} :=
    isClosed_le (hnormValue.comp hA) continuous_const
  refine hJ.induction_on v hclosed ?_
  intro x
  rw [hcore x]
  exact hC x

end DifferentialGeometry.Analysis.Spectral
