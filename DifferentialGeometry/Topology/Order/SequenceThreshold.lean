module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

@[expose] public section

open Filter

namespace DifferentialGeometry.Topology

theorem eventually_atTop_of_forall_tendsto_atTop {P : ℝ → Prop}
    (h : ∀ u : ℕ → ℝ, Tendsto u atTop atTop → ∀ᶠ n in atTop, P (u n)) :
    ∀ᶠ t in atTop, P t :=
  Filter.eventually_iff_seq_eventually.2 h

end DifferentialGeometry.Topology
