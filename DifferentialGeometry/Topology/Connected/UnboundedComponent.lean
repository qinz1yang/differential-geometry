module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Topology

theorem exists_gt_on_connectedComponent_of_not_isCompact_of_isCompact_sublevel
    {X : Type*} [TopologicalSpace X] (f : X → ℝ)
    (hsub : ∀ A, IsCompact {x | f x ≤ A}) (x : X)
    (h : ¬ IsCompact (connectedComponent x)) (A : ℝ) :
    ∃ y ∈ connectedComponent x, A < f y := by
  by_contra! hle
  exact h ((hsub A).of_isClosed_subset isClosed_connectedComponent hle)

end DifferentialGeometry.Topology
