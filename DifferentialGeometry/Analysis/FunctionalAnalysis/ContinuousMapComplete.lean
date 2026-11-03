module

public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

noncomputable section

namespace ContinuousMap

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
variable {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]

instance instCompleteSpace : CompleteSpace C(K, X) :=
  (isometryEquivBoundedOfCompact K X).completeSpace

end ContinuousMap

end
