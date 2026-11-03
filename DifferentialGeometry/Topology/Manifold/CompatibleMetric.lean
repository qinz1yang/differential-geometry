module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Metrizable.Uniformity

@[expose] public section

namespace DifferentialGeometry.Topology

open TopologicalSpace

theorem metrizableSpace_of_compact_charted {n : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : MetrizableSpace M := by
  let : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) M
  infer_instance

end DifferentialGeometry.Topology
