module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

open Set Metric

namespace DifferentialGeometry.Topology

theorem simplyConnectedSpace_of_continuous_injective_range_closedBall
    {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P]
    [CompactSpace P] (f : P → E) (hf : Continuous f) (hinj : Function.Injective f)
    (hrange : range f = closedBall 0 1) : SimplyConnectedSpace P := by
  have hemb : Topology.IsClosedEmbedding f := hf.isClosedEmbedding hinj
  let e : P ≃ₜ closedBall (0 : E) 1 :=
    hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have hc : ContractibleSpace (closedBall (0 : E) 1) :=
    Convex.contractibleSpace (convex_closedBall (0 : E) 1)
      ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace P := e.contractibleSpace
  exact SimplyConnectedSpace.ofContractible P

end DifferentialGeometry.Topology
