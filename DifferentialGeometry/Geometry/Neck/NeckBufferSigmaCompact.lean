module

public import DifferentialGeometry.Geometry.Neck.StaticCap

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

instance instNeckBufferSigmaCompact (δ : ℝ) : SigmaCompactSpace (neckBuffer δ) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen NeckCylinderModel
      (neckBuffer δ).isOpen)

end DifferentialGeometry.RicciFlow.Surgery.Topology
