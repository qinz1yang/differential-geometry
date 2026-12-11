module

public import DifferentialGeometry.Geometry.Neck.StaticCap

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Neck

instance instNeckBufferSigmaCompact (δ : ℝ) : SigmaCompactSpace (StaticCap.neckBuffer δ) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen StaticCap.NeckCylinderModel
      (StaticCap.neckBuffer δ).isOpen)

end DifferentialGeometry.Geometry.Neck
