module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Interfaces

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

structure TerminalPresentation (Q : ConnectedClosedOrientedManifold.{u} 3) where
  raw : RawGraphPresentation (NoCuts.carrier Q)
  factor : SeifertFactor Q

namespace TerminalPresentation

end TerminalPresentation

end DifferentialGeometry.Topology.ThreeManifold.Seifert
