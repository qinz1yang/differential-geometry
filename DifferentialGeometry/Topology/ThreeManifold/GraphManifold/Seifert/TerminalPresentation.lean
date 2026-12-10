module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Interfaces

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

structure TerminalPresentation (Q : ConnectedClosedOrientedManifold.{u} 3) where
  raw : Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier Q)
  factor : SeifertFactor Q

namespace TerminalPresentation

end TerminalPresentation

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
