module

public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.Construction
public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardDiscardedModels
public import DifferentialGeometry.Topology.Manifold.ClosedOriented

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

abbrev dihedralZeroSource :=
  (connectedSum projectiveThreeSpaceLift.{0} projectiveThreeSpaceLift.{0}).Carrier

end DifferentialGeometry.Geometry.Collapse
