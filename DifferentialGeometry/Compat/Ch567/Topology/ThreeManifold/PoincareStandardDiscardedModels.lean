import DifferentialGeometry.Compat.Ch567.Topology.ThreeManifold.PoincareStandard
import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardDiscardedModels

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

theorem isStandardConnectedSum_connectedSum_projectiveThreeSpaceLift :
    isStandardConnectedSum (connectedSum projectiveThreeSpaceLift.{u}
      projectiveThreeSpaceLift.{u}).Carrier :=
  isPoincareStandard_connectedSum_projectiveThreeSpaceLift

end DifferentialGeometry.Topology
