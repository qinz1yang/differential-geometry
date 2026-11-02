import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Subpath
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.LocallyPathConnected
import DifferentialGeometry.Topology.Covering.Basic
import DifferentialGeometry.Topology.Covering.SemilocallySimplyConnected
import DifferentialGeometry.Topology.Covering.UniversalCover

open Set Function Filter
open scoped Topology ContDiff

noncomputable section

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Topology
namespace UniversalCover

variable {X : Type*} [TopologicalSpace X] [Inhabited X]
  [ConnectedSpace X] [LocallyPathConnectedSpace X]
  [DifferentialGeometry.Geometry.Riemannian.Topology.SemilocallySimplyConnectedSpace X]

end UniversalCover
end Topology
end Riemannian
end Geometry
end DifferentialGeometry

end
