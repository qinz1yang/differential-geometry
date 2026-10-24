import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.InitialFundamentalGroup
import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.FiniteIndecomposable
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false
noncomputable section
open DifferentialGeometry.RicciFlow.Surgery.Topology
namespace DifferentialGeometry.RicciFlow.Surgery
universe u

theorem initial_finiteIndecomposablePresentation
    (P : OrientedThreeStage.{u}) (p : P.Carrier) :
    DifferentialGeometry.GroupTheory.HasFiniteIndecomposablePresentation (FundamentalGroup P.Carrier p) := by
  let : Group.FG (FundamentalGroup P.Carrier p) := initial_fundamentalGroup_fg P p
  exact DifferentialGeometry.GroupTheory.finiteIndecomposablePresentation_of_fg (FundamentalGroup P.Carrier p)

end DifferentialGeometry.RicciFlow.Surgery
