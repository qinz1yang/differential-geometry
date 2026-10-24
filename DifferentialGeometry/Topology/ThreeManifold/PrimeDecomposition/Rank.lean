import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.RankAdditivity
import DifferentialGeometry.Topology.FundamentalGroup.FiniteGeneration.CompactFundamentalGroup
import DifferentialGeometry.Topology.VanKampen.FiniteConnectedSumFreeProduct
import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.FiniteIndecomposable

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff
universe u

namespace DifferentialGeometry.Topology

instance fundamentalGroup_chosenPoint_fg (M : ConnectedClosedOrientedManifold.{u} 3) :
    Group.FG (FundamentalGroup M.Carrier (chosenPoint M)) :=
  DifferentialGeometry.Topology.compact_normed_charts_fundamentalGroup_fg (EuclideanSpace ℝ (Fin 3))
    M.Carrier (chosenPoint M)

def fundamentalGroupRank (M : ConnectedClosedOrientedManifold.{u} 3) : ℕ :=
  Group.rank (FundamentalGroup M.Carrier (chosenPoint M))

theorem fundamentalGroupRank_lt_of_connectedSum
    (A B M : ConnectedClosedOrientedManifold.{u} 3)
    (e : ClosedOrientedManifold.OrientedDiffeomorph
      (connectedSum A B).toClosedOrientedManifold M.toClosedOrientedManifold)
    (hA : Nontrivial (FundamentalGroup A.Carrier (chosenPoint A)))
    (hB : Nontrivial (FundamentalGroup B.Carrier (chosenPoint B))) :
    fundamentalGroupRank A < fundamentalGroupRank M ∧
      fundamentalGroupRank B < fundamentalGroupRank M := by
  let d := e.1.symm
  let f := (fundamentalGroupMulEquivOfHomotopyEquiv d.toHomeomorph.toHomotopyEquiv
    (chosenPoint M) (d (chosenPoint M)) rfl).trans
    ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
      (d (chosenPoint M)) (chosenPoint (connectedSum A B))).trans
        (fundamentalGroup_connectedSum_freeProduct A B).some)
  exact DifferentialGeometry.GroupTheory.rank_lt_of_nontrivial_split f

end DifferentialGeometry.Topology
